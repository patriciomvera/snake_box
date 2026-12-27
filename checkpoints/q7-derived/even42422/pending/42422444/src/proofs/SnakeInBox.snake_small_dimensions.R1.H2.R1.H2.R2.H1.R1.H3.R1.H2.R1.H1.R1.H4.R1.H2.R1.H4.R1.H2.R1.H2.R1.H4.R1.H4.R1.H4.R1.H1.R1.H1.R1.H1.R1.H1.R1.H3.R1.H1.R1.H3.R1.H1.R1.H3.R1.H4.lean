import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s29662 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117018059967332363) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 9372062987713613070400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328513094792527882) (lf 134703329247300) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3514795) (lf 828759099599880230) (lf 3514795) (lf 3514795))) (node (node (lf 1400971) (lf 11544002604) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 126458467762262) (lf 4228243495) (lf 4228243495)) (node (lf 136354006204616) (lf 8191029983444245594120) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522875) (lf 972885278631592004) (lf 3522875) (lf 3522875))) (node (node (lf 12013723795) (lf 14228488236) (lf 12013723795) (lf 12013723795)) (node (lf 864795044787617948) (lf 134699570495500) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 131407143526567) (lf 738667311682322444) (lf 131407143526567) (lf 131407143526567)) (lf 3408255)) (node (node (lf 846764701413228692) (lf 1035953265466703926) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 117111478853765) (lf 137999447556128) (lf 117111478853765) (lf 117111478853765)) (node (lf 2023635) (lf 747680008495218710) (lf 2023635) (lf 2023635)) (lf 12482723851))) (node (node (node (lf 1597579) (lf 900814488306286616) (lf 1597579) (lf 1597579)) (node (lf 1333122666856742920) (lf 109958277021768) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 7449862223) (lf 1130525565012131902) (lf 7449862223) (lf 7449862223)) (node (lf 3260687) (lf 7969885243834116915238) (lf 3260687) (lf 3260687))) (node (node (lf 81605370723245044590002182) (lf 119859653607488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 1130484879457419272) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 140202699612367) (lf 7674584199774221926408) (lf 140202699612367) (lf 140202699612367)) (lf 3227975)) (node (node (lf 84022336846697872777953286) (lf 9371972904725949218860) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117023) (lf 1130488178931875862) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258185) (lf 7453340366678639755276) (lf 7047258185) (lf 7047258185)) (lf 126452897726488)) (node (node (lf 10805829783) (lf 900822185827434554) (lf 10805829783) (lf 10805829783)) (node (lf 113812943986883) (lf 1130514568150859812) (lf 113812943986883) (lf 113812943986883)) (node (lf 8523800679) (lf 828753601236353050) (lf 8523800679) (lf 8523800679)) (lf 1035933476472012864))) (node (node (node (lf 13221568645) (lf 119859652853784) (lf 13221568645) (lf 13221568645)) (node (lf 837764100167843978) (lf 15302557796) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912791167120) (lf 1130525565817438282) (lf 114912791167120) (lf 114912791167120)) (node (lf 3277083) (lf 8191327243009885143088) (lf 3277083) (lf 3277083))) (node (node (lf 1187857) (lf 14631010410) (lf 1187857) (lf 1187857)) (node (lf 20669939732) (lf 1130517864806744072) (lf 20669939732) (lf 20669939732)) (node (lf 5973352481) (lf 792708308187611144) (lf 5973352481) (lf 5973352481)) (lf 3318163)) (node (node (lf 48929945329673) (lf 105558888153142) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691389105) (lf 1130493676758532122) (lf 106115691389105) (lf 106115691389105)) (node (lf 13503516619794991923246) (lf 828753600833699860) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 10469687307)) (node (node (lf 105563922088092) (lf 1026940574290968634) (lf 105563922088092) (lf 105563922088092)) (node (lf 57730333745223) (lf 1103490771497566246) (lf 57730333745223) (lf 57730333745223)) (node (lf 1121531563521802424) (lf 855785095008075808) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1785867))) (node (node (node (lf 1677860873) (lf 14227783704) (lf 1677860873) (lf 1677860873)) (node (lf 130304007577765) (lf 136354743648356) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775721031) (lf 6051198663690790535176) (lf 52232775721031) (lf 52232775721031)) (node (lf 3457325) (lf 999913478834339920) (lf 3457325) (lf 3457325))) (node (node (lf 11879456905) (lf 102266124582956) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814629402) (lf 1130494775330652172) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603336999258325028) (lf 8191246156226359771144) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)) (node (node (lf 120407194820755) (lf 16643981366) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 1103473178908606496) (lf 13624713411) (lf 13624713411)) (node (lf 130857723101360) (lf 7969714098252183502870) (lf 130857723101360) (lf 130857723101360)) (lf 102258474139659)) (node (node (lf 15235113123) (lf 12885770304) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 1130512369530224682) (lf 110514274869385) (lf 110514274869385)) (node (lf 1720444884563509310) (lf 7969786163542802956324) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 139652204912766)))) (node (node (node (node (lf 548883) (lf 1144040758250029158) (lf 548883) (lf 548883)) (node (lf 126455515504774) (lf 125357748158536) (lf 126455515504774) (lf 126455515504774)) (node (lf 119860392116362) (lf 134704134553680) (lf 119860392116362) (lf 119860392116362)) (node (lf 3211529) (lf 855785095410728998) (lf 3211529) (lf 3211529))) (node (node (lf 1206973497100812292) (lf 105563585773622) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879702695) (lf 1035953273251348580) (lf 11879702695) (lf 11879702695)) (node (lf 136354006204616) (lf 6493974564656153624584) (lf 136354006204616) (lf 136354006204616)) (node (lf 3350935) (lf 8191327255104513048646) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 136350985551916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 1130485979774369812) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108016365720846502) (lf 8191102043237306908684) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 10470088728)) (node (node (lf 1302559) (lf 1144040757645852726) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 1130494776941264932) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859795) (lf 891813891356016662) (lf 1859795) (lf 1859795)) (lf 102260353220619))) (node (node (node (lf 7158066364012550996100) (lf 102258474139672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58826892337187) (lf 1035947774485250120) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040730831) (lf 1103496271069052996) (lf 16040730831) (lf 16040730831)) (node (lf 3195157) (lf 8191327237512327004198) (lf 3195157) (lf 3195157))) (node (node (lf 1433745) (lf 1736860) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 1130493675550572552) (lf 12953460909) (lf 12953460909)) (node (lf 139652943790238) (lf 8781388844198808289288) (lf 139652943790238) (lf 139652943790238)) (lf 3490121)) (node (node (lf 86871553228934) (lf 900822184887795766) (lf 86871553228934) (lf 86871553228934)) (node (lf 9371810785588751483038) (lf 1130496975025029142) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1630363545429098538) (lf 8781650055176219508748) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 139647037456408)) (node (node (lf 12819095707) (lf 900822187169611834) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 134701181108260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114800375) (lf 8191120065332397817882) (lf 17114800375) (lf 17114800375)) (lf 1144019866924613643))) (node (node (node (lf 11074183301) (lf 109956934729752) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 17047388286) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 1130525566220091472) (lf 14295916691) (lf 14295916691)) (node (lf 3244321) (lf 972881985465417790) (lf 3244321) (lf 3244321))) (node (node (lf 5435957261) (lf 1144040759659315302) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 134699302060040) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181475939) (lf 891813890416492552) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 10330573015638421438472) (lf 105560230330422) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115288670369) (lf 138001058578458) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911023) (lf 972878684514615316) (lf 16040911023) (lf 16040911023)) (lf 94561624227851)) (node (node (lf 2885984291) (lf 1144034164602814522) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 1130517866820010022) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056411) (lf 7453340377673756033056) (lf 2056411) (lf 2056411)) (lf 15436144742))) (node (node (node (lf 900799099506311300) (lf 14630436888) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 139654620758136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641372183) (lf 7010429355525432049672) (lf 52232641372183) (lf 52232641372183)) (node (lf 3424565) (lf 122058139566174) (lf 3424565) (lf 3424565))) (node (node (lf 14027202705) (lf 9150422824656682041388) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 134702523580428) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099008066820260004) (lf 936823496263729160) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375481)) (node (node (lf 8043492070650799079562) (lf 126458065109046) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 1130500274231050272) (lf 14161600707) (lf 14161600707)) (node (lf 974899) (lf 6272631657866327261206) (lf 974899) (lf 974899)) (lf 1105974)) (node (node (lf 6778363941) (lf 1026937276158738496) (lf 6778363941) (lf 6778363941)) (node (lf 119311039013061) (lf 1130525563669954602) (lf 119311039013061) (lf 119311039013061)) (node (lf 1148555360443678942) (lf 891813892295540772) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 7114244107)))) (node (node (node (node (lf 1204357) (lf 136348770959466) (lf 1204357) (lf 1204357)) (node (lf 7046750245) (lf 139651399532616) (lf 7046750245) (lf 7046750245)) (node (lf 5436465223) (lf 16845832296) (lf 5436465223) (lf 5436465223)) (node (lf 3178765) (lf 936849888703545382) (lf 3178765) (lf 3178765))) (node (node (lf 95118293082253) (lf 125354795368502) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 1117019166055792742) (lf 12819226795) (lf 12819226795)) (node (lf 1126021967331868874) (lf 7674566185375712411656) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522881) (lf 972891875701358672) (lf 3522881) (lf 3522881))) (node (node (lf 117108525670533) (lf 1026915279752052780) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705591) (lf 1130496974890811412) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870067985174806694) (lf 7969759128750899150860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 102258473893899)) (node (node (lf 6375612447) (lf 864793388808405050) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276696404100) (lf 134702523777060) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2040053) (lf 7305766419586253045782) (lf 2040053) (lf 2040053)) (lf 1116994970222805003))) (node (node (node (lf 1409392645) (lf 139646432886808) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 8486529204579442917448) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 1130514570432561222) (lf 14966972615) (lf 14966972615)) (node (lf 3211543) (lf 7453340383171314171946) (lf 3211543) (lf 3211543))) (node (node (lf 1695883) (lf 15436316774) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 134702523547656) (lf 1466419) (lf 1466419)) (node (lf 778329) (lf 7674593206973476683784) (lf 778329) (lf 778329)) (lf 3293515)) (node (node (lf 18143619768341) (lf 1026922976333217846) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356162593) (lf 1130507970141470742) (lf 35738356162593) (lf 35738356162593)) (node (lf 1941677) (lf 8191029990041315360788) (lf 1941677) (lf 1941677)) (lf 102265050841099)) (node (node (lf 14966841503) (lf 125356808634426) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 1103475378334548006) (lf 1646665) (lf 1646665)) (node (lf 2039929) (lf 6494001599448057430048) (lf 2039929) (lf 2039929)) (lf 119860190306376))) (node (node (node (lf 188423) (lf 1144024264971190296) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 868438) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311307530437) (lf 138003608305758) (lf 119311307530437) (lf 119311307530437)) (node (lf 3408169) (lf 936856486981271620) (lf 3408169) (lf 3408169))) (node (node (lf 3288604689) (lf 116559775711276) (lf 3288604689) (lf 3288604689)) (node (lf 16644571321) (lf 1130485979237498892) (lf 16644571321) (lf 16644571321)) (node (lf 15369789603) (lf 101164197412872) (lf 15369789603) (lf 15369789603)) (lf 3424615)) (node (node (lf 1270046982769172490) (lf 109956934729782) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 869299194036617376) (lf 1103492969715548186) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140203773452463) (lf 891794097059708948) (lf 140203773452463) (lf 140203773452463)) (lf 11543830572)) (node (node (lf 11208532131) (lf 9372062984415078187066) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 134701315325990) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007277) (lf 999887085186564128) (lf 2007277) (lf 2007277)) (lf 16643981323))) (node (node (node (lf 109960827576452) (lf 136347495612440) (lf 109960827576452) (lf 109960827576452)) (node (lf 1433647) (lf 125358957035620) (lf 1433647) (lf 1433647)) (node (lf 8120901719) (lf 666607518621007880) (lf 8120901719) (lf 8120901719)) (node (lf 3359031) (lf 8191264200311683235902) (lf 3359031) (lf 3359031))) (node (node (lf 1812111379) (lf 8486367059599694495788) (lf 1812111379) (lf 1812111379)) (node (lf 9224218816401005428890) (lf 1103490769752735756) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 1071931485487693832) (lf 1892455) (lf 1892455)) (lf 3473785)) (node (node (lf 88521223397525) (lf 126450683002934) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 1103489671583268896) (lf 1613893) (lf 1613893)) (node (lf 1666396739890462770) (lf 8191093041535610290198) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126452897726518)) (node (node (lf 125905692565637) (lf 1144019866924793920) (lf 125905692565637) (lf 125905692565637)) (node (lf 972891882211819716) (lf 1130512369932877872) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 3187075) (lf 7674728330355460833316) (lf 3187075) (lf 3187075)) (lf 125358956118027)))) (node (node (node (node (lf 1335431) (lf 10469687320) (lf 1335431) (lf 1335431)) (node (lf 3288637449) (lf 1117009269243183176) (lf 3288637449) (lf 3288637449)) (node (lf 6375989323) (lf 1130512370872401982) (lf 6375989323) (lf 6375989323)) (node (lf 3326221) (lf 1071957877524906022) (lf 3326221) (lf 3326221))) (node (node (lf 774704907479523466) (lf 119859250954298) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040583343) (lf 1144050659424714872) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956382669815962) (lf 6272631650169745866760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227973)) (node (node (lf 954848892909928580) (lf 1035947772606201900) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691405487) (lf 1130512368053829652) (lf 106115691405487) (lf 106115691405487)) (node (lf 66527500755017) (lf 792710507210866700) (lf 66527500755017) (lf 66527500755017)) (lf 14228185112)) (node (node (lf 4228112407) (lf 864793390150582330) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 1130511269615927332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523817079) (lf 936831192845123606) (lf 8523817079) (lf 8523817079)) (lf 12886040640))) (node (node (node (lf 4630683653) (lf 1026922976333217816) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 9371981927318366765128) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 138001997692998) (lf 1712209) (lf 1712209)) (node (lf 3490073) (lf 972878686393663536) (lf 3490073) (lf 3490073))) (node (node (lf 1433759) (lf 126458065551462) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 1130511267736879112) (lf 12550824099) (lf 12550824099)) (node (lf 6376071201) (lf 828759097586614280) (lf 6376071201) (lf 6376071201)) (lf 3342673)) (node (node (lf 48930482233367) (lf 1144016568389681206) (lf 48930482233367) (lf 48930482233367)) (node (lf 175926222913568) (lf 1130525562327777302) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076833871) (lf 7674566191972782178324) (lf 61030076833871) (lf 61030076833871)) (lf 14228357255)) (node (node (lf 10625612834976808763408) (lf 119860996030522) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 40136939708425) (lf 138001058676774) (lf 40136939708425) (lf 40136939708425)) (node (lf 206716307046488) (lf 747685506053357600) (lf 206716307046488) (lf 206716307046488)) (lf 1117002667811340360))) (node (node (node (lf 1237127) (lf 15301640216) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1785962) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070630109332) (lf 6051162634893771505672) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260715) (lf 999907981276201030) (lf 3260715) (lf 3260715))) (node (node (lf 10805715085) (lf 1035922479140749356) (lf 10805715085) (lf 10805715085)) (node (lf 16644571321) (lf 1130491476795719692) (lf 16644571321) (lf 16644571321)) (node (lf 1876069) (lf 7969876220142187741192) (lf 1876069) (lf 1876069)) (lf 3457387)) (node (node (lf 120407194837147) (lf 1785910) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 137999044902938) (lf 5033730115) (lf 5033730115)) (node (lf 16040730801) (lf 6051252714582900473878) (lf 16040730801) (lf 16040730801)) (lf 1026915279751708683)) (node (node (lf 11476983971) (lf 9371846814931498893376) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 1130500274902138922) (lf 57730333745161) (lf 57730333745161)) (node (lf 2089087) (lf 747687705076613156) (lf 2089087) (lf 2089087)) (lf 125358553751652))) (node (node (node (lf 352267) (lf 1035953265466703896) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1117018066141511780) (lf 7449485359) (lf 7449485359)) (node (lf 5973286937) (lf 6493929528659879837704) (lf 5973286937) (lf 5973286937)) (node (lf 3359035) (lf 7969885260326791331908) (lf 3359035) (lf 3359035))) (node (node (lf 10403094675) (lf 981894681472860204) (lf 10403094675) (lf 10403094675)) (node (lf 12685107357) (lf 1103496267310956556) (lf 12685107357) (lf 12685107357)) (node (lf 56631493189671) (lf 8781325796003048243212) (lf 56631493189671) (lf 56631493189671)) (lf 3219847)) (node (node (lf 88521223348365) (lf 126458467762230) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111478853827) (lf 1130514567882424352) (lf 117111478853827) (lf 117111478853827)) (node (lf 2007251) (lf 7305658333195195957270) (lf 2007251) (lf 2007251)) (lf 139646432886795)) (node (node (lf 1026915284114751620) (lf 1026926275271098432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211803272) (lf 1130525564072607792) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 3252619) (lf 936838889426518052) (lf 3252619) (lf 3252619)) (lf 14630871146))))) (node (node (node (node (node (lf 548869) (lf 1144039658134208523) (lf 548869) (lf 548869)) (node (lf 95668720124038) (lf 14228717640) (lf 95668720124038) (lf 95668720124038)) (node (lf 981897982089117834) (lf 134703463465030) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3547567) (lf 7674638259462424887334) (lf 3547567) (lf 3547567))) (node (node (lf 1663115) (lf 116559776546860) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 14630600790) (lf 7449468967) (lf 7449468967)) (node (lf 14564360392) (lf 675614717875765256) (lf 14564360392) (lf 14564360392)) (node (lf 3244351) (lf 7969930297422576746566) (lf 3244351) (lf 3244351))) (node (node (lf 14161207443) (lf 14631141420) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 137998105378828) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 6272640659568023879692) (lf 135805726941351) (lf 135805726941351)) (lf 3441023)) (node (node (lf 846764701413228684) (lf 125351439925302) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125907571875973) (lf 1103512761327796256) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023603) (lf 6494019608349008805910) (lf 2023603) (lf 2023603)) (lf 12483387450))) (node (node (node (lf 1335443) (lf 11543085080) (lf 1335443) (lf 1335443)) (node (lf 1333122667527831560) (lf 1117002666804428872) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14027448523) (lf 138001460822078) (lf 14027448523) (lf 14027448523)) (node (lf 3293455) (lf 8191246172719034187814) (lf 3293455) (lf 3293455))) (node (node (lf 1187979) (lf 1026926278626541632) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 1130485978969063432) (lf 11879702701) (lf 11879702701)) (node (lf 140202699612319) (lf 7969732104954111623176) (lf 140202699612319) (lf 140202699612319)) (lf 3260743)) (node (node (lf 84023517438318590189256710) (lf 9150620983040286703660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864796144299262110) (lf 1130491477466808342) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8121032777) (lf 8781505939988143390732) (lf 8121032777) (lf 8121032777)) (lf 9060565016)) (node (node (lf 12819112095) (lf 981894682412384314) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 1130517866685792292) (lf 127007083520195) (lf 127007083520195)) (node (lf 8523800663) (lf 7010528444612839030810) (lf 8523800663) (lf 8523800663)) (lf 105562445267008))) (node (node (node (lf 10000375941) (lf 1026926274868150296) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 15436775526) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 134703731245130) (lf 1728595) (lf 1728595)) (node (lf 3293467) (lf 1071953475720249392) (lf 3293467) (lf 3293467))) (node (node (lf 1140957193) (lf 136354072854648) (lf 1140957193) (lf 1140957193)) (node (lf 169328146415636) (lf 1103500665089097736) (lf 169328146415636) (lf 169328146415636)) (node (lf 1585318751787155488) (lf 8781442887394336833544) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3490145)) (node (node (lf 48930482233353) (lf 119859652853814) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691389089) (lf 1130494776270176282) (lf 106115691389089) (lf 106115691389089)) (node (lf 13503584176538181550126) (lf 7305658332095684329492) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 14631010443)) (node (node (lf 105563922088080) (lf 1035947773545726010) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933166964745) (lf 1130512369261789222) (lf 48933166964745) (lf 48933166964745)) (node (lf 1121531563521802424) (lf 972878685319921696) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1785995))) (node (node (node (lf 4899151881) (lf 14631469080) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577741) (lf 139653278580836) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 6124985639985762959368) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309873) (lf 114361558171728) (lf 3309873) (lf 3309873))) (node (node (lf 14026940553) (lf 981886984891351084) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814563866) (lf 1103475376589717516) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 125909316706469) (lf 891787499989942280) (lf 125909316706469) (lf 125909316706469)) (lf 3391859)) (node (node (lf 120409073901723) (lf 17046683702) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 1130494776672829472) (lf 14161584323) (lf 14161584323)) (node (lf 15973613744) (lf 8191075027137100775446) (lf 15973613744) (lf 15973613744)) (lf 105562176487478)) (node (node (lf 8338730055520019054755) (lf 136352327729216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013063) (lf 1130514568553513002) (lf 119311039013063) (lf 119311039013063)) (node (lf 140204310388959) (lf 792723701350400036) (lf 140204310388959) (lf 140204310388959)) (lf 14630838358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144040757645852683) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 126457259802696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 134704671424600) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3227913) (lf 882806693175001126) (lf 3227913) (lf 3227913))) (node (node (lf 9887652990688889487364) (lf 109961632350262) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 125358956167268) (lf 12819243183) (lf 12819243183)) (node (lf 122610245066907) (lf 828750301493461000) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375425) (lf 972886378143219782) (lf 3375425) (lf 3375425))) (node (node (lf 1220629) (lf 116559775973420) (lf 1220629) (lf 1220629)) (node (lf 35738356211759) (lf 1130491477332590612) (lf 35738356211759) (lf 35738356211759)) (node (lf 1071983720075411622) (lf 7010528436916257636364) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 10469179403)) (node (node (lf 2214846491) (lf 1144050653250650166) (lf 2214846491) (lf 2214846491)) (node (lf 1026930679425286276) (lf 1103475378200330276) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859763) (lf 972878684648833046) (lf 1859763) (lf 1859763)) (lf 119859250782266))) (node (node (node (lf 872488965) (lf 105557411676184) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 119860190068808) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 1103500669115629636) (lf 13893198023) (lf 13893198023)) (node (lf 3227925) (lf 7969786166841337839658) (lf 3227925) (lf 3227925))) (node (node (lf 1695889) (lf 1278038) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 1130494775062216712) (lf 11879686289) (lf 11879686289)) (node (lf 1144036915530023070) (lf 6494001586253917896712) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162443)) (node (node (lf 86871553228934) (lf 116560715268150) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019871287591070) (lf 1130500273559961622) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1630363545428901930) (lf 6124994653782087483412) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 139646432641035)) (node (node (lf 14966579355) (lf 9371846811632964010042) (lf 14966579355) (lf 14966579355)) (node (lf 1035937878814244998) (lf 137999715991588) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712130791) (lf 7453340374375221149722) (lf 16712130791) (lf 16712130791)) (lf 13422911560))) (node (node (node (lf 13221666949) (lf 119860189790232) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 1785942) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 134704133898320) (lf 14698569923) (lf 14698569923)) (node (lf 3277089) (lf 999903583229689918) (lf 3277089) (lf 3277089))) (node (node (lf 2214731785) (lf 837764092583657516) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578646) (lf 137997836943368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181492323) (lf 936849886690279432) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 1269787) (lf 1116998268757737526) (lf 1269787) (lf 1269787)) (node (lf 869299194305118384) (lf 1130507970409906202) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114718415) (lf 101165002719252) (lf 17114718415) (lf 17114718415)) (lf 837764092583575563)) (node (node (lf 2886000675) (lf 8486529196882861523002) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 1103500667102363686) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056379) (lf 891800694129475616) (lf 2056379) (lf 2056379)) (lf 15435874315))) (node (node (node (lf 900799099506311300) (lf 125351037157400) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 14631469142) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151126) (lf 7305577260705321746440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3473717) (lf 130854232637544) (lf 3473717) (lf 3473717))) (node (node (lf 7674638256168252833928) (lf 105564659515436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9224227824150620029098) (lf 1103486371706159116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099004218327990436) (lf 8191327221019652587528) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408249)) (node (node (lf 8043618172539944263818) (lf 14227947574) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235342531) (lf 134702523744288) (lf 15235342531) (lf 15235342531)) (node (lf 811091) (lf 6493992586751244533782) (lf 811091) (lf 811091)) (lf 14228185142)) (node (node (lf 827429) (lf 116561118314560) (lf 827429) (lf 827429)) (node (lf 114912455598217) (lf 138000118644778) (lf 114912455598217) (lf 114912455598217)) (node (lf 1148555360443678910) (lf 972878685588357156) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 136348502523990)))) (node (node (node (node (lf 1335429) (lf 139646433312779) (lf 1335429) (lf 1335429)) (node (lf 3288653833) (lf 1026937276695609416) (lf 3288653833) (lf 3288653833)) (node (lf 6376005711) (lf 134706147819630) (lf 6376005711) (lf 6376005711)) (node (lf 3195149) (lf 972878685722574886) (lf 3195149) (lf 3195149))) (node (node (lf 6346382602072256233604) (lf 10469851190) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 1144040763820064870) (lf 16040452267) (lf 16040452267)) (node (lf 1126021967331868826) (lf 8191075019440519381000) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3547567) (lf 999913473465630800) (lf 3547567) (lf 3547567))) (node (node (lf 85771907383428) (lf 94565114232876) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216705583) (lf 1130500273425743892) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500755045) (lf 8191120057635816423436) (lf 66527500755045) (lf 66527500755045)) (lf 105562176487448)) (node (node (lf 2080595991) (lf 981890284365807674) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 138001058660388) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 7969849206241004863510) (lf 2007269) (lf 2007269)) (lf 1144016568994218042))) (node (node (node (lf 2483134469) (lf 864793387331960856) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 9371972920119112007752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1103496271203270726) (lf 16040714439) (lf 16040714439)) (node (lf 3227927) (lf 855777394668585002) (lf 3227927) (lf 3227927))) (node (node (lf 1302663) (lf 1278058) (lf 1302663) (lf 1302663)) (node (lf 450611) (lf 138001058430984) (lf 450611) (lf 450611)) (node (lf 778321) (lf 8191102041038283653128) (lf 778321) (lf 778321)) (lf 3178833)) (node (node (lf 13745439023113) (lf 1035930175722176566) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 1130512368188047382) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676909) (lf 675621314945531924) (lf 15906676909) (lf 15906676909)) (lf 1278087)) (node (node (lf 8191210140627843104918) (lf 126456320278586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 1130496976098770982) (lf 44535120453701) (lf 44535120453701)) (node (lf 1693419988264484952) (lf 828753601639006240) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 119860190339144))) (node (node (node (lf 319495) (lf 1736728) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 16643981398) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 1130534363252768862) (lf 117112149942421) (lf 117112149942421)) (node (lf 3457321) (lf 107764488405060) (lf 3457321) (lf 3457321))) (node (node (lf 5436088337) (lf 94563771793452) (lf 5436088337) (lf 5436088337)) (node (lf 16644571321) (lf 1103466580496564236) (lf 16644571321) (lf 16644571321)) (node (lf 15504007363) (lf 1071957875511640072) (lf 15504007363) (lf 15504007363)) (lf 3359083)) (node (node (lf 10404224882845061103626) (lf 119860189790262) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 869298094524989600) (lf 1130514567479771162) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1144045712428351662) (lf 936830093333495828) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 11543085067)) (node (node (lf 11476967587) (lf 109964048269376) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 137999850209318) (lf 57730333810761) (lf 57730333810761)) (node (lf 2007229) (lf 6494001601647080685604) (lf 2007229) (lf 2007229)) (lf 17046757502))) (node (node (node (lf 1138699) (lf 125358956118040) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 126458468663398) (lf 3288719403) (lf 3288719403)) (node (lf 5973401625) (lf 5903633718300100444168) (lf 5973401625) (lf 5973401625)) (node (lf 3408183) (lf 8191327250706466537534) (lf 3408183) (lf 3408183))) (node (node (lf 1812127763) (lf 864785693569187884) (lf 1812127763) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 1130512367516958732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 61029942616135) (lf 6051207673089068548108) (lf 61029942616135) (lf 61029942616135)) (lf 3506553)) (node (node (lf 88521223397517) (lf 7114244150) (lf 88521223397517) (lf 88521223397517)) (node (lf 1459205866317692932) (lf 1103490771094913056) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2023669) (lf 738672809240461334) (lf 2023669) (lf 2023669)) (lf 9329000502)) (node (node (lf 94569074278532) (lf 1026940574693621824) (lf 94569074278532) (lf 94569074278532)) (node (lf 936859236700815496) (lf 1130514568956166192) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3195139) (lf 882795693897973796) (lf 3195139) (lf 3195139)) (lf 126458468032614)))) (node (node (node (node (lf 1597575) (lf 125354795368472) (lf 1597575) (lf 1597575)) (node (lf 7046832165) (lf 1144030867007455304) (lf 7046832165) (lf 7046832165)) (node (lf 7449731147) (lf 1130514569895690302) (lf 7449731147) (lf 7449731147)) (node (lf 3162383) (lf 7969849215037097885734) (lf 3162383) (lf 3162383))) (node (node (lf 774704907278172292) (lf 900825489059938368) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450033) (lf 9371981942711529554020) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 6493992579054663139336) (lf 1826911) (lf 1826911)) (lf 3342661)) (node (node (lf 116558702747780) (lf 119858311020588) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691405471) (lf 1130514567077117972) (lf 106115691405471) (lf 106115691405471)) (node (lf 8121032807) (lf 855785093665898508) (lf 8121032807) (lf 8121032807)) (lf 9060401176)) (node (node (lf 6375596055) (lf 9150449853951027707962) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 1103490771363348516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147495) (lf 8191327228716233981974) (lf 8121147495) (lf 8121147495)) (lf 105562176667712))) (node (node (node (lf 9463472261) (lf 1144016568389681176) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 1117002666804592712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1513254010252492816) (lf 1103512763877933126) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3162395) (lf 101166881767472) (lf 3162395) (lf 3162395))) (node (node (lf 1695903) (lf 136353670201464) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 1130512367248523272) (lf 12550824083) (lf 12550824083)) (node (lf 6376005665) (lf 7305703361494888349704) (lf 6376005665) (lf 6376005665)) (lf 3359063)) (node (node (lf 48929945346057) (lf 900825483422728246) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691421881) (lf 137998776467478) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030076833839) (lf 720657311219318804) (lf 61030076833839) (lf 61030076833839)) (lf 14228357131)) (node (node (lf 106113677910173) (lf 119859250380858) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852103) (lf 1130507971215212582) (lf 48933703852103) (lf 48933703852103)) (node (lf 136905775325369) (lf 7453250305681208459296) (lf 136905775325369) (lf 136905775325369)) (lf 1144024265575612488))) (node (node (node (lf 1368199) (lf 15435874328) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 16644784248) (lf 130303739125901) (lf 130303739125901)) (node (lf 9002984002601856041108) (lf 6272523563778688778248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3375405) (lf 108864000032838) (lf 3375405) (lf 3375405))) (node (node (lf 11879456909) (lf 94565113970732) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 1103472078054785036) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 882780300735184904) (lf 57731139018789) (lf 57731139018789)) (lf 3285391)) (node (node (lf 102814874558611) (lf 15301640246) (lf 102814874558611) (lf 102814874558611)) (node (lf 5570601027) (lf 1130534358689366042) (lf 5570601027) (lf 5570601027)) (node (lf 15906513073) (lf 6125039690877872898070) (lf 15906513073) (lf 15906513073)) (lf 94565113888779)) (node (node (lf 12013854883) (lf 14228652096) (lf 12013854883) (lf 12013854883)) (node (lf 99135754527523827993837576) (lf 138001058709546) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 69826438225983) (lf 7969759141945038684196) (lf 69826438225983) (lf 69826438225983)) (lf 125358553464843))) (node (node (node (lf 614411) (lf 136347495776280) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1144039663905783908) (lf 3154468903) (lf 3154468903)) (node (lf 8120901657) (lf 828744803935240200) (lf 8120901657) (lf 8120901657)) (node (lf 3391803) (lf 891820485338775620) (lf 3391803) (lf 3391803))) (node (node (lf 12013707411) (lf 8486403088396713525292) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 1130517865075179532) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 6272586616372495335436) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 103914654638229) (lf 14630600758) (lf 103914654638229) (lf 103914654638229)) (node (lf 125907571876035) (lf 1130517866417356832) (lf 125907571876035) (lf 125907571876035)) (node (lf 2007219) (lf 7674593214670058078230) (lf 2007219) (lf 2007219)) (lf 864793387331960843)) (node (node (lf 125355869642884) (lf 9371972915721065496640) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 138000521297968) (lf 1663051) (lf 1663051)) (node (lf 3318163) (lf 8191327236412815376420) (lf 3318163) (lf 3318163)) (lf 136354072682616))))) (node (node (node (node (node (lf 155655) (lf 126452897759334) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 13422477384) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263322349706) (lf 138001998348358) (lf 113263322349706) (lf 113263322349706)) (node (lf 3383707) (lf 8191147093527231856678) (lf 3383707) (lf 3383707))) (node (node (lf 1155085) (lf 119858311430188) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 139652607492182) (lf 7449600047) (lf 7449600047)) (node (lf 16644776148) (lf 6051252706886319079432) (lf 16644776148) (lf 16644776148)) (node (lf 3277119) (lf 8191291226307494019142) (lf 3277119) (lf 3277119))) (node (node (lf 12013756563) (lf 125355869110316) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 1103512759985618956) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143297191) (lf 828753600296828940) (lf 131407143297191) (lf 131407143297191)) (lf 3539327)) (node (node (lf 846763051944411276) (lf 1117018059967332406) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377182341) (lf 1130534359092019232) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056419) (lf 792716004769005590) (lf 2056419) (lf 2056419)) (lf 116560715898938))) (node (node (node (lf 1597587) (lf 119858310512664) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1144024264971305032) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 1130534361105285182) (lf 14027448519) (lf 14027448519)) (node (lf 3326223) (lf 8191291208715307974694) (lf 3326223) (lf 3326223))) (node (node (lf 1187975) (lf 13423050824) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 1130488177992351752) (lf 12953460911) (lf 12953460911)) (node (lf 139652943790286) (lf 8191093033839028895752) (lf 139652943790286) (lf 139652943790286)) (lf 3293511)) (node (node (lf 84023517546408279848181766) (lf 1116987273641803820) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1144019871287689390) (lf 1130493676490096662) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 61030076604459) (lf 8191246158425383026700) (lf 61030076604459) (lf 61030076604459)) (lf 9329000472)) (node (node (lf 14966595743) (lf 8412616119798322495546) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 1103500666968145956) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523800631) (lf 7453250302382673575962) (lf 8523800631) (lf 8523800631)) (lf 1116998269764829248))) (node (node (node (lf 11074117765) (lf 1144019866924613656) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1736810) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 138002266128458) (lf 14698586323) (lf 14698586323)) (node (lf 3178785) (lf 891817192172601406) (lf 3178785) (lf 3178785))) (node (node (lf 2214731789) (lf 139652607737982) (lf 2214731789) (lf 2214731789)) (node (lf 20669825044) (lf 1130522262853320712) (lf 20669825044) (lf 20669825044)) (node (lf 1859683) (lf 855785093397463048) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 1026926274868150326) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691323553) (lf 1130496975293464602) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114718439) (lf 8191102047635353419796) (lf 17114718439) (lf 17114718439)) (lf 136349911933048)) (node (node (lf 105563922071696) (lf 119859250544698) (lf 105563922071696) (lf 105563922071696)) (node (lf 57729259986953) (lf 1103492970520854566) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905573990584) (lf 999900283084193824) (lf 136905573990584) (lf 136905573990584)) (lf 15301640203))) (node (node (node (lf 79791760533807327459983364) (lf 126458065109016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6936768500368374268044) (lf 136354877866086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 6493920521460625080328) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375413) (lf 999917876880851032) (lf 3375413) (lf 3375413))) (node (node (lf 11879587985) (lf 8412553061706957799468) (lf 11879587985) (lf 11879587985)) (node (lf 1414162721943142426) (lf 1130496974353940492) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 130307497435301) (lf 7969930263337716285448) (lf 130307497435301) (lf 130307497435301)) (lf 3539315)) (node (node (lf 120409073868947) (lf 14631469110) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1103475377931894816) (lf 15235326147) (lf 15235326147)) (node (lf 15839396016) (lf 720658410730946582) (lf 15839396016) (lf 15839396016)) (lf 105557411676171)) (node (node (lf 1351717) (lf 139650862661696) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 1130517867088445482) (lf 114912455614601) (lf 114912455614601)) (node (lf 140204310257855) (lf 8781442902787499622436) (lf 140204310257855) (lf 140204310257855)) (lf 126452897726550)))) (node (node (node (node (lf 1106053) (lf 136348502524010) (lf 1106053) (lf 1106053)) (node (lf 3288653861) (lf 13422641224) (lf 3288653861) (lf 3288653861)) (node (lf 1695823) (lf 138003608961118) (lf 1695823) (lf 1695823)) (node (lf 3260681) (lf 891813892429758502) (lf 3260681) (lf 3260681))) (node (node (lf 1206988890464952330) (lf 1278006) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 16040468655) (lf 1144039664308437092) (lf 16040468655) (lf 16040468655)) (node (lf 122610245001371) (lf 7010483398720960593928) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408193) (lf 999907975907491910) (lf 3408193) (lf 3408193))) (node (node (lf 1243006692703223812) (lf 119860995915820) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 69823350956087) (lf 1130493676355878932) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108012517094375590) (lf 7305676342096147333132) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9060139032)) (node (node (lf 2214846487) (lf 7379562422871689527354) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 1130496975964553252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1728691) (lf 999900282413105174) (lf 1728691) (lf 1728691)) (lf 119859250815034))) (node (node (node (lf 1409359877) (lf 5771804696) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 1117012567778066504) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 1130525565414785092) (lf 14966972619) (lf 14966972619)) (node (lf 3326229) (lf 792726999885283370) (lf 3326229) (lf 3326229))) (node (node (lf 1302667) (lf 1786012) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 1130496974085505032) (lf 12953460881) (lf 12953460881)) (node (lf 139652943691934) (lf 828753600028393480) (lf 139652943691934) (lf 139652943691934)) (lf 3195211)) (node (node (lf 10134634630) (lf 102260353220662) (lf 10134634630) (lf 10134634630)) (node (lf 1144019321196232862) (lf 134702523662358) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1630361895557480490) (lf 828744804740546580) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94568469331979)) (node (node (lf 12819095703) (lf 14228602938) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177416278150) (lf 1103512761596231716) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114783975) (lf 8191327230915257237530) (lf 17114783975) (lf 17114783975)) (lf 116561655423048))) (node (node (node (lf 13221798021) (lf 109958276907032) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 15301640278) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 138002668781648) (lf 14698569875) (lf 14698569875)) (node (lf 3227943) (lf 1071961177267748926) (lf 3227943) (lf 3227943))) (node (node (lf 3288473609) (lf 864785690750533676) (lf 3288473609) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 1130534357481406472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504023779) (lf 972878683709308936) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 10404224882845061103626) (lf 13422362678) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 869299194305118368) (lf 1130511268944838682) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 17114718383) (lf 7674737328758622568468) (lf 17114718383) (lf 17114718383)) (lf 864785690750451723)) (node (node (lf 3422871587) (lf 9371972912422530613306) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745221) (lf 1130522264866586662) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056429) (lf 936836690403262496) (lf 2056429) (lf 2056429)) (lf 1106026))) (node (node (node (lf 109960357789828) (lf 126450683002904) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 125358553464918) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777753) (lf 7674512142180183867400) (lf 1777753) (lf 1777753)) (node (lf 3506485) (lf 7969885257028256448574) (lf 3506485) (lf 3506485))) (node (node (lf 1204243) (lf 981890283426283564) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1130507969470382092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074083391570215076) (lf 972852293282758664) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424633)) (node (node (lf 8043618171440365453450) (lf 136353669906486) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161633475) (lf 138001058627616) (lf 14161633475) (lf 14161633475)) (node (lf 811059) (lf 828752501456273430) (lf 811059) (lf 811059)) (lf 9060401206)) (node (node (lf 6778363941) (lf 119859653034048) (lf 6778363941) (lf 6778363941)) (node (lf 119310502109321) (lf 1130534359763107882) (lf 119310502109321) (lf 119310502109321)) (node (lf 1148555360443547838) (lf 101166076461092) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 139647037456470)))) (node (node (node (node (lf 1597573) (lf 1144050653854679160) (lf 1597573) (lf 1597573)) (node (lf 7046832167) (lf 1035944475950366792) (lf 7046832167) (lf 7046832167)) (node (lf 7449747535) (lf 138004682702958) (lf 7449747535) (lf 7449747535)) (node (lf 3244301) (lf 999900283486847014) (lf 3244301) (lf 3244301))) (node (node (lf 702640716170477700) (lf 900822190525055034) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226791) (lf 136354072559722) (lf 12819226791) (lf 12819226791)) (node (lf 1126021967331803290) (lf 720650714149552136) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178821) (lf 999917871512141912) (lf 3178821) (lf 3178821))) (node (node (lf 116558702747794) (lf 1144008871808516140) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823216672815) (lf 134702523645972) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273498697) (lf 765688909446594572) (lf 57731273498697) (lf 57731273498697)) (lf 109960223064088)) (node (node (lf 4228112411) (lf 8412580091001303466042) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 1130507971080994852) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007253) (lf 8191210135125922136086) (lf 2007253) (lf 2007253)) (lf 1144016568389681163))) (node (node (node (lf 4630618117) (lf 900822184887795736) (lf 4630618117) (lf 4630618117)) (node (lf 96218878664867) (lf 1035937872572366920) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 1130517868967493702) (lf 16040845519) (lf 16040845519)) (node (lf 3277079) (lf 7674755355251759988778) (lf 3277079) (lf 3277079))) (node (node (lf 1433735) (lf 16644276344) (lf 1433735) (lf 1433735)) (node (lf 483379) (lf 1130507969201946632) (lf 483379) (lf 483379)) (node (lf 778273) (lf 747672311913824264) (lf 778273) (lf 778273)) (lf 3211601)) (node (node (lf 48929945346069) (lf 102261695397942) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223028256) (lf 1130514567211335702) (lf 175926223028256) (lf 175926223028256)) (node (lf 1957999) (lf 6125039689778361270292) (lf 1957999) (lf 1957999)) (lf 1277963)) (node (node (lf 1318945) (lf 12483117114) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 1130500274633703462) (lf 48933166964805) (lf 48933166964805)) (node (lf 206716307161192) (lf 7674593220167616217120) (lf 206716307161192) (lf 206716307161192)) (lf 1026930675263766600))) (node (node (node (lf 581639) (lf 704536) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 15302606948) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 134706147213416) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162411) (lf 936857586492899398) (lf 3162411) (lf 3162411))) (node (node (lf 5436219409) (lf 119858310594604) (lf 5436219409) (lf 5436219409)) (node (lf 2031801) (lf 1130488178260787212) (lf 2031801) (lf 2031801)) (node (lf 15504007331) (lf 7305793433487435923464) (lf 15504007331) (lf 15504007331)) (lf 3391851)) (node (node (lf 87421711769747) (lf 1144024264971190326) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 1130517866014703642) (lf 1597507) (lf 1597507)) (node (lf 16040960209) (lf 8191327227616722354196) (lf 16040960209) (lf 16040960209)) (lf 116559776374828)) (node (node (lf 12013838499) (lf 954873085050814528) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 1103512761730449446) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941693) (lf 828753601907441700) (lf 1941693) (lf 1941693)) (lf 14228185174))) (node (node (node (lf 106507) (lf 14630600728) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1035953272848695396) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882073) (lf 6051207670890045292552) (lf 66526426882073) (lf 66526426882073)) (node (lf 3424567) (lf 972881980096708670) (lf 3424567) (lf 3424567))) (node (node (lf 5570256915) (lf 9150449846254446313516) (lf 5570256915) (lf 5570256915)) (node (lf 12953559227) (lf 1103492968776024076) (lf 12953559227) (lf 12953559227)) (node (lf 61029942616103) (lf 6272568601973985820684) (lf 61029942616103) (lf 61029942616103)) (lf 3539321)) (node (node (lf 86322065875085) (lf 139646433148982) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940559313576148996) (lf 1130512368859136032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056437) (lf 6494001593950499291158) (lf 2056437) (lf 2056437)) (lf 136348502523958)) (node (node (lf 125355869642914) (lf 1035947773948379200) (lf 125355869642914) (lf 125355869642914)) (node (lf 972888033719779464) (lf 1130517867491098672) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3219847) (lf 8191246171619522560036) (lf 3219847) (lf 3219847)) (lf 126458468065382)))) (node (node (node (node (lf 1204363) (lf 126454307012632) (lf 1204363) (lf 1204363)) (node (lf 7046733833) (lf 119860189904968) (lf 7046733833) (lf 7046733833)) (node (lf 6375989319) (lf 1130517868430622782) (lf 6375989319) (lf 6375989319)) (node (lf 3211535) (lf 7674728331454972461094) (lf 3211535) (lf 3211535))) (node (node (lf 253969) (lf 116561118724160) (lf 253969) (lf 253969)) (node (lf 4362477613) (lf 1144039658134257764) (lf 4362477613) (lf 4362477613)) (node (lf 8523604055) (lf 828752500516749320) (lf 8523604055) (lf 8523604055)) (lf 3162439)) (node (node (lf 1237015) (lf 1117012565899018284) (lf 1237015) (lf 1237015)) (node (lf 140200686117051) (lf 1130525562193559572) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047274569) (lf 101164465848332) (lf 7047274569) (lf 7047274569)) (lf 14630838296)) (node (node (lf 6375858207) (lf 109963645616186) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 1130512369127571492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121147479) (lf 999881587628425238) (lf 8121147479) (lf 8121147479)) (lf 105558888153099))) (node (node (node (lf 10000343173) (lf 12885426200) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 1736790) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448521) (lf 1130534361642156102) (lf 14027448521) (lf 14027448521)) (node (lf 3195163) (lf 7674728336952530599984) (lf 3195163) (lf 3195163))) (node (node (lf 1695919) (lf 139652205084798) (lf 1695919) (lf 1695919)) (node (lf 102266595197074) (lf 1130514566271811592) (lf 102266595197074) (lf 102266595197074)) (node (lf 729121) (lf 7674638242969750470664) (lf 729121) (lf 729121)) (lf 3178841)) (node (node (lf 18143619751945) (lf 12885426230) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691421873) (lf 1130534358420930582) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826438324303) (lf 738671709728833556) (lf 69826438324303) (lf 69826438324303)) (lf 14228357259)) (node (node (lf 106113677893777) (lf 1026922976333447226) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729796874311) (lf 1103489671985922086) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905708437720) (lf 8191120068630932701216) (lf 136905708437720) (lf 136905708437720)) (lf 1106006))) (node (node (node (lf 1630343) (lf 868376) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 17047437438) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098995421161226388) (lf 6493884492663606050824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3391789) (lf 1071965575314260038) (lf 3391789) (lf 3391789))) (node (node (lf 14026940557) (lf 1144008871808253996) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 1130493675819008012) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339076) (lf 7674737322161552801800) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309935)) (node (node (lf 120407060603027) (lf 15435874358) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 1103472079396962336) (lf 5033746499) (lf 5033746499)) (node (lf 15973843152) (lf 828750302432985110) (lf 15973843152) (lf 15973843152)) (lf 1144008871808172043)) (node (node (lf 15235080355) (lf 12885606464) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614661) (lf 1130507971483648042) (lf 114912455614661) (lf 114912455614661)) (node (lf 1720444884563640414) (lf 765702103586127908) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 126458065379430))) (node (node (node (lf 1155211) (lf 94568469413932) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 1144050659022061688) (lf 4228243499) (lf 4228243499)) (node (lf 12691900403601495359512) (lf 7305586267904576503816) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3440955) (lf 7969930296323065118788) (lf 3440955) (lf 3440955))) (node (node (lf 14161191059) (lf 9150485875051465343020) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 1103503963892465676) (lf 12953559197) (lf 12953559197)) (node (lf 108203214782563847118798918) (lf 7010456379322219577356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359103)) (node (node (lf 103914654638221) (lf 136354072559670) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377182403) (lf 1103500666699710496) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056439) (lf 7969741119849947774998) (lf 2056439) (lf 2056439)) (lf 900822189115768890)) (node (node (lf 1368103) (lf 9371981922920320254016) (lf 1368103) (lf 1368103)) (node (lf 1486230763019452426) (lf 1130534360165761072) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3350935) (lf 1071946878650482724) (lf 3350935) (lf 3350935)) (lf 139652607565950))))) (node (node (node (node (node (lf 286739) (lf 1117019160485757030) (lf 286739) (lf 286739)) (node (lf 126455045701766) (lf 14631370824) (lf 126455045701766) (lf 126455045701766)) (node (lf 119860593516682) (lf 138002266783818) (lf 119860593516682) (lf 119860593516682)) (node (lf 3178761) (lf 792724800862027814) (lf 3178761) (lf 3178761))) (node (node (lf 9887652990688889487364) (lf 1026915283510263852) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 1144040757645852758) (lf 11879702699) (lf 11879702699)) (node (lf 16644776136) (lf 6125039683181291503624) (lf 16644776136) (lf 16644776136)) (node (lf 3309887) (lf 936857581124190278) (lf 3309887) (lf 3309887))) (node (node (lf 14161240211) (lf 11543593004) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244527) (lf 1130534357749841932) (lf 35738356244527) (lf 35738356244527)) (node (lf 1108016365720846534) (lf 7010510422517748121612) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 10469179399)) (node (node (lf 846764701413179532) (lf 1144039658134208566) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1026937276696404162) (lf 1103473179177041956) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2056371) (lf 855785094336987158) (lf 2056371) (lf 2056371)) (lf 102263641784378))) (node (node (node (lf 1597603) (lf 1026915279751708696) (lf 1597603) (lf 1597603)) (node (lf 58827026571307) (lf 1026940575230492744) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966989007) (lf 1103490773510832196) (lf 14966989007) (lf 14966989007)) (node (lf 3178773) (lf 936839988938145830) (lf 3178773) (lf 3178773))) (node (node (lf 1302673) (lf 1144024266984898632) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 1130491476527284232) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610177917086) (lf 738665112659066888) (lf 122610177917086) (lf 122610177917086)) (lf 3342663)) (node (node (lf 84023517546408279781031942) (lf 864793387331960886) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1144019871287689374) (lf 1130494776001740822) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1630363545429098570) (lf 8781541968785162420236) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 136348502523928)) (node (node (lf 10671579287) (lf 8486403096093294919738) (lf 10671579287) (lf 10671579287)) (node (lf 927851487757353094) (lf 1130525563267301412) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7986667575) (lf 7674611231267590848538) (lf 7986667575) (lf 7986667575)) (lf 1144019867529101376))) (node (node (node (lf 13221601413) (lf 13422362648) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 16644735096) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 1130534361910591562) (lf 14295916739) (lf 14295916739)) (node (lf 3211553) (lf 936853188446388286) (lf 3211553) (lf 3211553))) (node (node (lf 3288473613) (lf 1035953269090599012) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1130525561388253192) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 882806691161735176) (lf 6913040483) (lf 6913040483)) (lf 3539297)) (node (node (lf 10330573015638421454856) (lf 1035933474257109046) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115557171377) (lf 1130500273828397082) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911055) (lf 747678908983590932) (lf 16040911055) (lf 16040911055)) (lf 136349911810059)) (node (node (lf 1335331) (lf 1117012566838542394) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 1130514568285077542) (lf 48933703852101) (lf 48933703852101)) (node (lf 2089211) (lf 101165808025632) (lf 2089211) (lf 2089211)) (lf 15301959780))) (node (node (node (lf 79174032212100) (lf 136353669906456) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488486564) (lf 16643981418) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 47834326425623) (lf 828743704423596040) (lf 47834326425623) (lf 47834326425623)) (node (lf 3391797) (lf 118759604682840) (lf 3391797) (lf 3391797))) (node (node (lf 14027071633) (lf 837764095804915756) (lf 14027071633) (lf 14027071633)) (node (lf 105015911276699) (lf 1130500272888872972) (lf 105015911276699) (lf 105015911276699)) (node (lf 1099008066820260036) (lf 8191291192222633558024) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3252619)) (node (node (lf 6862900449933387776138) (lf 125358553464886) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 1130496975696117792) (lf 13624729795) (lf 13624729795)) (node (lf 974947) (lf 6125057705276382412822) (lf 974947) (lf 974947)) (lf 109960223064118)) (node (node (lf 368677) (lf 116561118150720) (lf 368677) (lf 368677)) (node (lf 119310502125705) (lf 1130522265135022122) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203773386943) (lf 855785095276511268) (lf 140203773386943) (lf 140203773386943)) (lf 126450683002891)))) (node (node (node (node (lf 1138821) (lf 136347495776267) (lf 1138821) (lf 1138821)) (node (lf 2617548809) (lf 136352864600136) (lf 2617548809) (lf 2617548809)) (node (lf 5436465227) (lf 16443179112) (lf 5436465227) (lf 5436465227)) (node (lf 3326217) (lf 909828290939273254) (lf 3326217) (lf 3326217))) (node (node (lf 86321394720901) (lf 14228357174) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452199) (lf 126458467795046) (lf 11745452199) (lf 11745452199)) (node (lf 120410684874907) (lf 7305631303900850290696) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440961) (lf 8781650087062056714310) (lf 3440961) (lf 3440961))) (node (node (lf 117108525670547) (lf 119858310856748) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576148527) (lf 1130494775867523092) (lf 34638576148527) (lf 34638576148527)) (node (lf 1108016365720617126) (lf 7453250294686092181516) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 102263641554968)) (node (node (lf 4228128799) (lf 954868686601584698) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276495052932) (lf 1130500274499485732) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224480056518695862450) (lf 101165136936982) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035930177937129530))) (node (node (node (lf 4630585349) (lf 7113981976) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1144034165542338632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 134703328591940) (lf 16040714443) (lf 16040714443)) (node (lf 3162391) (lf 7305766430581369323562) (lf 3162391) (lf 3162391))) (node (node (lf 1433739) (lf 15302099044) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 1130500272620437512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1144036915530023070) (lf 7305658325498614562824) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244363)) (node (node (lf 10604437638) (lf 119859250151478) (lf 10604437638) (lf 10604437638)) (node (lf 1581121) (lf 138001058545686) (lf 1581121) (lf 1581121)) (node (lf 1941733) (lf 7674521155976508391444) (lf 1941733) (lf 1941733)) (lf 10469425163)) (node (node (lf 14966579351) (lf 14631256122) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 1130534359360454692) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139654621749478) (lf 7969732118148251156512) (lf 139654621749478) (lf 139654621749478)) (lf 109960223178824))) (node (node (node (lf 73735) (lf 1117002666804314136) (lf 73735) (lf 73735)) (node (lf 1351106279510458404) (lf 15435874390) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 981901281160872082) (lf 1130534362313244752) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260711) (lf 891820490707484740) (lf 3260711) (lf 3260711))) (node (node (lf 5435957257) (lf 900814488306368556) (lf 5435957257) (lf 5435957257)) (node (lf 1573049) (lf 1103463281961631756) (lf 1573049) (lf 1573049)) (node (lf 15369789635) (lf 999900281473581064) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 1270031589404983306) (lf 116561654906934) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 869299194305052832) (lf 1130512368456482842) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 140203773452495) (lf 8191246162823429537812) (lf 140203773452495) (lf 140203773452495)) (lf 900814492534374444)) (node (node (lf 6644097059) (lf 9371981919621785370682) (lf 6644097059) (lf 6644097059)) (node (lf 48933166948361) (lf 1130525563401519142) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056381) (lf 8191327234213792120864) (lf 2056381) (lf 2056381)) (lf 868363))) (node (node (node (lf 109960827576454) (lf 7114244120) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707709976289488437388) (lf 136353669906518) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973401673) (lf 8191020976244990836744) (lf 5973401673) (lf 5973401673)) (node (lf 3522869) (lf 8191246185913173721150) (lf 3522869) (lf 3522869))) (node (node (lf 1543675923) (lf 8412580083304722071596) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150619963546) (lf 1103489670241091596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099008066820014244) (lf 999873891047030792) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3449251)) (node (node (lf 8043618172539877081226) (lf 14630436918) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 1130507970812559392) (lf 15235375299) (lf 15235375299)) (node (lf 679987) (lf 7969732112650693017622) (lf 679987) (lf 679987)) (lf 125351036895243)) (node (node (lf 125905692565667) (lf 1026926274868330560) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013001) (lf 1130507971886301232) (lf 119311039013001) (lf 119311039013001)) (node (lf 1148555359906676926) (lf 1071957877390688292) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 139646433148939)))) (node (node (node (node (lf 1204359) (lf 10469425176) (lf 1204359) (lf 1204359)) (node (lf 7046750217) (lf 116561655185480) (lf 7046750217) (lf 7046750217)) (node (lf 5302214727) (lf 1130511271360757822) (lf 5302214727) (lf 5302214727)) (node (lf 3260685) (lf 101166210678822) (lf 3260685) (lf 3260685))) (node (node (lf 774698310208405636) (lf 12483526714) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452263) (lf 139652607492202) (lf 16040452263) (lf 16040452263)) (node (lf 1126020317460381850) (lf 6125057697579801018376) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195205) (lf 1071978764487688286) (lf 3195205) (lf 3195205))) (node (node (lf 116558232961156) (lf 1026940573351444524) (lf 116558232961156) (lf 116558232961156)) (node (lf 96111964126363120197550110) (lf 1130507970007253012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7047274597) (lf 7969786150348663422988) (lf 7047274597) (lf 7047274597)) (lf 1105944)) (node (node (lf 6375596059) (lf 8486367067296275890234) (lf 6375596059) (lf 6375596059)) (node (lf 56630687883331) (lf 1103489671851704356) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023543) (lf 891795196571336726) (lf 2023543) (lf 2023543)) (lf 900825487650652224))) (node (node (node (lf 2483200005) (lf 119859250151448) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 9150620998433449492552) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297862) (lf 1130525565549002822) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326231) (lf 855785096081817648) (lf 3326231) (lf 3326231))) (node (node (lf 1695879) (lf 17046929534) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 1103489669972656136) (lf 3959873587) (lf 3959873587)) (node (lf 6376071249) (lf 6494019600652427411464) (lf 6376071249) (lf 6376071249)) (lf 3244369)) (node (node (lf 18143619768329) (lf 1116994970222805046) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187619047604256) (lf 1130517865746268182) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69826438324327) (lf 828750302298767380) (lf 69826438324327) (lf 69826438324327)) (lf 1278091)) (node (node (lf 4362346521) (lf 136351925076026) (lf 4362346521) (lf 4362346521)) (node (lf 57729259987013) (lf 134702523793446) (lf 57729259987013) (lf 57729259987013)) (node (lf 206716307161176) (lf 8191102054232423186464) (lf 206716307161176) (lf 206716307161176)) (lf 1035937874518523976))) (node (node (node (lf 1122439) (lf 1785880) (lf 1122439) (lf 1122439)) (node (lf 130304007577771) (lf 15436824678) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098997070630109380) (lf 138004682096744) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195179) (lf 972886383511928902) (lf 3195179) (lf 3195179))) (node (node (lf 9731940489) (lf 1026915279751790636) (lf 9731940489) (lf 9731940489)) (node (lf 16644571321) (lf 1103469879031496716) (lf 16644571321) (lf 16644571321)) (node (lf 1035953273856082082) (lf 7674728314962298044424) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3441003)) (node (node (lf 102815008792731) (lf 1736758) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 1130525562596212762) (lf 4765294659) (lf 4765294659)) (node (lf 16040960177) (lf 999880488116797460) (lf 16040960177) (lf 16040960177)) (lf 119858311290924)) (node (node (lf 15235063971) (lf 900825484362317888) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 1130534359494672422) (lf 57729796874249) (lf 57729796874249)) (node (lf 137455329968316) (lf 7674593222366639472676) (lf 137455329968316) (lf 137455329968316)) (lf 14631469191))) (node (node (node (lf 221195) (lf 139652607492120) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 125358553514084) (lf 4228259887) (lf 4228259887)) (node (lf 8120901705) (lf 6124994647185017716744) (lf 8120901705) (lf 8120901705)) (node (lf 3522871) (lf 7674737355146901635140) (lf 3522871) (lf 3522871))) (node (node (lf 10134659219) (lf 109962706092076) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 1130514566540247052) (lf 12685107373) (lf 12685107373)) (node (lf 57731273252903) (lf 6493929530858903093260) (lf 57731273252903) (lf 57731273252903)) (lf 3187075)) (node (node (lf 103914386186381) (lf 125358956118070) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459221259681832964) (lf 1103492970118201376) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 2007267) (lf 828753600967917590) (lf 2007267) (lf 2007267)) (lf 139647037456438)) (node (node (lf 125355399856260) (lf 1144034165005467712) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882211819656) (lf 1103500667773452336) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 3227907) (lf 891802893152731172) (lf 3227907) (lf 3227907)) (lf 14630600711)))) (node (node (node (node (lf 1335435) (lf 94561624227864) (lf 1335435) (lf 1335435)) (node (lf 7046832137) (lf 1026930672914841672) (lf 7046832137) (lf 7046832137)) (node (lf 7449731143) (lf 1130522266477199422) (lf 7449731143) (lf 7449731143)) (node (lf 3244303) (lf 7674737338654227218470) (lf 3244303) (lf 3244303))) (node (node (lf 385041) (lf 105563585953856) (lf 385041) (lf 385041)) (node (lf 3288702993) (lf 1130480481410842632) (lf 3288702993) (lf 3288702993)) (node (lf 12913288357382309134366) (lf 7305649318299359805448) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3211591)) (node (node (lf 47832447000599) (lf 9150611975841031946284) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200686117039) (lf 1130534358286712852) (lf 140200686117039) (lf 140200686117039)) (node (lf 8121032805) (lf 7305766414088694906892) (lf 8121032805) (lf 8121032805)) (lf 125353386082328)) (node (node (lf 10805829787) (lf 954873084648161338) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768159698950) (lf 1103492970386636836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147447) (lf 828752501724708890) (lf 8121147447) (lf 8121147447)) (lf 1026926277217255488))) (node (node (node (lf 11074084997) (lf 116561117970456) (lf 11074084997) (lf 11074084997)) (node (lf 837765199746654346) (lf 1786068) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027399313) (lf 1130517869235929162) (lf 14027399313) (lf 14027399313)) (node (lf 3244315) (lf 936845486496284720) (lf 3244315) (lf 3244315))) (node (node (lf 7600842271574581133446) (lf 136349911810134) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 20669939748) (lf 1103496267042521096) (lf 20669939748) (lf 20669939748)) (node (lf 663585) (lf 8191147077034557440008) (lf 663585) (lf 663585)) (lf 3277151)) (node (node (lf 48930482233365) (lf 116561117970486) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691421857) (lf 1130491477735243802) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826438291535) (lf 6494001592850987663380) (lf 69826438291535) (lf 69826438291535)) (lf 10470088790)) (node (node (lf 88521290514576) (lf 1144016568389910586) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120453641) (lf 1130511269750145062) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905708437688) (lf 792721502327144480) (lf 136905708437688) (lf 136905708437688)) (lf 1785991))) (node (node (node (lf 1122313) (lf 16643981336) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070629994644) (lf 5903624711100845686792) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3440941) (lf 972891881070067792) (lf 3440941) (lf 3440941))) (node (node (lf 10805715081) (lf 7379535393577343860780) (lf 10805715081) (lf 10805715081)) (node (lf 1414164371814629418) (lf 1103473177566429196) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339044) (lf 7969885227341442498568) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3482023)) (node (node (lf 120409073885339) (lf 868406) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 1130493677161185312) (lf 13356277955) (lf 13356277955)) (node (lf 15973843120) (lf 7674566193072293806102) (lf 15973843120) (lf 15973843120)) (lf 102263641554998)) (node (node (lf 12013887651) (lf 14631305280) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 1130511270018580522) (lf 119310502125765) (lf 119310502125765)) (node (lf 1720444884563640382) (lf 828759099465662500) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 136353670029432))) (node (node (node (lf 1269899) (lf 900814493943660588) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 125358956118102) (lf 7449468971) (lf 7449468971)) (node (lf 136903762026697) (lf 7674521149379438624776) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473723) (lf 936856481612562500) (lf 3473723) (lf 3473723))) (node (node (lf 10403111059) (lf 9371846803936382615596) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 1130525561656688652) (lf 12684992669) (lf 12684992669)) (node (lf 108203214782563847118798886) (lf 7969732107153134878732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3383707)) (node (node (lf 720662262378037388) (lf 139652607492150) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377215173) (lf 1130525562998865952) (lf 125908377215173) (lf 125908377215173)) (node (lf 2023651) (lf 8191102048734865047574) (lf 2023651) (lf 2023651)) (lf 12483354682)) (node (node (lf 6912663591) (lf 1116998268758081600) (lf 6912663591) (lf 6912663591)) (node (lf 1486246156383641610) (lf 138001461477438) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 3449251) (lf 828755801064947750) (lf 3449251) (lf 3449251)) (lf 139652607598718))))))
set_option maxRecDepth 524288 in
private def p29662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173c0c185c915ca2e3412688848be30a5402d8f410be13ed62e785cb0b8e17ec0d18fb386a60c927d8cf7d01413ebe37386329f5b016c0334f7d8c661b9c30f46639daa04822fdc2951ef90a860508623054217ec3314fab9d7615827d4cfa916ae066c5904fa98326065c59c4fa78a4a2cd27d2c07700f22d127d1c0d5019a2b027a8c07d02f23d42317c6f70c5d3e8601d80969f0301447c04f9f81423d567aa86068be317c414a8f8580b6080a7b5c219048e30540338abc982b1724292891a8be3173c2e6829500fa17c4133801300fa17342b080dd012d2e665cc8aa907722e722f8c5cb1f3d07ee2e785cd0b9630542f8807d03f63e1414a8f6b04ce3e7e0ec82429f3b0cbc0dc4f9b8b96171c1a083249f0b07ec5d785f11e8e2f5c1078f849ed7172c2e38f6a9f0b2b3401d8ec09ed73dac1924f8380fa02527aec1731f1507ee0fd8f5d016a3e147c18acc9f0b17c460a8f5d052a2f5c12f821317f93e0e2f880451e8e019a7aec5f1182a097c5fe825917da01147a38f851d822b322f8c5f1015a3e6a2f8cb07182a3e5c7a48b85018a0a2c03a85f117da3e0c7cd80b3036206b40d48c53167a2d6c0288f4f1eba3e34050827b04062f5a7cdcc151f2e0a2c2e585c71f353e0e60a8f970516172c2e38f831f373dac1944f83960e30547cb8f49170a008c7ba8b5b0be22fb42e785cd04da07445eb827b00a603147ae8075036206b46298f8316793e6637c863c8be32c1c60a8f971e922e140628f5d051601d412285cb0b8e094c1218baf004600cc7ba8b5b010e18442f8863b1f320ca40d68b3d01e6053a7cccc151ed63e5e2e785cd0b9609ac137808105223e4a7cac26f1f27074c1214f91885a12ba34ec6f70d393e3e37c861c9e93068c2e585c705160d141944c159e9230527c6c0f31efd3e2e2e585c91f1301fc0b54f71865a0a2c1a94f499ed22fb42e585c71e92015c05980b5159a0ca47bc8341170a3e145fe4f498b96171c7b88f791e922ff41a083291f0f029c1574f798b96171c0d1834306513d267b48bed1e92091c5d78249160e3dc45c28f79159a3e1602780d11eba09cc03c8f7d036206b40d48c53167a2d6c7c1cf4f1f0303cc0508f7f8c3a17d62fa863d029d3df62e58f7b8b8e0cb27bcc0451eef035c0334f7583523cc27b8cf491ed22fb4054829505162f5c5fe824704922ebc583804504263dc27b9c0f702513dc60338acc9edf18d436d864e9edb18bc37b86069ea71be43144f499ea6172c2e3832d1e920a541458bd717fa08340fa8bae9ea717243ab80a70352068c7a94f6b868230527b4c5cb1ec702047b14f678076019a7b2c7010dab1bec36a4f578b9617247ab4f63852208fa0fdcb851ec230520fac1f5002607ea7b0c5cb0b8e0d0c1924f5f87da3cfa7aec1890b9617240c5818d16b62cf47adc07f1ead3d662578c529e933d2c7a44f5781fe05ba7aac6f70c353d4e2e785c9110a060c0c08043012d3d4602180929e9f172420e84191e9b30f47748c469e97172c2e380b3016a0cb27a4c5cd1e920a2c2af4f499e8e172c2e383251e922b3460a834117fa084c10c8bd71e822eba7a4cf3d00cd3d1e2e585c71e8b029c054832c9e87016c14a8f4183a2080a79fc05700d93cf62e685850aea00fc02084ec9e773a9c2d94f3980ba0d7c1d54f37802a3cd601381f29d6f010475b4f3381be019a798c5cb0b923cbe03f816e864f10c42574325864e02e419246778a8a17aa301c6030ced3c4e78986789e5b076c0ee858e9e57164423f85bc9e5316542eb4f278b321782792c6eb0ccf1bec3334f238dd616da2ffc6ed0bfe1a3c19946b38be21acc21d4f218872158278fc0bd09593c760eb80288c0b18143454f1b8b4a178278cc1b706693c5e34586718dfe19c2334c669066a17fc3474f158dfa3c4e37f86649e23047c1654f0f8b8e16a42f54639820a163a300c6010c713c362c885ab0b7e0d042b14f0b8b2216f2784c5ff0cea0b2a35dc6ff0d753c1e2e582ed05de0ae411e4f059dfe163a781c6ef0cd13c0615682a5017d3bfe011802509ad3bf60f0829304793bee2d38473023e11aa77cc2fd0bad08ee148823a9def0a3c11e4ef58b26115a779c5a5061a0b22778c4311d8d3bbe18e82ec9ddb015c775c0e100cd3ba6041842b06ce102a773cee719ca0ef466f4ee79dba33a41e08cdc85e3172c17b82f09dcb172c1784ee3814e02ac2534ee18b8e0bec2eb4edf815602ec0df4edd87a60eec6714edb80ba0e9a76cc05701be01a276bc6a31dab1b6c31a4ed3816202dc01441d783aa075c2c74ed180ba10ac1d34ecf8b521292766c55d0aca0a34765c435017d3b2607e844e9a9f355469884651a9d3b1e0d284a68b8716ac2e14ec581be06840df4ec381be3b0602b80669d7f037c0e2c05707da01a20e0c1c5014e07022e2c5910b8917062c885a90b813af602b80e100d5100e0418361080512a6212805d07ba0d7c1d444a5895202ec2524ebb834a3ae621384aa9d6f015c07183eb00d1100e21184029d6b10941f283a69d67167c23d85b69d630bfc2eb4eaf852608fa756c1d904753aae2da84df0dd61b2637d86c89d53177c753c6e91d4b1bfc37e4ea3820e05a2750c5890b0214342838e9f852e080a74ec59f0b6d111e223844900513a6e15b830505bd082e0ec828f04153a66238847712a1) (ReplayFast.packedGroup 6 0x13c429c85531e9e314a857c5c70b960a2c80f4f938b962e3c5ec80811f2503de07b90a8a15b0a342a950a7a14e2d6a840c1d3210142ae02c812ca15301640d7812aa14f0b745f650a588162fca84dc05901ee426a34cc6e70d31428e0e9826aa1430a1c5d9509f81ee407284ec0592137068409550998d121a9a84bc07d0b96095411f50959ffa424e79290349fb73f6c0505091808a0964847c1d303e5423630e80a0a117032c0618b63205e2b82844c0f101de2d0c7ab8b26a10f2f6416e8beea10b02048285083a0aa0ce2840c5cb0102094c1205069826641a283fc2970abd41f62d882d4a0f7013c061808700ca41e63058614a0ef016c820416b80fe173c2e485cb05120abc05380db02d641d679880f9030d41ce14e8338a0e301fc2e785c90b960044024804502da05bc0cf8186a0df0c24199506d8b9e17342e5826f04da41ae1438242a0a3172c8284faf8e0219ee37d867a8c93013c065818d037204847d78648a0d304f4591506783520a54194506580ae00f4799506380ae00f47755061855207ca82fc6b920bb1a2430c505b80ba10941af83a6a0b3036c12f82aea0af01f406d825f01254156376868ea0a7086c5ac505183b20a3c121504f8b92171c252504d9672176c59e504b8512080a329c6df0ca54126595821f16753d560508f5500c940f6008803b030e05b233cc679207a17244bd85c90b8e0c4454b5047a08e2c8c0a18aa2a08f04ec09c8aa6a08b2d1c10f8b58a087016407b812ca0830a247a046798cf240f62e485cb13892a2e2e780b9014e067c81e82ae8cf32a2c2ba85850b9a0ad417086790dfe199415f81e503d613a44c14ffd8b3216d2545c2b7151607947fe503f83e640f612f818680db01b45da4a8b856e0b8433c86ff0cca0afc0f585750b0a173427485c915151bb637786eca0772d2c7ab8b30a0730ad416046058666181433c50378b4612742f05035856a0afa819cc1b08363092818c07f0b96090411f802301723cc2817c19f1eb93d5e0d38f56a05701fc2e485cb205540b603f85c90b9600ac0168aed162e40ae07c817502d93ece15b831105c13d4606c8f508dfb1bfc37e8f268c5318a437c860898232d142928b52873f0a6c7d985f1073e2ee410a8c10a04300fc81050298b8e0a64813c5cb06593ece2e582990b8e0cb41cf829b03463eca812c429017d3fde139827517653fa621a84aa961b087c5e9439f961a0a6c036902505323de48138fe91ed23e942e485c70b963d2c192832d065e06c47fb8b2717660e7c5e7805104e60a84804c41d083240227fbc29b0406004c0e890211fee2b2c10c8baaa04f171c2e581ad0659409614d806d0532171c2e5901ea04708645c4501f83520cb280ac0f91ee93fde10d821f15562aa40e881f2961b405480182991ef20a6c8108011007a00fc7fb901d203e083458681311649408602b85cd00ce038c2b2501f8b92209280ec059035a04a280dc40b2033108c2b05017856a3ff280ac213042a2b2a7f4cfe91642062c591500385363f9a331c6630a7f014c310864f014214fc1004f8f845e02847c786568cab1bdc32a4adda0062b745724f218b9a3c82809c5c917c63ba45f0501196522c44556900d82660482063c0cd018e2a7a803c20d04262aa2801c24d04922e327fbc03f041a2d7a7e1c1ad17993d86324860b8dce182a5e6c059025d17e62e48abd1dd22aea036c1fb0be2172c2e3806d00b206b47b0832d015e02f41488bb302523d5c2e785c9004a03dc2058181178e1494460406d8be217e41cf85cd0b92171c593806d031a066c8038b628bf3172c039807700f22d0c5d981a91f850e7e06080cd1556015c801406d8be22c9c02881fb201609e4050861f0bf218cc350900d176601b47b08b6280db01448058ff7026e04c409c8aab161e2f3402b803d00da0f9c1f68ec117862efc05380ab17a60d5c80084f3073d3fde7fb80510b92171c09184a5179e11a424e8bc3152e3ba4807c525178d40362e58081052208fc1218f97002600640e98b8904323ddc555500b8b92106c20f9009978e3ba45e150079f562f3a802c05101423df40935003819a031c5558f6715c13fde07680f31fed40062e485c708d212bc5e74fff81aa02827fec2bf1e260b827fdc6ff0cf13fe607381c29f4703340638fa31f962a7a7fbcf7516853fd605d832c9fe717247f8c083080d3fbe06880cd154d3fb679285b49fd701f404b4fe9831a064c59f4fe78b9a157a7f2c46315052b761238adc9db300f476c4fe3978e13ec6184fe18df2184a7efc5c916862d4c27d8ee9169d024e022809280d30f940344fdd88623f127edc61b0dee18427ecc5cf007600f40c24fcb88463f2a7ebc41b083e30c22fec6a7014217f43124fd58c3e02827e9c0a10736187c7e8c6e70d413f3e029805517853f360e382429f9701f47e4c5c9080d3ece2e785cb0b8e3eca7e3c35d08d20e7a7e2c5c90b8e12ba7e1cf3105223f0601182429f7f3d745b44fbd8b92106c20f8fb597e63ba45f84f5780fe3d5a60acee9186d17c60fd85f1182a3ed27ddc5cb0b8e068c1964fb9807a019a7dbc0831ed7108c05f4c159f2e3da414a805b0b9e172c2e485c71ef23d1c1968203015a02ec0d48013004e07440c1840b182a2b9c5c78bd90496221260acfb71ed63054123824915b93dae7b58ba09f6f)) (q (ReplayFast.packedGroup 6 0x33413b82a0971317242e385cb128627dc1888992812704745b180b91f762eec0008b430b92172c16e8993017204745b18fbb177609f40d28bcf201206ec0498bb506922ee2049c001168601dc0c480a7015a013c06682a1048a09241238ae101262e2208ec11d18723f247cd8bb89f93047461c8b0d961a2ed261ccc391f63084c7c6c21717f530e60d88f9b181a30e41078b92987300045a480770196062405d80ad009e42045ed8f8d04f6028420c8fc9180d2efe154834e823b06d408e8001209e06ca585c0bb014e1102545c5c90949192601580868c2f13c42a9453997da42045d7430b8aa62ff2000c189017602e405685c90b9606a40d5819f0a722a2c185800117762f3c5b18bbf176640c41218245004e102c5e3807b218604dc85a908b0372192432590890db62c3c30b902b010e2b82000c19f017602e405685c90b8e421485c812518720002092c07900ea01ec5b38ae517c63f2c3274001a17242140cf81a90312013c0008bdd16ce032c585812501412c2e8428b67050a09dc5f68bd90ab2193e25d8be4824b2a2c0cf908516ce04dc09290b8844f091404340019516067c0d48f570312013c327800120d204dc5b78b0b04fa00ac050861b0dee18440438245049641c45af40018c9e0c2c54581a90312013c1138001205a048413e8fb08c9f067c02f80cb1fde030c3278b68844f067c02f8227218e06a411390cb2172062402781250141432e13e827317dd089e85c819f0352062402782270c9e0494050827d04fe2dbc61290c98ab23d0625d8c1c824b0c2c5458189009e17242e3861f0dce18cc092849d10ed2c2e56c902b1615193e0a58679033e032c0678b7b15b23f2c7a08b78844f42140a58679033e062402780850186432412282270496028430d86f70c8a193c838c1d120e207ca864c0c321720c2c54581a9031202ec059804f010e41ec30a861307621b9c37c86330c3a0494050846904fa09fc60c8c250a0a0eb285cd08506162a2c0cf81ab0352062405380b9009e30845bf8be9019604dc03c827d2192028430d861f0dee1b9c30886450c6642e4090832f066200040778bf9163a0abc8158245010e2bfa864d08503562fa403c8a8b033e2dfc09b80bb015a172485d8c411dd2102c61b83610822107c6168c4918a600bc1dc8fcb15fe156483d824917f142ee05d80b90b8e105c20d8c3718a62e66282855286170c2c0d58539179e3f1c5d3821d18a1191e2928c4086172a2c29c819f0352062405d80b9015a013c2e485cb1732422c5dd8b63026e402485a8bbf176640c41218245004e074c2058b89178e01ec18586f90c26021c570909704322ed2185c61d0c8e028418581b8977f14e485a90091516067c5b1813703522eec845814b0cf20624027807904fa028430d861f0dee1b9c30386a1177e2f1c2928bd717a6019410f83d7176a15645e450b5805600b4570902b161d4126027802f07a201925dfc53920122a2c05d80ad009e1724774840b17860d541b0846907320ee45df50098b9240225ccc0bb017202b42e485c7173230e620c8421083a3d3c2a98505080e30c25ccc1a918722e6410e8c22973330e48428b99209142ce1428bec973330e45cc86a10dce187c0a58679033e0624027805f00f209f405080cb1fde033c5b48b7b21663d062928559170930e65cc86a10dce187c0cf81a90312013c7e390bb172a2d7c03c827d019602825ccca8b017202cc61c90b51e8202ec056804f00be17245d08ee908162e741aa836108d22e641cc50bba10a3f1c5c650b5987242ce05d80b9016602b42e48203004e102c10e8c44987342140a58679187214947e38b8d209308745f54fc7817202cc7a04c39951602e4059804f040608240e884f11f8e30e45d7821d18ad30e62828b9d043a30e2591c219043e2eaa584c3b907352b46278820495173d5c8248f5703562ce485981a9166214e45939085165209f40cf8b230196062402780790142188c36086dd017202cc5458b2503a208142788ad1167a156425d8b3695a3176c2a14a8b9eae087459d4539829619e40cf81ab03523d5c0c480bb0172013c2e385cb161214e45918b311672032c14090b3217642d454580a115a2186c30f802b0dee1b9c308864d041e2c948408b29039608042788553010e2cf411585db127142ee7ab853904262caa29cc19f00be42ec29c90c781963fbc5b44539a1762c240d4814b0cf2067c0d58189017602e40278213041e2fbc5b48f930a721b6c32590c3217143162108f4ea17706a410b8c2321762c24861c5c90b8e172c4bf8309125d42ee0cf820f042e42f485d8bab218342045f550bf96ce42045af50bd81962e0285dcb09029619e40cf81ab031202ec05c804f0a721b6c3258b812173062409b81b8961306a458482c7216f085c6114b0983523d5c58482131f392c267ab81ab167242cc0d48b310502067c59180cb031202e402790b50142186c37b861115162b44015808895173d5c0d58b39216606a45988281033e2c8c0658189009e02e485a80a10c361bdc322902b161204f41078b251516415a85ac07900ea2ca484b8ad0a167172420c841d166a3ba459950b1883202827cecbef058e2caa545c19f1eae06245928b231f3a2a2a327c189014e02e42e785cd04da2d7c7ce82ae8a7309ec0e580790b8e188432780a10402) (ReplayFast.packedGroup 6 0xb7460c8c251dd2189460d50d997c22d9c5f484bb09722f945f390d787c6110286ac5db0c8d434e869827d04fe30645cc8c24a1a742145ee8be117320c5276bc3151dad42ee05d80b90b9242cc8628c3721764332859cb990ab230dc2098c349e9b17247a65069824e04b404980bb01722e642ac904d986e2dd425d8c34a083149460d4f4181e62ca276bcbdd04fe30920d9c40b03660d8460b4bfb9f4a17242e385cb17f627240a980f320992fee85382dd16522fa42ed8469093d122622a8488970304cc0914127824e024c1c980b9016616142be850704112d262788208961317242e385cb13912b4604990850002231633c8c1116b5189629284008beb17242e385db11890c5613e90b28367187c37386a106aa009c02783b915a20e6a093c12d017602b42e48559024e105c2088407187d049e09680bb0b8e02e42ac855309e2024c00090851f4a0624056804f0b9206cc0938beb189a09f41df80a10c3e1b9c350840707360d746224127836602ec2e380b90aa613c40008093210a02b402785c9078a17d43128127073a0e6c234835506ba102c59a81a116f1049e7d281890b92171c2e586a10d461b9c36d861f0c6a028413e8b67168a068459480f308d2049c18a830f1391189602780bb0312024c84280011f4a02e42e3855309e206cc1e28b09034a18945f44b098bea013c05d8189012642140008fa50172171c2a984f103660f145b3862584fa02843129099161117d602780bb0312024c84280011f4a02e42e3855309e206cc1e285c90bea2c2435086e70c3e028413e84a517d12c2602785c90b8e0e6c1ae84a5161117d6049812d0ab202cc25d821d20822e8a185c4bb16a906ce096800103662d2c7cd8b48836704b405d85c7017215642a984f1031206cc6118c4d034606b40d883bf17022cec1858c50836702ec2e380b90aa613c40008093210a3e940c4804f078a06cc5fd8ed716de068459880f308d20e742fa869e9daf04b47cd81a316d92fee8348c2103462dfa0d9c5c70b92129409681b318423e6c60641b3878a04b405d85c7017215642a984f103123d040d681b3061703cc18541b3836a04b400081b31f362cba35bc60b0d6d0c2e02781371dad04b60498001031202ec05c804f0b8e04b45a3830b17de068c0d681b10be22da45958bf90aa62e6409b80f309e22fec5f883c5083a3b5e23481231dae0e72185c093025a02ec05c80ad0b920c2c7de8bfd17322fc420b840717e50c2e0499085025a2f640008b4705ba02ec05c85c90b960c2c5f88ee917e62e6408e8bfc9733171c5cc50a585ba00240a9430b8002024c8428fa5025a2f6413e8189009e028430f86e70d4202ec05685c917f60f14185839b06aa0d74852430b817602e42e384f109e60c2a868c4690bb626fa867cff318612c2605d80ad009e17246208ee9081630dc1aa8361161143367748c40a11711a48024fd79fae30f420b8c469f8f186c0504bafa10a087c5f54b23843e308a29fd0cb04ee2f72096c0931f8e2c8a049d08b161a024c0d0908b16c614fc5e78baf0259422e845853f2055431e06680cf16d215645bd508b825a024c0d08213042e2e045fd8559097631327c9c5c90832107460d8f4f9dd230625d7c55909762f22096c093035a04b45c9cb9305060a145dd4b9397ae0a04612412d9726024c0d6853f017202b42e5812d17ae30946298f4f17da090c0e9820f175d3d3e0008b5b00ee06240278f4f185b028430e86f90c7a08ce16e8150825b2e4c04981ad0a7e00042e4812d179e30845ab8f9317d20b74119841b083e305660a8c4084673e4c5f481cb00022d5c03b8189017602b402785c90142187430f86f90dce195c35082330a4a3104774840b186e0d541b084fb16132c246164f93817202b42e5824313ef074c1078ba6825b024c0d081ad0b9e17242e3812d069e422c7c98b6317762ed42ed89f69f2702e4109820f1f2527de19889f6a11704b4000908b21872d0c1098b46825b10845c98001031202ec056804f0b9204b433c8b4321863e945a28c1101421494774840b0c3e3f7c5a7835506c21b9c5a686a11611430e00090bfa102083c5a0412d8126068405c80b3015a172c84584b516ce090c011812ca17b14241d650b98bb62a4a845c4211726062402780770142187437c86ad012606b405d80ad0b92101c03b84211f763f2660d83ff8a4a0ffa7ddc5c90b8e172c2ed82dd13911a162e485cb0d0a2dba5c9c093034206b400080b90b92172c06580cd0186033c59f8b6f170a2da456c8b7b212e3f2c5b3868596f21a0e16e811d8a4a2712049c0930239185e06680cf1656156459b453f812606bc08ecb27042e2cea049c11d01263f247dd8001042e2d6410b820f04260b1c1408189017602e402785c70b9601dc5c98b69217a42fc0e582dd12720c5c34186850dce1b6c326853f0402185c5c24b93841e084c16380b921160b747c98b9306922e225c9cbdb21022e4a845c5c90b9624ba844c52517b941c61548f68a0d306940d88b6e9f933f247ddc093023a02e410b8c231f762e02371c6fb0dc615c27e4cfc9012540ae10b8c509f930b1c8614093823a02e45b18fbb1776024c61cc5c90b8e172c8618305061a2722049c11d16c606945e7900901723eec5dd8001168601dc0c480ad009e172c0498bb3047e09145c482a9176a))) (q (q (ReplayFast.packedGroup 6 0x187437c86ad0afa0e4c2c28511082201dc1cb90d921720ff47f151179766425c57050b98c3e1b9c35084110afa0e4c2c28511072e43645eb84f718ad0e5e2e485c706ba0e5c62090b9188d44561c990f30c3e1b9c350861d0df218f40ca90e50822417486c84fb2229439662984bb1709417603b8009029d27de1c98399073a0d541ae91071fc6311a049c3bf08220e4c03b804f0b9216142be85c7012630845dd819713ee188c5c9851109f60284549861f0dce1a8424e839c93ef104403b842f18360d744fb90d109ee308a4fbc69f0df21ab41fe46a795da425c5ee409388220e4c21c80770002013c0ca8093172610dc05086a713ee02dc05885c902562c96012840893ef01dc0ca804f0142188436d86bf0c3a1be431e80bd0162052c5fd89f7210211a4592820f164d1a9e30f86e70d4202c41df8411009e17248724093832a02f405b80b1082201dc000804f0b96024c35380a104fa0a045e78bb308d2090c593802302551a9e049842f0822000430e861f0df21b9c31e86a12226436459d80b7025d024e2178195017a02c41df841100ee013c2e59117014209f4140809317660d7484b823f07322b8412286a720ba192288bc04f0c3a187c37c86e70c7a1a848898398a22b2f3c25d8b6296772cec27b8bcf08d22c9a59dcc5108d22cea889c19500ee00241ae815305ba024a888c0a11efa048a886c5c90b8e4432887c35506ba441c61f510d983a3aec5b7510b8b8e172c0c5832d16dd44262e485c71d763d2460e51078b924416041840a9e973d2c05f49b38a6e26ca881cfdd16e944062138431186943fe02d8289017d43f62e485c716d23aec5fa4ad98b92171c87d8ebb16ce425c56c50fb95f6425c5f250f997da425c58350f38b0a15f42e390f297330a5c5cc50f78b92171c000840d095543d62ac8217189943ce1468126a1e3109c21a8c4ea1df020c2e4842d080d3f160008fc4a1db0a1403b8195009e028430f86e70d4200042e485c717c62ecc876832717c143b600085c90b8e13ec8688eb917c914e65f6808120a22f5c1078538a1c70e4c20b841117c604b461f4f4184ee0a045da4f218b9a0a4c5688564969317242e380011fd11e3e5a48077032a0b743c74b498186033c7a0478f8b92020c3c78f2121d631223c7c5c91dd2314c61b841f04fe013c050861f0dce1a84326878f00b6000414490e71892438c5a490d8a1c7020c2e490e28f1f314c13f8c370002013c2c2857d0b962f3c28881cb09f608043c782c7025e2ce284bc287212d2f4e2798bd2a1d7108c203406d80da2ee2873c0830b92439a874c4231fe5439e21180e9180b301420550e58732438e1aa8408984b0a54196462383f630922a1c0a10c461b0436e8542a1c317342ae50df885e3fca86ec213179d4346207804f06ba4342815c5c70aa613c420780cf00ee013c13e80a10c3a187c37c86e70c7a1a8485290d9186e2e648158bcea1b3013c868c3bf073527de2e5905113ed431e06680c315cd42ee5f9904184262f1a7f2c5cd0ac9307e7a58f0095a3172c04082430032173c2e685cb010208fc12180bf03a62b42602c01b017d2e86123839e93ef090c4fb8bce96133fc460d4ad181ba09ba30bc5cb01020a4c12180270b9210bc20540938b962f8c04090510526024a096c4290b0a15f42e3808120a20a4c093c50d0aa5024e1218bc703a6083c5d040018002049c06680c3019e024c5a38ad516aa3f2c2ac8ad08127049c06780cd012602ec05c85c90b9604b40d181a50c2e3fcc5978c0516123084620868318a52c262e385cb0b922c24598c9c9093a26ea584cc05017202ec0498127019a033c30b8b2f1fe604b40d181a10b920b745988c25183614945848fe5183d2c2609681a30176049c0678617180a0b7460e8b091831301605c80bb0126049c06680cf0c2e2cbc09681a50346068484280b30b92171c5ee8be116522fa45f68be50bb62a142318be707c628bc1d3835f17be0f445f54b2f97322fc42ac8c349613029c86b4617825a06940d181a1024e033c0618093210a17242e385cb0c2e301482082dd138a26ec4e490690a4a176c5848b2f167141a66298469167941062e48c211662309460e8aed08d23f2c8208a82980b17242e38bdd16522fa45f684690bb62a12597cb2f180a3d0657f8fcb189130162e385cb21a12cbe5838fcb189d2c266238c410bb62c2230bc12d034a06840d18127019e033404990850b92172c30b8685180a15648438b2f17f130162e485cb183a312416e8b2f88d226ea342cbd90ab22f92096c127019a032c5b4812d1f362db2096c1270196030c56c80cf16f63f2c049908516ce04b43428b84825b049c06590c6824f024c00080bb01721724093812d169e3ba45cc8ad0825b049c0968001012642147d28189017602e40278b2f0342068c0d290d32176028430e86f90c7a053c7a0814f02a203cc16e8b30965f413c0499085165e41a405c80bb024e434c0fd827f025a3e6c5ed4b2fa0d2024c0968127217600048428fa50312013c05090d91f3606b40fd8c0521ba2db42e48ee90002024c8428fa50312013c050861d0df21ab430d86f70c0e2cbc09b90df0c4a301a86fc0bb0166013c1aa8003074e0ec40324c05824e301286ec09321b742145ed50d98c3a1be4356863d1f4a062405d80a70b9205440a7800921b2) (ReplayFast.packedGroup 6 0x2f948738be306ba0ff23abc077085230745f2827d1859101e30e86f90c7a05420d9c003051200042e485c716da06cc0ca910b1e9212bc5e941b383662db42038f9b1f8a3032203c1b31d72000c00085c70512172c1948b6d0b922cc460f82a90ff208ac3ab41b396da000c00081b3080e1e3c5ba8c211fba3062547ca8f18352dd684280010b92171c257811d8b92172c61b8be918a63ba416e811d18811e3e5cc8fc5186d101e03b804f16da000c14481b321a6028430e86f90d5a42142e484071e9e2f743118c191dd23f22203cb6d00060a24842805b000217242e58b9918322f8425d82dd16ea1e3485c41b396da000c8428077009e06cc2038ed70142187437c86ad0a722f7431186251fe6306a29cc61d0df21ab40019085000217242e384af00ee314c5f4878f0c4a3102203c003051242147e28c210b92172c5f4902b05ba101c62041b396da000c144908500b601dc02785c90a723b5c050861d0df21ab47a78bdd0c46189460d808303653d3e5b680030512421402d814b000217242e385cb1e9e039405f878d0ffe176c8534f4f8936000c84285c90b8e172c87285db13920b745f3453996da000c144805b0002172429c84bb16de03943e180be8a73000c1448b6d0b8e154c278908500b601dc000804f0b92172c7a780e5017e020c3c687ff0a720c4c0504f4f80ee013c2e485cb09761fd45b380a105ba14e4203c78d080d18961ae86249d73000c7cd90da966317242e385cb1661025e154809697cf12ec5b34b6d96da2e725e9c195032e30825b6c0030512016c2a382088feb2dbc13e8b668a73187c37386a10c3a1be431e90d121b2444c60d449f8002171c14585cb06520d047a48b6c8007000c1ffc0010b8e0a2c813400380021724001849f183a03a41ff840d0ab240cc3fa8f4e87ff000c24f8c1d000217242e383ff1d7230821ffc003093e307407480770002013c2e481970a7215645c986230142187437c86ad0fea306402e8ee918362a3c05f828707fd2a3e2e4808121121fe23fac623177617242c2857d0b960e4c27d85110fe61fd454789c3017e0a1c5ee82a30456246229cc003093e30745dd8077009e108c2128429183630645c9862306ba13ec050861f0dce1a841cd83c51845127e00180010b92171c24f840d095e14e235fc5c9081a3fc47eb4539881a172429c90c518a6107c20d90cd1efd14e620685c921e63ba42ac8c49083230fa24fc49f00063f142e485850afa171c2e580b1017a109c2188435085a43c48808bc9187e144427d8a8f13862a4c292830921da27d4154823e893f000c00085c90b8e172c5e98fcd093e2f3c5e48bd70bb603a44e487fd0ffe02fc16e90a0893f065403b804f00062f4c7e68b930142188436d86bf0b92171c2e590b707263ba429c849f05ba271486a89c8893f0174000849f153331245f480e9044d127e02e81951f9a00042e485850afa171c2ed849f0ffe438405f828717ca2a641d890bc953317242be85c7145e0f8c5f38f0b08e22a62870c14b0b9e036c07290c1830617d229cc19500ee013c050861d0df21ab431e85391e9a42941fe50b7800217242c2857d0b8e172c2888f7f216e13ec3f989c315260b742ed8c4517d142de30e86f90c7a065403b90c09f9b156487a8bc897a7000c2e485c70b9642dc5c98bd315e610946248bc9189e176c4e482dd17ca42041078ba297a717242c2857d0b8e0e4c2888fcd179e2f5c2ed8bd315253f360ca8077009e028430f86e70c9a02f405885c90b8e172c87084fb13862a4c16e83110bb62fa47e68200a1c3065403b804f0142187437c863d218308cc29c50b7832a000c03b804f085e10a42198c3f179230d41ae82810142187c37386a1216e0e6c1e28c4ca16f13dc62649f78df21ab2113c081050e02fa049c04f077e27da001d04f0126089c001905da16e2eea113c5c90826103c60a40038006024c0008227172641747bf50b981ca02fa82ec077032a013c050861d0df218f40ca807720ba08cc02e861d0df21ab403b8001188a0ff4809505d8c3a1be431e819520b93dfe2e485c70b9630dc61e85db13921ff416e8be1188b0a1c7bf4227800217242e385cb21e60a3402e8ee91efe089c6228bcf17660b745984c45832a01dc02782810142187437c86ad0d660f5c1fe8c448d67013c05086b30c35089e0ca8077009e00241138bb317572eac13e80a09eff172c040823f17f70aac05f4bab80ee3dfa1cbc0e5037d089e0ca8077009e0a04050861d042e083c37c8bab0c7a42948604003812601dc02785c9016202f42068397184230640cb8ee90866306c5c986230142186c30e86f70df2184435683fd0006089c1ffc3ff17b9089e2e59097047e089c57643978126013c1cb8b9d8872438224fc5db093d2bce2e485c70b9630dc5e18c3d0bb6272416e8be12102083c5ce4397832a103405e80b100ee172c217843318622f0c14080a10c36187437b86f90c2218f435683fd000642945f09097047e089c579409380ee013c2e485850afa171c1c98411077e024c8798b930a220e5c6108bbb0c46065c27d80a11526187c37386a1093a27da1cbc393012643cc5c983bf082201dc0a58001009e17240ca80a10c3a187c31086f90dce1b6c31e86a10d7e27dc88a80e5072e020c205801b004a02fc143812b17f50e5e30f86e70d42)) (q (ReplayFast.packedGroup 6 0x10d4036840d0ab2191c5a2827d00c114f6001843500da10bc20680b10ab2191c14680010b92172c3598bc7023a2d4c620828100f214f2359c003086a01b420680b1051a00042e485cb0d663d5c0b7802304861afc13e828117651afe1ae807b077e1564323804f000e028430f86e70d422cec1cc46b3800610d4036840d0ab2191c5a18281000e13dc5ac46a780fe3e2c0b7801701f214e629c80be8c8f000c00080cb0186033c5bd8afb1eba2d522fec003000217242e58b4f0be305bc011904a8a7b3d5c0b78b3501da0b1c845453981b603940c3449f877e11a4032839903671a7430340c1800600042e485cb16962f7403f80c082a3000c00085c90b962d3c0608be0823b000c00085c90b962d4c5f180c19f8205ba036c199033a2ce47ab8b5680c301ec1df86b2800f013c03d85fd21a1000e000800301820334067800700c2431c5fa807d1e9a0a642148f4a80c3001c00180cb093d001e00180cf019a032c0368151000e43f43fc8bf8800f000c0a8806d0366188c0678001000e0a2406680c3023a439c60d85250b92018443a41b38002000c06680c3019e01b408e80070512439c0a880c10b92172c16e89c50f1a43fc21381b31f76191a0d9c0010006033406180cf00da047406080070b9617243c690ff084e2cc46294007a0ba001c0a8c003019a05448638bd900fa41445da8003019a3e320a8c0030186033c03680cb0b92171c87c8ad90d4e05448428be90bb6018443b41518006030c88b80cb019e2b6403690f9000203042e485c702a206cc7bf805d1532176c3ff80bf050e085c5f541b38b9216142be85c7072613ec28887f31526176c54c41518006033406180cf00da04742e485850afa171c212851115e613ec54981510bb60f1462841518b9210f4514411d8b92172c5fa8c1d189e43ec16e8fbb138a31242928c3f085a2a3a036c11d0852156400180cd0002033c036800717dd047600180cf018603345fa8c1d21f6001e16e80030b92172c03088368007000c003811d02a207ec2f886850426402a0a8c539023b001c00185cf0b92171c2e58151023a431434281b30d7e0b744e289c90a7a314c75d834f170a2c2619889928d7f001c08e85c920663ba435f411d82a2001c206811d1732437c57f8c19082e306a57fc5c90b960b744d7411d800e103400085c90b8e04747c984af1841047657f811d1646054400180010b9e17242e385cb05ba2c2475d834f13260cc48814b09961243745914b09800e2c8c109900895ff04745918151000e10342e484171612001c20e841700060b7487b82250b9e17242e685cb18823f2c1358aff171309244714b238006001c0008b2317e230b420c8c1e969330e45c44b23800e000c20b841d17e643bc5fc4151800e000c0008151218a1a14568841f08363034581c5c918292b465f6808120a2084c5eb41b3800e06cc2e48c4f08361afc7748c3e8d0b3ef45fe4151800e000c00081510d0a404c20c8b4917d11a1620e90e321de2fa20a8c40d1e4101b65fa8bd905262b42003c00302a2001c34285f100d91a1629c8006825b020c87540078d0a06cc7a78077009e0544001812d210a14fc050861d0df2195c31e8baf16460a5c02d800300ee00042e485cb05ba1e340a98007045a09247f28429017e037410f8b028f17403c5eb412d825a1a160018fe6825b06cc7a78151000604b48658eb8825b06cc7a7812d0d0a0544001878b16e93d3e0ca818b221a2f4a096c12d0006432c0a88eb980ee013c050861d0df218f41098233177504b61c981511d7204b45ba4eb982a206cc1098bc882a3000c0a88eb91e9b17c47c68bb49d73054429cc001205105460018fe700062fbc0ca8151210a14e20a8c1b300062fd42148bef032a01dc000804f1e82028430e86f90c7a3c8484381508a7314e45ec4c3d85ba0b1c4974c2d8b923ed2036c21300d9307e7ee8bf88f170004790453980ee013c00190cb0142187437c863d044a00042e485cb210e1e2c0a980ed01e614e25bac21317652cbe5fc846916551fe65f78fbb17f914e60958b2a836710e408ecfe5000700042e485c70536000c02d9085051206cc206853916ea2cbc08e862308362a3c07480bf0ffe14f43fc411da18a000408e8c0d9fba1afa5bac539081a0a241c98417151e439c2ac8fd6951f3fcc61f4539881a104420a840f1e9a2e6486741b380060a2400081b30a7206548858f4922122f4a29cc003051200042e385cb065a14e40d980030512421402d829b000230345978a8f16ea307c6164a8f983a188c07490e7151e02fa60fc5c90b960b747dd878d183d30b62e485c717da2f745f285db01d21ffc05f4c0da2021a143ab878f181a3eec08e4c0d983a109460c478f8d0a313c2128c3c8eaf2f942128be08d0b10a42198c348a73000c14480010b8e172c19681b300060a2484280770002013c3ab86851dae028430e86f90d5a303429c8077009e000c842828903661d5c3428ed70142016c00085c90b8e172c3c782dd13921e342ed8c1f817e03a462746858536013c2e385530ab21a142788c1d221e313413e83c51fa52db621a842918911d5e0d980030512421403b8001009e1d5c76b80a10c3a1be43568b6d181b2f7460e862321ce189460d4b6d80ee013c050861d0df218f4119878f8c3a1be435681b300060a2484280770002) (ReplayFast.packedGroup 6 0x1c29f809305260c2c85d45f3800600042e485c7095e01b229fc001019603347df90c686170d7420b807b1e8217242e5807f000205bc07c80ed1eae013c050861d0c3e1be437385f30c66049c1858539964e2c3c8008b80861717242e5807f000205bc07c80ed009e072c005802d04262c4a093cb7517b1030600380032089024e1c985850afa171c0934061800e00042e485cb016202dc05e8433012605bc011806117e2084c1018bc280c3001c2e580bd01621724000809302de008c121815101f23d5c001843500da10a405b8061040a13c40604151a19614fc5ec40c18d66313410f8bf480c3001c21480c100c242ea060cbc904262fd2030c40d000e3d04001843500da10a432380608127000c21a806d0852191c219840d168e2d4c5aa8b4f04ee0182003c0030cf2000402785c90b9605440038b4b2076188c03f816f205a009407c8b170266024c03c827f0a4a306c774840b18321034211842d0c8e307461083bf03363d52049c00701820a1c5ee400782a200042e4830b000e421414486a71fe210da003c30b000600042e485cb000e024c0418ee908162d3c012816e8127001c0a88b93061600042e485c701261a9c25782870b963d5c00186790b8e01b40b5849f20262c0c5e38b350bb60b1c49c822b0546237224fc5c90b9601fc000816f01f203b47ab80030cf2013c03d841b0a4a2ecc5888b2902660b1c09086350db6188405080cb01862d9c7ae8ae482d7000c03685c90b9601fc000816f01f203b47ab804f17da314c3c58079218a18d436d8621093e0282049c00300022d3c21b805d1889001e18580010b92171c257857d02a216141c9851117260c2c0018001009e17242e3806d000e0fec041840b004a0d541b08f31169a2d6c5ab8fdf0772107c2ed839b10161a84373861f0142030c3238fcb15a9001e2be81510b0a0e4c2888b930616000c33c80010b8e3f5c00380931eae1a9c143816b00f214e42928fe318822cd42ed87f28a7317242e5807f000205bc0768f57000601b459e906917ae0b1c802849f8196030c29c40938afa16141c98511000600042e38b5516b62d0c5ab843701d2176c27d8081050e202405f400782a20e4c7eb800300da2e4c18586790002013c2e485cb019e001c03f8f5702de1a9c07680f9050e05ac24f80790142187c37386a10c66024c3c584691f4d001e06783931fae000c5ad8b4316a613ec00346a78b9e17242e586a6886f000c462430b800619e400085c9017a10dc18590850ffe1e3c3ab852510ea30c42128c3e8fff02f405b8151210a1ffc2e485cb016200040b78023040a16142be83930a0d1ffe001867900022d545ad90e718210c2e00184370ff201b405e80b102a219e400085c90b962e4c185878f0ffe3d5c0b7802301da03e412187570a4a20dc43acee921ce30d241bc11d0c8e109461847ff96aa10945a747f9817a02c40018679000217242e5842721e210b45aa8c3f02de1494011824317c90c2e2be81510b0a0e4c2888437017a000c00085c70616439c6278b551792312427d8f570bb62cdc3f9c469150d0c2e001806d02a22e4c05e80b10cf200042e485cb0fe63d5c0b7802301da03e4121811d0196030c0b585390a4a2de47ae8af682d715f42c283930a222fa4185816a8fe7000c33c8b5b168642fc608411d881a000c33c804f023a01e4050861f0dce18cc3c58525178e2cd429e8b1a8f17013c59e8b1f0a7a2f5a08ec40d017a02c4027805f023a2ecc594807b058e02847be90108d670efc067840d017a02c40278007023a2cd458d8079005a04cc7aa443782a22e72189c5cb017a02c42e4800102de008c12180f901da3d5c0018679086e10b4189866383322cf459a85fd8a4a2ca2189c315019e10340018679009e0c4c18580790142187c37386330f16013c27d8b3d163e14f6163900c86270e4c2be85850a22033c20680bd0162013c2e38007188e2f1c08e8b351636072c03c8312886f0e4c2e580b10b9200040b780250872102421b4539970a3d74583449f800601b41c9857d0b0a144418a804f0b8e314c5f48bcf16722c7403c84fb03960c4e16381330cc62622185cbed09f62eca0b5c5c717da2ecc59485db058e26220a8c0030002173c2e485cb051a156432381511696307403f8f8b02de005c07c8539000640ec5a585c90b9601fc000816f01f22c5c099902d009e103421784350866306c6108c1906ba127a0a8c15106260c2c29e80030002016c5cc90ff1e022d3c07282ab02d514f60a8800121e601747808b48861715641c990f31f8a0c2a189c5c90f850c2e001805b000243fc78080e5055605ac5ab830b167d05462ac8647000600042e485c70b9602c4206842f086a01b40a8853d16aa2db461f8f5702de01ec59b80ed08d22a144dd83130d650546001843500da10cc20680b701621564323828d0002013c2e485cb02a22d3c03c827d1eae05bc0508b3301da03e430f8b190dce04cc31981210bfa0b1c5e1453d800610d4036842f081a02c42ac8647051a00042e485c70b9614f408e8b53188201e413e8f5702de2cd40768469150a26ec359c311200914f629e9085000610d4036840d016e02c42ac8647051a000402785c90b961acc7ab816f004603b407c820509e2434400386a304fa1b6c5f48b29162218d435fc46917011ace29e90850006)))) (q (q (q (ReplayFast.packedGroup 6 0x4a62e785cd04d600042e48aad17b22ecc59482c7080e2352034c03b0aca01a4286412797b22ecc10a8bea81ab0c4c00080d5157a2f8c16e81270c362f8c5f985cf0b9217342e5826b17122bda093cbe305ba2fcc2e7834f16f20cc42e485cb1325035618980d50c6a191c32785f50c3617242e38ebb06263d040ca807700022aac0fd8ac700a6072c20c81270df21874050805905ba065403b812901da054c32086db0cb20a7c11645f585ba0c4c2e785c90b9a172c1358663171217d2331c0010b92172c5c48a9e8c9f0b7407385c90002173c2e685cb155e1e341d38267171e238c1258fa115cd191e0008aad01ce06fc7ec8ec28c6b173c189834f0a7a17ec205c5cf0306102c2e48bd916ce0cc4450453d800217242e58aad155e2a9c16e8b0881ab0c4c29e80d517660b7431a861b176a2ecc2e785cd0b9609ac570824911c118d606a8bb305ba0c4c5da85cf0b92172c1a78b0916c50356189853d0c420352319c40f1ffd18862f9861b80763b0a2fdc03b00ae3dda2f9caff0be517d62e785cd04d617242e58ae7080e238a2f9c5cf0b9a09ac2e48bd91206101e56e83a7807e3b0a06ac3131e8217242e38fe900a6065403b83a705ba101c06a8bf516f6312406890b081ab103c05080d501a62da229fc64f17d114f67a0819500ee00045558ac1155a2abc02980d5081e0b740e580a10c3a1be431e8657045a09141248a9f0a7a3d44550814d81e2053229ec5c90b8e3fa41ff43138626308c5dd8001156a08445ca8539807e3bb2101c0010b92171c5558aa3159a2b1c1638202893f17242e5849f05ba226224fcbed0bea2fa221bc0010b9e2b345638fbb155a425c860440b85ba172c44b43ff80022b1c56084bb154d0e9e5f28b6709762fa21aac0e9084a02fa193c0e9062b109c05f430b81c20c2a189c5c90b8e172c4d78a5d06222562185c0190467004c033408b9fb6022a001c001156a01742e4800307ca01ac7ec88c08407176c4bf41fb800217242e58aab154630f455a416b800217242e58ab5157a1a0c56641278c7a00041198ab4823b0b7459840c180022a9c0698ac080e30104038400780763dda001cc1d16de12ec6104001800e000c00085fa8007000c04180010b92172c060816f004a102c05e811c8007001c00085c70b9630940014093886a12ec5ab4003800619e40498007023a0a4414c830b03f6049c2929040823b172c0008f7b000d0306060809387fe001e00180010b92172c0038b4b00fe05bc01280930812306a049c003000e2d2c2e485cb00fe00040b78017004619e43108bbb210a2f742928e9f0c450186206841717323062003c007000600042e485c700c2024c02d908502a2437c08e85c91dd2020c00180010b9a172c0b58b4f02de009480d416b8b92020c00085cb040605ac592816e82d7000c000804f0b92171c5a38b211f4a2d6c066841f0142187c37386a102d6441c1aa8361169a0ee41cc8469095e2d5a101c00102d6441c012812a82d7173480c411d9f2201b2049c0070b92018477483fb012630b41098bc28127001c03080930b92020c00085c70b9603047ab816f004a102c1898423085a2cdc5e48c4f18920b1c2ed846912e9024e0018001085e441c0128f3121850186001867900c2024c84284371eae198c0308093210a10dc2e485cb00fe00040b780f9004a008c003853f1eae0c5408e804f0b8e05ac6188b3516362f8c016813300f2080c050840d218a12bc620420380b6013c30d86f70c0e080a0b5c0610126421421b85c90b9601fc000816f01f2009401180070a7e3d5c001867906160c5408e804f0b8e01ec0b580a1081a106420d8f5882d7000c33c90850be6016c027861b0dee181c0b5852517c22c440168133040701941d88203017a0e9a0b5c21f18ad024e08e8007000600042e485c701823d5c049819900da0c9c5994093800e047404990411859024e0308b93000e030403f8f570a7e17242e5800102de008c07680f9012605ac112849f0d0a106c568449fa062091403d85c90b9601fc000816f01f203b429f8f57009e028430d861f0dee1b9c3088633093e084c85a808715c20964811449f809e2cac589853d176905ae24f8fc502d504760308007000619e408e9085086e3d5c29f8663062a413c29c45fd866206e229cc4370b92172c03f800102de03e40768f5707263f5c0018679009e14e403d80a10c3e1b9c31985f30bfa14948348b81163d17f60278b110d7e2fa22f9c5fd167914e60278be3166a2c6c6208079026611a4888430b97e62f642928bfc823b018400380030182047403685f306261fe208ec00700c22e4c06085c90b9601fc000816f01f203b40118f570a7e171c04984af00c22e4c00380c100fe3d5c29f85c90b9600040b7802301da03e404983931fae013c18580a10c3e1b9c319853900c2001c5c980c11eae17242e5807f000205bc076853f07263f5c109811c861715f41c985850a2201ec6238b3518823f8c23487e6823b2fcc7ce8b2b165e01ec80240938b9602f4121811c80c3001c00180010b92172c03080930c6a016c7f2829717322d3c03f8f8b02de02fc07c830a8c6b001c5868621800e3ec2185c5cf0615030600190c28127018400380010b9e17242e580c100fe3e2c0b7801701f2024c7f28297017e0c2e07380dd030d024e03080c10be6) (ReplayFast.packedGroup 6 0x19e1fd806681830204060406d832a01b22fcc0010bf118862d58f0a8c3f0d9c768461d807e3af230dc0411d7d082e02d820a8c27000456645f580022b1a2f9c001158917c60008ac08b7b000455e453f80022aea29ec001157114160008aae893f0004556443780022aaa205c0011551101e0008aa687ff000455143af80022a7a198c00115490c4e0008ab4846700045654203853240920fdc0591ee5053603b814c83971b7c330416f85f6099a093c1a11799025603e80d90129028602e83ae812f069425640938d821a1a033c003215e000c2e385cb064a41c403380031f36025c08e40678126000c7a480668127000c7cd811d0126025e01d80030516171c2e5832d015a0c947a380968127173c0018f4903063e6c2e385cb064a17245ed82a9113208ac4424069893a243a033c5cf0b92060c46040078dee18ea001c00700062ffa003c003000e173c1a58b488007001c001807f000217242e58067033e05bc00b80111e662af455a807b033e3e2c0b88f5d1eae00042e485c7155e2a8c0638a9f154209dc0288199006201a404386130df2187431980a11582106475d8ac680d30004122824920622ab2033c5cf000e0d3c1674007800e016c001807f0b92172c033819f0be1019e003800300ce000455a809300b63baa033c003000e016c82580231e62052c33c80690026029c0334069800e42140018001157a2ab40348525159901a60008aa7031e01ec144908500b601fc2e485c70b96080c2ac806909e2154c10280bb004605ba060c5cb20d5001e2e485cb000601fc003819f02de004400b80e5000203040338ab4818317242e5807f033e05bc008801701ca0304033811d80022aca060c3491691001e00180070002030455a40078006001c060ceed012700f403f85cf0b92172c81e406183d63aaa019c05100a62c9a003c14b0cf23d5c03f800115562af45538aa300a60a0403d818f058e001c566841b0a4a2ab48189081212e09145548a9f018a00cc045400780f6014c00085cb051a156456080c1081e028430f86e70c9a001c10081c70396090c5564007851a00042e384f10aa610cc56584f71575000e001800700022a948108b4720a62d02003c00316a6001c84288c504062d3c1ae8417052e2d2c5a2827d00022a947d2855916aa2d641de809300c22cfa049c0550b8e063c06980a10c3e1b9c350839b09e2024c2a94003823a001c001812717de000455a80df210a2f7402d85cf0b9a0e9c0338b9504ce3f641238880824f00040308ab4823b000c003805b024e047406f80671fb2070208ec003024e037c003811d00b6173c1a5806f00ce004c0fd805b0aea16142be82d5040e16f41f3850683f7049c003805b0006037c03380131d3d049e11982dd023a000c003908503f6049a185c1d1053d07ee0fd8006824f00042e485c70b9a2b347d5812683f742140008aaf0b9e17242e685cb053e0744554826703f50a7e14b8f848467000c0039085023a016c0008aad01be2f642e785cd074e019c133803b1fb22b74440411d95fe0472030c05b00c2004c825422d834202fa0a8c027071d04760038003210a0004556811d007e3f6479e8041171a2f7c5f584db115d04760009085155a01860728fac8007001c8428fa50006047460d8fe717de2dbc068818b00022ad484281510b8e0a5c1018061183201541ae80a10c3e1b9c3508fe50852154c2788c2307360edc75b8c16823b001c00185cf069e08b411980e30b9e0d3c842811d081508ce0018fe4845b421429e40038b8e2a2c001406980022ab40608ac115762b2c13e840f00aa0d741de8fd28007001c8428fa500b600042e48bd300d22ad460d8bdd16de30840708419045a188c76b85250fee000c60c86250d5a1be430e80a1018a3d9c576422d984243245b74069800e016c0008069157a0c2c8254069800e01a421b90850b9e08b40c1849e845b038408ec05b1ecd01a6003855907fe42142ac829f0466080c116811d00d10a7e13e853f0fe908ce144840d082e42ca08ed0850466312408e8be4846742140698b67023a2dfa116c0552099080e2198b9880d314e42ac8bd3210a3e942ba85c90b0a17342e580a10c3a1be432b84e900d22f941018ba280d316142ba85cd09d2028430f86e70d42187437c86570c7a4214034822d0512421402d8be918a2429410484f10a0a30dc1de839a845b17242e58be704070b740e4822d03d22702034cba709762d7a003c00706262d1c0348b4282d702047574069842a2d62003c007062601a45dd412980ae00fc035406997de0854611400780d20c4c2e685c90b8e04a47d58006825f03640e1412780022ab47dd8ac6800f0c4c0948069000205ac0978aab00ae001c093412f853e049c30d9091200d049e04085cf0b9a172c09380b5015202e409783a704de08cc120412f825e080a14fc0810002172c55780df074e0a7c009803b20da090214fc0011d822aba0b5c12900d20c4c14f862102d50a7e0008621155907ee12388e282530c4c2e7834f1691049e04085cf0b9a172c7ca823e80d317342e7831300d2020414985cb047e090c0e9826f0032004c0938f770b960a4c040824303a60352093c0011eee2aba06ac001200e2aaa034c5c701aa02ec05c8553014e02cc18985850afa173431a81a10252049c03481fa82530c4c09485f303f5)) (q (ReplayFast.packedGroup 6 0x306e06b806a983310bc1b784048cc7198c3324c178b523c2a60ac5cb05ea175a608c545181b16b42f44bfd807a3cfa26ec4c909b92fee0d18b4c97f317540c189c5938a06021c1c4cd09cd0dee1bd838300512fd618683348137011c04d4bf3995a382c1dc8e0c97e337fc70785251c312fbe78182be88d71aec2354bed860618f62d6863c97d7020c03f849497cf16a42df4be580fa0074007807f175e2f0a5f0c5ab0b7d2f7e08f8d8c97bb129c2f74bdb8cce40e25ecc2c117af19bc37a85b697a7137c5e7c6770cd52e9e17d807d01020aa45d34bc985660b025e3c4c909bd1d0e3a182fd178e2ebc3e14bc780fa0074007807f1787045c0c247438e7a1d0c5d7c08300fe2eba5ddc0a3015a06fa5dac5a71e212ece03e807f03052ebe2228496803f003c00f81f297572af41364ba78a6209aa5d1c26d173b003c00f81f68c07167c3014b999e121c0a301c2cb0b6e180c37a4b958056019483c8648972741247b68120971b0a245c641df83be07842c74b8f8b1e07847724b8d83a208125c4c07b08321a4a5c2c21f1c2d010e0218b8181b609547f54b7f81ca2dee0d180be96f303945bac1a5017d2dbe21983ac96db0a1c11e4b699a3a00c46a546fd8dfa1ba25b3c4c909c12d8e015808896bf012408b4b59832603cc0a94b5785160c8a35bc6b708752d5601c810c969b020414880be8c530f3c032862902192d2e2988fea845f09cc0e48247045d2d2620f84f307352d1e0d380ff02552d060d482e905220c8a59fc2e904752cf61318b3b81b63faa59ccf030d1d2cde1888e9d1d4e178259ac4c709bd046e07c8166822b046c00881149667111422b4b318a5e1592597c52f0bad0e462c882ff0a62175a1c3c387002a0e42595c5850bad2ca633782be964f111422c4b25888a1172591c30905c52c86159830d05952c7e2c484e909ce01341b183888cb7198c32d4b1d8cfa3c0c81c4b1b80ee01e45704b1986e2115a58bc15f09252c4e1bf8ef4962316642db4b0f89a2133c0144b0d888a1242584c2a317f52c1e17b85d69607101424a4aff8a9a02fa57dd05506692bce181833495db079c1284ae785521582570c2b505c92b7603d807915a92b6637685b695ab13242964ad185220ba480f4acd80f6106c3494acb802207ca563c35f07be3b6a562c0471f052b067f0869e862b06940738314957b164c0fb41b3805e0ee41cd81b300c9188e24586229577059c7c4810709212ae60238fea956b0fbc0374ab38aae175a557c42709592ab626b858e95570d14554c0e503852a9e05c81c2954b17542ae436b86d60da42c74aa380f22eaa550c42507512a7e1318fea9533152c2f44a9387ce01aa547c059035a02fa545c3470bad2a1e01583cb150b01944e4d079011127160218fea93770044760497f851a0aba116c059045924e607283450346070a470c55b0bad237613f8fd4918b0abc460c0bd088122860d883229133036c0228898864f0a2c0d883269133097c7f548978362202a442c3570731080e0d68059040521d609580251db520de21880a090170a6476547ff88620eb23fcc62b0c291fde1af87f588623b6a3f9c62b02191f9e15a82de8f1f40d478982de8f17009c0fb4757884a3b6a37fc2bf0cce1a3419942019ede080237dc42508811be61af83888def009c1c546ef8b22175a373c5d50ac91b961af80a08dc301147c146df8bee1992134c03b1f05099613485d504c91b762f384ac8db7179c14c832a8db303647f546d381ba3faa368c17d0bad0d961b283630b1d1b360cb86928d97105421d46c58ce21992361c03d1d811b0607384408d7f3c0c81a46b98762121a04ac04302f20252359c1971f01022e03a808a8d5b01d483d435580ba0d52324c0750c911aae02481f28d530f5476e46a78b963bba032c04f00c908be03c822e829f01dc0a7415380ee054a1cdc0550735021e03a8086873301541cc439d80aa0e72100c0530401048e02881228243014409043fd80f60ff2044c0750111023603a808c880301ec200423180f208c2350c0591f711a6e37786d08ceb1bbc33a46978dde1b2a32ec6fb0cb9002e373800a8c571b9c31546938dee3f1a348c6f70d551a2634986908d031a4c340466f8d2619ba343c6c50d851a1636286a88d071b7c36c46778dbe1b322fbc6ff0bed198e37f86d28cc31a2435c46598d121a6a32bc6c10db9192e36d864a8c9f1be434b45718dca15c22fbc6e10ae1002e2fb800a8c9b0a4418e8242829b062c0a6464780b6412a320c5ab1e5518f62e386768c77020477e463581023bda11dc0810475170e2c885c28c67017475a409b80fa026a274c59309d1101604184048813020c204420780b6081a102c05b0409082602d820884870204121423d810208f211fc081047d18960408eac8483020412045ef8b8e17ba2f5c5c70bd50bb62e582ec8bd3171c2f445ed8b8e17b222cc59508b1124e2e48492892b172424a44978b92125a248c5c909210ea602e83a880df015c037409980fa0262095c0590255139e2c984e689df164c27744eb8b2613aa276c59309d9117e2ca845e88b7165422d44578b2a115a22ec59508b901ae02b806a8b7f16442df42f38b960bca177c5cb05dd0bae2e582ea8c4701fc751416980fe05a20b3c07f02cd05b603f816c8933172424c43ab80ba0eaa1d6c05d0759) (ReplayFast.packedGroup 6 0x4c439c8c8705fa0d242eb8cab0436325c27281f68f93130c1c6847f0ece16ec2c887c9169608541088017001a045c02e8057003232bc6608c6518d631841a084f703ee31a462982c70ee1330665780b70166015c0068019026233046988c9b095a07cc0fb85331dc1330605b80b300ae003400c8349192632142568e9f03e532be00b800d022e016402b801918f231d439c8347069240fa5a5c05900ae1dac64147c9802e003408b8059042e084c3b58d851a660d2409e8d648ed7005c00681170ed6016c02b8d47026632d23b5c017001a045c02b80190ed6314c0fb87c918e2329c098820d192a0d2466047c98266083c69e476b9b3a047c3b547678b7e16ac6708d351a8a1f7427b8e68871b130c19b87671696016464f83bf00ae0ef464183b319b6016c65a85bb0036003400c87c918a607dc1c68ca708aa08346388cc102620d2464a47c980ae327c1de805b077e32d43e481ff072a1db264fc05d00b6015c0318caf19c6084410a8c9f1bae32ea5a5c33700ae16fc6708d35077e0ef467747678ece016402b8b4b00b635cc6bb8d8118ee087c10e8d751bae359a6bdc5330bad35ce02c8057001a00640ff87b70b56314c3da81f703d635cc10b8c7489870cdc21c805d00b2015c6bd84c307ee3c2c38a876719c21ebc08f8d9a898735ec19b84c300ba015c67583bf1d111bfe15986fe83670d5c0d94d7b866e10e402e805707ee35ea36fc6df057d35fe5e782be8db71b6c28744c399c23c2a19bc4c319c20cdc7854d7b9af611cc23c87ae9af71c54237871a99c302dc0598d7a89870cdc02d8db11902130c71482171d29193e32783728987016c02c8ce11afe0cdc6d8862108e6130c3864ce19b62119419b8c8100b6017471182171d19320602e805900ae33ac640846519c136d605980a500ae06dc0e18c929b630cdc6d8805900b6015c7148cb31afe04ec38d4db19e1616ac6cec7e503fe1db26bdc5a909590d46666813918f50cde05b80b3066e12b41a84ce797be339c633805900ae34de0988c7a99cf01645ef805719152f7e5ef8137027a34b25efcd37026635723d0cc7f026231b23aac017001a045a1a8c3510e2e02cc0528d7b0b761d540e18c4d0f411d5638b835100ae1d546268ce68eab016c02c875517be35fa6bdc351016e02942208e609ac704dc6e24d5781660294637c1c305fa06fa3aac1370ea92f7e02c8d6286a31c5c19b80b70166029423f84ad1a8a0d446378bdf03860d246bd8d3180ae33bc10a8cbe98df02cc05b84ad002e003408b805900ae34c4640813118dd34c602c8d57027a34c26bdcd4500b2355c6b1c2171b392f7e02c80571926355c6b143518e2e11fc0598337016e12b46a2859100ba2f845ef8d7b1b6215642aa8db506a207fc644875486a302d4059835106a60bd41964db580ae17d405980a503863be40df4bdf816602dc25680590ee22f7c3f24d579a8a04cc00b800d022e085c6ab4d4580b6016402b8017001a32cc6bf8133022e35126d8cdb11d1a13d47474db189ee13ec74b4d7b80ba016c7498e8509ee389269ac05d1cb134be1868f1b066632f63448704996308346604ca182be0602644c1b70ec5313e33382c098931c540db87968f3f04dc09e8d2e8d0f06dc3cd433797ce11b434383370b5202dc052879f08821e825a5c11f0f5d1e8602d8057001a006465081f703e6314c3d08ce9196208541548cbc8f43016c02c80630ece1edc0ff8e271af6087c09b8e03069236d23cfc5a900b6003400c87150e1a3134650879f03ee1e846298e27098707fc39043378b52171c2c880b7014a0cdc26181b708821c5405a80a500b632843cf87a11c4e084c71f82af04ba09842eb47a180ba016c1e282171c3d1e7e02e805b00ae33746748cb109ee14843908c530e3d130e05b80a50f2e1c4c031844100ba016c02b8cdd19d2130c65846c7842a326a19bc0b3014a070c2d4805d00b6015c19b87970e26018c6478c87192a130e27b85210f42314c3cf43379b6a130c363868900b6015c5a58c951b72312410983369697016c02b8b4b190e085419b8c889697087c5a58337866e15641818f0e8d0f2f9c236847f189e0fa43434c4980b6015c6128c949697085c10f8db08eab016c02b8db71926085c6e84687989e16a42c880b70166029400b800d022e0b3c62487550d0e0c7417a85ed069e129c0df82f5014a00340af8c15169606123aac1b50eaa0c743ecc2f5069d1d563aa81b50e321f543b587850b4e047c15b90350e72199417e867105960c0c624834e8d0f1e143aa90350cda1a1c261475583ca079c0f587551a961f6262fc05b00ae34ec69a821718bd36d602d8057192236d410b8dcc989f3284627852f0aca375e006801920c20b3a650c05b00ae3a8c7568dd7042e3282756c05b00ae084410e8cb09d47016c02b8ce91c4e083c6fc4e9f84c23b826dfc213041e377a6a5c53309dd315e02e805b0a8a143a629c05d00b63146266850c989f003400c81f6989b02dc052844098931564623cf0f0b520d042df4bab8ba62eaa622cec100263e12620cf17066930fe2c4858d03c530f60d3812a98730d5c1da8398983700ec60d4c3780823d7a61ac40f18630ff41b986990d5d30b621983a8984b36fc1098db898470d848824c2189163cba60fcf2d1f091ac620085410cae1ac260ec36f0b1d))) (q (q (ReplayFast.packedGroup 6 0x36de11e80bd080936d62f485ef0b020ba42494db18baa36760af84930b1a3b926ccc0a9015608f46cbc0270809361621a8293017d360627d85110f95355e2188ac68f9f160c175425183da09423e2c15f18c91d4e0e88f848cb714bc3e2853100ea01e43a981ed0f9e094432d8adc9a9b16047854d4b8a2e07a459a4d478512082269ac023002207da698c1d1040d328606e80988233012408c4c7f877e31b2610cc211dcd1aa66108ce90d5233b2610cd311941041e0838c209017015c06b880a98d30fbc60d426981ae09a2632c4450925313626a8028910f166479d85dc87fb0d641fe463583b218d23dbc107091e3cba35cc42d091a12aa261c0ff203912260f381eb110d09ee0378f3f0156005476d41cf80b2015c0e7827b076202dc05284890986110463f44c3839e31a2244c059077e0f146a38d98839f073c26181330911130e261827b0762015c6268d4c89871edc1d884c3039e02dc05280571aae122409986b918ca11046484c658762319235cc0571a96101a244c27b09121ae469a4d579a6a0ec424381cf026209ec244c489066d318e2ee8ea70b6d1ede3db827b09860ec46318d4b18cb355c6324c63877e318a6bac1f309d935ce19b87269a6b09ec1d88c4d1a69359e08e85d68987359c02b8d470986332a6b3c27b078a0efc1d880b7014a110473143db833611a4091427b87b6017413d83b1016e029472d83d708823952201c717080531b663683cb07a23a1a3dbc4bb0f6d327e06280888e2f2c9c1c446db8c5618fa342c031018a1b6a1edc05700ba09ec664438d8b661a141ed427b993e1c5a0e7c3b1016e029422081cf071a017402b8d4d04f633526a6ccaf19b60ecc674427b99ba0f24671427584ea09ea657c3bd195d32d602c80570b920ffc23487e284f709ec65b438d996a0f441e5838d076201746268e86996b0e340e7805d1a8e31b673b83d71cf531ae29783828a1f1bc42dc448988d21c6a1c6c3c5077e0ee40e783b1016e02942208e7e839f12241d880b7014a006c006850f071211540e780570762006c006838908aa02dc052838d18d90a0e141808a8a1f017402b8d47196a35342878c6a996b32d42444d5b84563a6a6a9c59d0b6d12262448d471aa634d402e805719ba12dc66f4d539a6201746504d5187820f3466a4d4b816e02d400d91071ef2000a6a3c3b1189935161df8e5e9a870f5472a4d3580ba015c6988ee71a6a0eec6744d3f9a7e39e41ec8e7a9a7f0f3c1e88e8a9a7b0ee41e283c31d0134d602e80571dce33b2698c3c3078a0efc7484d2b8dfa3ff2677cce3076a336a5d0cba1093d339e03385bc99831c3c5ebcbd7207132d622a87549963199c5e44ca199420f541eb8e8a99433a0c1ec8e868a1f0f5c6a841cf877e32820e6c1cf039a17da244c3b1016e029402b87b70a1e1224636c44118d9122628787b70762017402b8489189a3372657c3b719ad322626684e898e732c465a4489876202dc052850f08821222342c6850de512263db833700ae12246398ce48913015c3db83b1066e122466b83b719d12b3656686068a1f143c3db83b1016e029402e8caf19120f641e88cc1066e01742448c4d1ced33062208e8299130ec419b8c73191132be1d8833707720f141e18caf090e3a02657c3c3078a143c3db83b1066e02dc052848908823a42287c7b7076202dc052850f19430f142208d529927199c162450f80ba016c6a182171aa1142e287857f0a1532361dc8e5098cb006c0068c8707151ede3db83d707aa31941d88c89866e01742438e8a990f164c5974c778b3217723dbc3370f6e31ce23b846f0fd51ede02e8c6500ae1edc66f4c65866e015c1de83bf07761ae46764c578b5a315a62fc0b700361012624c35d07f9309637587f98cce0afa3eec1eb20691ede1d88337090d1ed605980a503861daa36dc0890ff20432343c7671991130e02e805719920ef4668438d80ba015c63883bd18d50cde059838d014a1c5c0e184c300b60cdc34386db026e04cc3db847f0f2e317c22a87b5058a199c34683390536087c61247b78db61c5c3438133026e02cc1c680a50386005c006811718bd1b6e343833701660e3405287170386130c02d80590db6359410b8d5a8db7016c02c8017001a312409e847f022e34cc10b8d2a8d0f0cdc059838d014a070c26180b500b6016402b8017001a1a1c6418c7718e6312423f8117042a084439c8c7918ea0abc12e9059030d1a1e19b80b3071a029438b81c30986017402d80570f6e047c3d7879b0d0e11fc6da8c95190e323c67084f7058e1f7436d8c8c8f6f0cdc059838d014a070c26180b700ae31946498ce1095a015c64a805d191e016c64384f718ae1edc23f87dc98cb0e346448716866f02cc1c680a50e2e070c19b8c6518c61a1c634811f191131a602e805900ae320c1de8c7c98cb017402c83d7077e365c09b8dca98c7017402b8c95077a323a3dac1e503d6079c3da8d4b0e9d314e17c8ca08e2b1c5423f8718871b0e3438b4b4b8a5e139a3e4c2fb05520d4a3b5c05900ae339a3b3c3bf0796393a1c6c4c3066e10e42c8805d00b6016402b8017001a0e3423f83f30ece16ec08b87c91696314c10f876b1b01314e02d805918a634ac6ba813d0692356a629c05b026e04cc62f83491a7d2d2e02d8057086e005c006811700b2006465a8c6318ee) (ReplayFast.packedGroup 6 0x3b5c2ee8a8885cf292c50384fd14ad058e0308bc30b2a0b9c5e187c500c211142498ecb1e22101405e842f02c63a2c28584d51f09058e5e184450926018478887c51d961014211842f1f26058c1fd87c5115e1f1445b88a5115613f4458416388fe2c9c1fb90630ac501860b18bc300c210241b080271d2e00547758ff1084602ac7748e79090d01860b180611185144634b85830a223e2c31a829505dd1a5e77282ed052208f2030c163178601847f88423085e3d943528409004e3fc4211842f06c20db400a8ae71d2e1a5c775845d08da042c7b28e4f14c616644bb88d585662f6234bcae71fe2108c2178f650812009c05e823d06de009405d82f51dd20fec0b48ee50b063e2c4578db1116d01860b18e9717863fc42048027002a0db41b08061153210bc2f783030b2e172c1fd869705f23bac742846d0a62277c22e810b0b6e3bd46ce86eb0dea199c34482c106660acc12388d48d2f3d042978fa480c3058c204836106da00540138e9717860fec34b80611dd611b422e810b1c9e14c462785990b3e258a727ca5d120616640f68ef48d2f058c5e186970812009c74b80151dd611b47f8842f08463ba41b0836d07f6393c2988c4f0b32166c2cf8a631eba2622627c45d02160be46ce8ef5044a0794627826c9c9f35d452a46979fe210bc21187cf0d2d367622b845d08da042c2db8eef0dd5313e17c845708ba11b408581750b6e3b9437582b1189d1a5e20480271fe202f411e8025017602ac6ce85d51e99058e0b18bc30f8a22d225ecf030d2e0b0c25e84e089fb168c26485371c9e0e5428a86d70d3613f20b1c1631dcd3066025838a82c72f0c222849302c6165460a8c190a5e1f1445788b71e2716647d04db1916222040f68db098330c7460c4db18a2636c47274ee797863e9c2978f130a5e3b9a7d3cbc30f8a22d45e187c51f4b22bc030c4c9115616740304f7f817a3dfa25ec37102161172258c30d1d7a12f42588335197a3c6a75ec30d1d3a3af437484b51d4a3c6a7d0c4c900c13e762228f95809a012422e4d758a5e35d25e1cbc3147d3e4e297855c95cf14bc7f88409084610bc5738d749f233c0c7c6c1e7057d3d962988ae69b6b17fc2da46ff861a1bfa2eece4f1eca17723e7c5310ab91a9617a831d0bde1f3c217854d1b6a441232bc6570d493e2e7c285109f031a5c3474f23899207ac26f45dd8a6e16842ee46e385661b8c7914dcb9cc23fc26dac027047936760b4832b05dd2f0e6ce8531178622a26d8c6d70d2e2cd2144c0e1051136666d88dcb085e36d260ccc5f0a62175404185ef0f9e10bc2a68d99017d0b9e2e585a91c0630842f4840518320db424982e70b1d2f0e5e18db09eff02ac21182af0ac53bbe33386d51dde0b027bed0ad0ac93dee0f284e89ef3120c7854f7783da3bde77b8e9c984b07b41598c250b6d3d462e58f509ee7164460a4f6f8b5217a2789cd751eb136de2cd8f129b3b36dc6ce88a89edb0a6c2b14f6783da3d7e15982be9b3b0be46ce4c1d86da30727aecc890a1641dc2b14f599eaa10126bac027002a35d27aac0bd01563d32727c4cb0a6e149a6dcc0e9055d36de72788a9178736dc6dc8dd117853d4617c815f092615e42eb4bc385f2057c5e14f4f8b02124a712c23d050e38927a6c2af1cc136de01180251b6d35d61b783611ae9393e72788a89e9708341994f41884610bc2ae4f3d9cc2101279dc3611da61012730c4231cc13cce2c186a69e43108c2024f138a2616d2788c36708561012784c3f100820fda727c15f1c9d1f3e3e785ec9dfb164c5834ef785663092541c47115053bd664985b69ddf15b42964eeb8106111c22b845906c2043c0144ee78b2a2c1e2e58b069dbb02ec1954ed7893a29fa765c01506c23b2a56cc59915b13b4617d86ee963311b458c4ecb88ba3b0e07c811295f70c1457d47b9839e1ee275fc1cf0f2d3af61868afa9d77008c0128243017a4412747c0b901763a3a75cc29103520ca275ac015022d3abe08582c09d5b0acc1614e9780363a5a536c47114d93a8e16c8b909d3f169418685de9d2f02dc8824e959e261f9a749c36f06c2139a747c243004e4412376c6ed0e053a362668e8b8b56141a649cc930dd530862d48a988d5330843544e859cd22a62741c04d03ed39e676083f280c3147c0304e77802a07da734c5730bad39862178560854f0a9c1374e5f95c23c4c81a46fd8dfa16da727c4930af217245834afb95f63a72376c6ed1ff938fe0cf80be9c4f13dc4434e258526157a711c1d9051e090a70fc3e30a15380e2d485ec90c311c44304d3f9f5e177a63fc2d118151ac620d86b0966f169459b4aa3832a2a8a5d5c5d11755311606f806e986b0d6461a4439887231fa405c07d10150a261448c44995f0f146574d3d9a7a34fa6c0c0c901112dfe1458b7e993f00c40434a8781922a1a356c02b0d592d6e0ed820687fb103c1fe46b983561ae25a9c031193d2d3e1868f1a953f037454f4b4581861922353c2f50d4d2d0e03b85c900f62d4c7748b4f00f22d148428b430c2e2d6c2c2857d1b0132d62e485cb02da00947c480bb220a06a400144af8166015c02e853f0b9202dc2e38cb5095e17d2083c1ab020d188e0d586228c4b0a3c3124dd784b637466cc8db91fd537367f88405088a0d8422e4dcb9fe21014013836d162e09026dcc013002a)) (q (ReplayFast.packedGroup 6 0x12846e6810b058219bc37a88591d66256a0a4cb2f01ea052453040f592060aec15c858d029203d451e835b08da116422b8111097a058c23d83790e461c9475744bd9022203443d802908f20de451d435b947a03d4481835b097a25ec7bb891a897b0ac42c6815f162e125c2168dcd02162f642ce859f12e50d6e07a814914cd0b6e780835281eb28f416d856f01e90b6e07a84c912060ae42c582b10b1a0be40af8a3d10462c5c24b84a107f637340858111058219ac33786830dea149c6db8535080a3c4400d85111dd625742368e9c81eb052448180f50b1a296c114c2f902be278207ac0f50292242207ac14914b6240c2c68a7902920ac426481ed097a1b5c15d82b9165e0be416d87c502be125c4b183fb02562b54293822901ea294c2d3896081eb132425e86d715ba0afc33586650cee17dc5e38b6706b60dc422e84570222121c16981f90762367c6b680f500a22d6431f8fd100162d240178de907ce327227ec4fd09bd2b662698c4c8dfb166437e450f8a1e137a541d03715b21c0a485c471121511ae23586e88dbf11c475e44e183da1b7c22181ed0b3e0acc15f866b0cde19dc37a84e1163216da481ca3d179e20f42b7c903166a07b45948a8309923014221856f08ba0dc46bf8b6695072cd44bd8a831849301636f895896532cd40858b291de92f3e53c8149107a296a5c7c1b7023e357241ec15f05f20bb42ca84450f8a208c2f2883c966b16742cf896e965311c423d886895e716344114a3d947a2cbc5204a79947a05245978a7894a31514608855f064e1572287c6770a1d1b8e2cf86e2947b05245238957147a0acc2cf84710b6e1bd448081ed165129362a68f01184202fa4f0ce7910451b7e15986de93bb380c35d84a692bf120c60b46d98106301231ac2cf17cd052617c8b2f0c6a1b640a48a8d1dae12944af897714fe245c439811f03ea079c6b84635965e277436c8149094a292c17c895f093a256442b8903023e07b431a49dd8292297436cc14905f2057c411858d088a1b6434b495f968e42ac011893d85761a5a483c37109c123c65a78f151ebd217624e886890b714dc478479985661e623e3c1eb0f8d20f62e58b8f0d2d208e0af82f9162e125c4b18f328f8f3d7c5e78bc68f57037c0c347999e322ce416046bb9e1e10d4701436f885a129a0a4c2f91d0a05245978a551482256c3e3815f088a1f141598a4d092e128425185a71b9a042c42c8dd112be0b020a4cfab0b220be42e585d706de29645228a0d120e27840af8d99088a1aec0f68f6714a2128424b856b0cd619b42378dcd0cee180442e810b09c2137c0db83d102910dbe2e5859105f2175c3d58799107a057c6cc84a109463ad45d78445092e3c446e684050216009c1b78dd10d2e0c0c2f382b10a220b0433586670cee1a3478c882310b607b428ac515166920f6264895912060acc0f682bf0cd619b433b860116ce137c1e683d110ae06dc525811f028d1e662e5859105f2175c4ef89db0f3224f40af8d99088a0acc4ee84a3092e169c7f98dd1107a257e3328303023e19c416547ab9f56280c4e98a070f563fa422287c502be199c24b84a30d1a211c6e881b715e51aee5228a5912be3d9c3e2866514a2126c35d8efb10b93d9e4838f6712bd3fce4758f6712793fa647b8f6712993c1e0af8f069f570be474285a91e1611fc51f8eb585f2057c7d586d9162e125c34b84a109460aec2028eb5025d3f962b2853907e53f8e1b580a08db3004c01186d89fbf0a5c60f4fdd89ce01340f9463b8b9618ea6ccc15f1b321252754cea90b6d20960db88248207040c8554fd7885a3fc27e9cf530d3d3f3624185c48db3045c36c4fab82be0be47d54fcb8db2011c0c24f35809a3cd41c44fc99e66125a227c023004e113a742ce7902be3a127d5c58d089a1a5c0098faa9a5f0a746974fc7815612b273cc31d1cf13f1621684049f83152c21e855c9f7f14bc6444fbd836e0ce27ddc52f09dd1b660c086d903093ee62a584a6942b146c2918a1492d3167c2cd89689f6b13440f94fb188ee286a7d6c2b30b3e0b227d5c1171e0d3e9e14e833292c702b44b14fa59d5e0baa7d0c84910ce29be2398a6e9f173b6c2854f659c2633341098e389ebb16642cf859b13113a162d4831d1c9e3c3c21a84a7015a3a127a6c42d085e3dba7a0c48708ad3cce21684ac9e0f0be409782ed03460602781cfeb030d3bbe17682ef01023aba773c07f01020bba765c4351d8d212623d847108ee21225d9c0a3015a070c5d94eaf85720aec0144eab80fe01f40c24dd185f23c1c17780a91ba2070c0c14e7985de0bb404085831cf13a5e7998e4e825f060409781849d0b06ac4b14e79863a3c1c17782930bd518ee175863b0b1d393e18e85ec9b630d842024d9d8b322f62649c5930b960ae4268858e989f11c423b8a24965f0be42c985cb165d30860de834e9163110c2b788b0978714bc3774b078b0211447854ae78a1a1424544c4331db5258e05c81b11e0d22de0858bd891633abc22e47f983ae07ca352c1e71ebd18d60fa8d708bbb3aac375856d0ff113f62b48d7e86db324c2dc406180c20db452c44d58a622c1a1b6cbc300c21f1445942e7979e2cd20b1c47108ee2882030c163178601847f8840906da0d8422b847f084610bc7c9836f1dd23a2c61083fb09aa0b9c52e44d5951a) (ReplayFast.packedGroup 6 0xb9427f8c4f14d113fe172846d0d3613fc5998fa089ff1a6c2e480f5018e0b94236852f0b26198c3dc89e309fe291c5d7844506fa0e1449f84d1136e0c2455284e90ad21a2c0eb8b0d1d4a165c24d85e08d37296c331c84905c914a65ef8c8b1a6e319a28cc22b165e198c29442e58a320b94297869b14ba111422e84e709de04447da469b8a32031c1728a5d088a15a4381451985ca031c297851918d632240f285690d3623a62228703961a125c0d589e7055e12b234dc0f50d3624744f1469b81ea2c442efc6eb0cce149e81a89ae8a3303d417280c70a32149c27f89e314b6111422e810b136e2a945ed868c8a4f146407a82e5018e14bc4e38b110dd6199c29389df0e062f3c27781e52069149e34d88ec8a3303d417280c70a3213fc4f18a5b088a26dc1848aa50d1a1a2c33d8ea50ad22c3424b849b0296149a2b4cdb1085e3dfa293c2e10ad2178228cc2e5070a0df407a80c70a5e2c4437486f51d4a1a2429385df11d22ebc2228b0d092e126c0ae894b1e4e00a4268898f16221bac33380f511d6266428c8f7b206923a658886f50d121bac33d866701ea277c34d8703179e0c241999035048e1f9a381c9af061226ca34dc8e30612246c4f445df818e14bc7aa8db089ff23f447488f51246249418485a1099614dc2ef87010e061c14333869b0d1240d47a584fe85cb0b945234aa586123e9a406c97b0ac5149e75f81cf101a149a50ac1b105d90b9665f82e50d5714bc35549e593ca38ac68b824b1bc127964f28247049a34424f2ccff0492376a4d9c5b90dea1a247d3485b86120b82358c50500062c642054613807e3cfa25ec35d0a4a13ec35842e5818e0abc309829b12e614bc25e8cbf19be0ebc1728b1f154a216c0da8a4921062c4242dc0f50306061c07c810b1e5e124424d89b310b6148c50d485b90b6079c1b649b3942a26ca172c0c7197e0abc66f80f50a5e279458f8a3f0922125c24d814b142a0b926b6c5d720ea060a69fc4ad0929337e6ba8404855f02f41574cbf8a5e31ac79a8c88918b010479f46ab9476185e4bd855e8c2702e47c344bd81d223121d7c97b12fd0e7e29784e8855f02ac15740c785fa0cbc4b9852f0b2630542eb85c9073e09141548b2b1f2e09ac0f881ef0006421412186171d763cfc1fd8ee91d1e39847e782710c263cbc28283130bf212ac20f8b43018e01b4150439f8b2614bc17e85d70b921aac0de81bb00de0ebc25e8505073e000c7308d7522090e7e7b4839f0492127a25ec5c90a5e0a947a48003097a43a42ae4cb3806a3602355c59305fa175c2c28c15196613b417e8183030e2a5435541d58b1607547ee4561815202f42b04cbb83523cba565c023159532e602684e6996712bc0c1818700fe2a5407c90150096000c1b0802898c737ac10e8ccc974303bc0914b2b855209ba590c29104852c667b18ba0952b009c01185c91e5e3dd405d89ffa20e000a4e3c4451e81247648e89c70e9e2a52293c5271f4e3afa48dc91b0a6e24624b9c973163214bc631804503e61344273499b8532154a172c85b05ca26644ff822b133526664a58999165514664cb8519131905560aa8181034204224e8c5a51641262e4e88305131531e6184833498ef0edc66f4c6396323eea612c44d02ba3094626cfc5092d30962488493080a0574769481182b2124a334c3090cd11d3e115874e8dbf204436f4c05861224a25e7c5230a36269a5b3c5250d612cee0f38e5e90b3216464e8dbf1ba92cd623b899e965f079c81a43298152029c1944b2b9ffa1bac3338f8c9633011c4b98b3b16312ca61de83d719912c664b9888716612bce0348b3691fb23f428e8922910f011c369485b9492221c42d89b3124a14dc491485b90b623ca443c887121125ee05480ab0aa521664bd885893cf129422289e695ab109c220497392e6097c048852f14752a362a98562947728ec2b24a7d997611a463c4a7994f2381410f8cb294f3085410b8cbe947b0a5c1024a3b888210a42af49e98b323aa24f3c4a5092e05642568435084e158a4a5c59918c51b7e4cd831112950b9617289990dbe0ad44cd4999856a26624f0c3090bc23ebc17149b3910e34ac4c7c309131d1586220856085cb278c7fe88870dd619ec1728999933214dc4cb498f936626d24bdc219041a32b24b9c2ff0a5e164c59584e892cf0fa44b1c2cf0b8925766688e3b0426385a49fc4470052043c22c492d9f6229f2481c3091a7e0b8a43dc309061a24b241dc305107521667008dbf197120fe15e8364907b012c08b4823931e0c4449f4811861a0c2449b480d86121df207dc0fb01fa163a376c6ed1c02085c65c474fa06a0c2474a4725838605fa334c66920691c8e04881828ddb085410f8cac8dbf1bb463b46d9801a006c02b805d071e0fd236bc43107ed17fe4f38475107d13862cf84e08adf0fdc7848ec08a4f073c3a7451182be125a25ec42f0db10d6e2ff8e9c85830c741a785570bd50ae616785be8453003c08b8eaa811b3f84046414983ce3bda07ac2b90b1a052407a8b2f0452295215cc0f5165e28f441e8a54856311c415c414981ea2cbc158814915e6295215cc47b10d50526158814901ea2cbc15c883d12ee27cc54686df14fd0ae6158814901ea2cbc5368a7b13d23af44b342b1965e03d452a8a3d029203d4597844502be20f458b84970562))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c5cc9036839b1c9c64f83368127024c05b80b3095a017402d805908d612bc2cc864316221ba47528701093a40dc6408e891c52366c6a787330502119c67f80ef033204cc09081cd04011c06257846b0c86024c05b80b3095a1c043f18b270fa91c060e7805d00b6016402b8e891c52366c6758d5512961bf467f841f073a03bc0cc81330d463b5409146439a9212be23584af0c8612742398d728c8702d432144af88d6024c05b80b3095a02d425786439e161faa257c05d00b2127419b8c811b36353c099872688d7024c3f08b270ff9024e05a8017001a042c04987ed0eaa11ac08984af1e162052257c7ed016e02cc256859d17ae1e4c3e287fc88d711cc3944093802e003408b80b7016612b425787e3066e024c3f5876d08d6190a371c8091c29190e0858f2719621c02235c76d1a6e1cca049c4af0fc602dc05984ad012602dc05984ad19020cdc052805b00b211ac39384731c52366c09b8dcf03860d241098e4088d7017402c8d8d062f39942328e588127005c006811308e201646cd8c81012604dc38e40938b4611c402d8e2900b2366c02e8e8908ce11ac08580b3014a373c0e18171065e36b40c980f3029e190c37e809317ae0a0418b44af816e02cc25684af0dc6320419b844509260164389874509f205c46cd8727026e373a389cc810b4611c4222849300b2366c0858017001a044c58b81711b9e04dc66046e3866e111408587eb0e42352415a8d9c895f02dc05984ad021602d43718445093a1c8415a8d9d095d1b8e6a484af9e1631da05ac4af016a11b438d85b1066e16a438987e3189e1d445938c9f021611cc3f686e30f311d465ef871b816a352405a84f90fd51c3665e8c7889f311cc39340b5895e13e438980b5066e1c343ba80b3014a016438d470d89f202d419b87ea816b12bc27c8713016a02cc02e805b0e1a1fac2d485ab0656313c3f287ed061a073c3dd87511cda386c27b8e748ea316a425780b3014a005c006847f0b76045c0e1876b193d1c6e39381c305a62e3a386c71b09f231dc25785ad100e160416887750ff6126c05a80b300ba016c02c87511b123834163870d06462c5c3a2475180b6016423481ff1aed1cfe02e80591cae11a46c5471b895e13e4389849d0b521ddc05980a500b2070c64f81b7023e35742dd8d608e271e9419b85a90f4e12743cd44f9895e13e438985b10b2e1d8c16982b3116e1ed227cc4f90e3a165c2db86f50d1216c425780b3014a016c02b81b703860ce41698c8b042636ca27cc71b09f11c8639f8b170f0d1c6e2c0849b1a211c3602e80591b0e11a472246e38f360c343b644f9895e1b8c27c85d9014a02cc0e185b1016e016402b84ad05a636346b18cce8dc713e425787130dfa0c3438644f98b6212bc27c82d30dc61ed438d46e389f2165c08588d50ed913e637184af014a02cc0e185b1016e0b4c27c87a7095a1ca40db8dc489f3165c2d884af0b6e1ba433882d3014a02cc0e1858300ba16b43a887130e421c3427c82b30bc617943848bd902163c1c387830517b6393427d8e448ea316b42cb85b10b6e1ba433886eb0cce0b4c2c1805900ae005c006876b0216044c27c90390bca1d443af87bf82be1dfe17c82ec8ea30acc08f82c3059a083c63d46e3895e029405981c30b6202dc25387fd0b5a0b4c27cc05d00b6016402b8d8d1cb238546678dc508ce04dc390870d09f21b8a399c05b00b238a41638d9a8a2319ec68b44af8fbe02dc0598d490f7e129c399857305fa12bc2eb85970b6e1bac2c08c5f092e14440a5877f0cf62b8429887cd04561d423dfc5811a221efa6b3c4d501e935262388d3788f61c6a68bc2b505c133fe27d8e2688d71bf4163846b1aa5202602c82c71b191f7e4048bdf0fbd06e606581b91ec201925efcbdf066d33861dc8e7e8fc71ff424e87e2993f1ca424e871a97bf16a43ea849d0fc1202602e805b00b2073c64f83370b5216ac6708c4f0f7611fc68b849d19fe20240ff8bdf1af9345e2c087e31a23317c2484cff80ba016c24e846908c620240ff8e208f771ebc24e87ba993f016c02c87eb05aa327c6bb8775023e1c9a64fc2d50e4e016402b8c9f18f6337e10b8d8e993f1fac08f8774992b0dfc5a54c77902a12743f54c4f8eda12743bb48b1826604c464a45f78cce0ad445885f697bf11846bc4bdb856e0c141644bcf8a620aa42af4b198a5e2bfe1bf8382940304c45004aa78b8e321a405c1b110152a960628c9e83df14cc0f74a958b962a52359c0770d6528060c68ba093cf0f2c017806489a7134c76d49df807a01aa2a8c5ad0aa217aa4e3c52f14a218f24d9c04b071126660739024931f152c57f498b851a2de24b9c321063e02fa492cf7d0ab9248e6a48ccd0266362a153c091054d247669e8cd918ee33b2392c07f00fa028c0568724923715242b148fd91c21aa206bc0d71fd523d6267837d09cd198e7cc86088a07140c2c74569861220a2204c44508923cba172c409000507be26881ef09d1031e06382d905ca0bfc4b9852f0b26198c2b481f11e7e359a475c0a9154d23a60cf8f2e8f73262c5004703841e331234dc0bb0d173fc400145698a5e15a2331c2e50a5e3bf22b4c26d09ff13441cf415b8052056c777426d84da09bc151824285cb13fc635866305ca031c2b488e91092296a331ccbf09fd093e115824e89ff) (ReplayFast.packedGroup 6 0x2f1413f835916cd2ad602789bf09ea0f8c5e58adf17622f140a1871d04fe2b320a8c5590b2615dc2b9859505460e1c1ee850702a208147418ab19752085c5c341518b2616540098150950b164c2e982ab0a622c24113807d17452a0e154859105b208746074a1983423fe250ac59118fd27f62c882d91629265e4cb85931a6a164415482d9181e08745c8499780220aac1548996886710cc05049bf937e13d427b8c3a937f2f542798bc0932f3b044f8498ba0be10ea1e0c2ab0762265c4df89fd0782312c6148c33078a01c455f43c1937e27f44c58c2f184e0f041e28c2b0e122ada4c5c3b1131527f64fe89bf132e0ec42c98595070e30a24fec3b105561bea4dfc59105520b644df83d1181d26fe15489bf13e3164416c8ab093cf16441688c0e93bf009c00a8baa937f0ec439f49978762265c1e483cb0e7e2b224cbc3b10b2616541c383b1185e0f5c39f8ab69317164c2ca8386873300241cc4975928e37b470b895d841e33424a3c947042e084464e49479baa087465642f185e206a4175482b8dda25722b4c569105507560ea81f4913f1c2435f485d81ba2b52255c4ab10ba02fa3c3c1a503851b1e08281668d7f1e1c44f86bf0d8d241e07189de91ab0c3460248b7937e25d418289f0913f1e1c10d821d042232aa43bc427161612b2432c3bf0766336a3e1c0e100e11cfe070806e8e7b0f7427346638b12160433142f38106020403f82f30b1a125a00ec01d0f8601f403f8baf10ca05fc39e401d8f8600745dd42298e7e2d3a00ec0ad003a2ebc05181c305fa08a2432cbaf003a003c08b485d816202b4041807f1a7d20fe2d582b89033160c2c58506902b0f146364809975e129a35fc217043e08746e9465f849e1afc32f48078cce3d7a3f2c7e5100e31641238c5c900f09241258c9a8ffb14bc2af40af815e02b43a183228d8f1b1c64b47fb9e560e3a3f6c08100fe1fae17a82ee8fcb316c64c824d196d15ae01380250579110e221856b120e11723f1c5310ddd1f8617e8aa689fb147c27e47df891a3b1a2b6c59f1fda3d7a15fc56d057d1af634e86bc8faf3f845a947d583322e823e9c0cf13cd1f362c88595143112f65b98b8316ca2d8425e8b768f8b11ec43247bd887e15923ddc85d10ed1ed60f590948f6314bc7c987710abd1ebe2b38d470abd1eb60d2819f1d2d1e9e2ca8eb08def004c37b47a5852a307a27ec1eb09f91e6e29984e88f33037c0df4797886a262a3c9c1ab14291e1e3c38c73194d1e1e3c38213041e378a3c3cdd90432381a358c5cf0b9a099c35847858baa060a3becdd90426329a3bbc5950eeb17242eb47719ede0c9c78740d78076035a3b6c1eb11c91dae4ff836100051da6025845685bf0c4415b82de81fb03e407e84928527020414989988ec727f44cb8311128d1d7e1498242875b10941d646059d360c1430247558ea237b471d820d1c2d1d463a8821b042238023a8cddf042a37523a2c9730bd91cfe65e8bf48e731d5c00a806a8e6707ac0f388d686a300fc3fc426184c207d209cc351028604dc6c5401b8272050c00d4139994604e463a412381e6048a394c2fd030506e60c6813703711c9e09b8d328477077c11d472187ba416a38fc35d082e0e6a38ec02b00c91c6e2118db08e2b004438a42e1856e0b820fcc04d00520df40fc471980f201dc67d4715804a0e2a389c027004a20fa387c6590c311c260718ab4851f14cc27341d983b20a3c7c247018ea600fc0548ec08dc7082405c8bcc825f04bc0d081808d1f00f408b467588560d9c0504673893a227c0db88188caf0d847e245418cae15020b7c53102dd1776373834e8acf0a5c10444fd8bba159c27e45dd8bba16d2331c5450a0d190e207843a83f301340fc462988e22a0a27cc5c90ddd12be223845688d70bec5df43378a62305218bc4fb09ea396a169c23701e90b2e0cf807f01ce3daa0e7cf2d040d073601680f10196053c33180648337066c2318ba0816f107461c40b58822119461c40b3882e0d741cc40a587ba1fda049c0f10316053a02ec3cf15090166016862880af03742118f83002a441200bc0170f79006e09b8d6e802f024c00b8c1700ae006c02c8769023e1c9c02b82b3002e169c05b80b3014a01740e182d30e7e0c5c2538bd90e1207340858c5280b31da402b801b023e005c049805b0e3a073418e82d51c260b1c724405788e213e200dc01700b20b546c540178ed2024c02b846b023e02d419b849b0bda0c0c2d381cf05660b2c33986750cf61a3c00b87ad0f621114249814b1a2e1df47278f190f2d005e00b847f0fae02d419b849b0bda02cc052873900361e1472781c318a5006e18180b70036345c0a58b0288d7073c38a405788da1da42d38485090e015c39382b31aa61bac3338f5f08d62f64085845d088a1c72235c37f03d61c7a233c5311dc1015e3b4811f00b6016402b82d518f6337c6bb41cd8e4e1c3c238859d17ae042c59387188127024c0e687bd08ce41f40e6446788da354c3748ea5016e02cc256846b08ce1f4a235c46d016e02cc256877700ba016c24e894b1cb2385429a8cff0a161dc2233c05b093a1b8c81b4017802e003423f8116839b073404987eb039e1ebc23f87d4839b024c0e781cd066e12743dd847f0fc107360e68467023e02dc05984ad00b231dc16a8d8c88cf1dd462783368403)) (q (ReplayFast.packedGroup 6 0x2caa483c3ef120d1c6603a8718968b069c7ad4ac581ba2b120adc2f902b52ce60088c2494a3315c5284b2b85f62caa596c2f51cf12c761af836908b92c5e21286c0962b287424e8a2e960b0bd47774b0381b22b12580c3dd0df50dbe246836e95fb012478e404b822604540258b328247064c09146498492192257cc04706c20e2a2a1c33d0bad0d5e1db8356833b06742ed85428d0f1a1c72a4ad98222043c56c4af5852a0822450cc11114218f2578cab704dd1a9e29887a6891716342c08e4f09161a9a577c55f0aba41dc575c7210a151ef629787bc95d3047c5704ae389422a62185c5ab1d1a31441858c888dcb0fe437283f695c30c4415b820095bf352c7c0907295b70adc5da45a38b460c248378cbd0bc12b5e2c98d7a95a710a44194289a0aa31e2045c2fb05110216042808b19e90dae2b5836a959f0764104829505d52b361928e48826f36cc6bb81371959093612685ec85933c5c1644a3d9e5a28f2387c31d049a393a110c6510441137e01a83730e1e022215fc1ed0d92199c15f84de9593424c5884abf861240da55ecf01137d2ade0fa81f70a62428a55ac5e7036210d42564ab1827e2d520e6c13d039909361a6834b0f2e17aa0b6c16702da06ac2484085810a022c6b4824d1b052a961b58eda91430a54450492b84a624aa54bc3050622276202cc0f100b12a4e02480450309273617d89cc950b03e40b4494190f62502541c53117f129be1748106946f06c431e4a318a620aa42b24a198a62159250ac025002a044a4fec47b14dd2656041842d16e9091e4ca8d191a02091c68a49f18baa0d2a430c86110cd0dbe0d5836e9247248c4f88d2d028231ea4f8c13b026a319a144c2a9069504e609c828893cf08ac16f43338a6a3db419949df88b20fa422e49cf9fd605fa4e6c5310eed211617c85cb1e5120ce14c8b7a871f034442242f185e20e3c1868311106526fe17e834e932f00f45494995932a38b41258de2932b09341248ddc8da71b4c00a8f2093130ec430f493380823b02495c03f211d211613c8fd490770fa42204831878a2d22411c19117111ee607487b88fbf10b43ef4805885a12348824503884e129a280c5010a051f3620a82851fa91ee614690248287032c0a180648ec7077c12146df87c6187a36ec18f04ee1a4a36cc07904fa3f52365c4290db918661f080708ba72c7468b457985fe02440c345779f4e2ce47c645698ec6273c1828988897b261c4fd83051399106e20d89450622265220dc30d061224c21e0c763061a0c24499438f85e220ec42242f18ad220c2144cdc3191604ec6ae42118dbe1ee20eec82306120c34495415185ee0bc2045c08b0496091c67b408b99e609246b54019804e07741cf838e801b0aa400689f10116164415482d116d60a241d3801913ce08445db408b801a265c2ca82a913e21a3c154800d13e216441688245162a022c5748aa50c2a3f4420d85591d6e0f044f38c13180205441f28c0306af0d5c5a4441b855216441688b15048a022c574800d13e2302455286190cc203142c882d10b2a130450a848107ce0ec46018283882210ea045c00d055217ec4f8405b981616442ca8484801b2a0c1e0805b05520a0c20d808b0b262e74006899705560a8c1548245019e16442ca8b95168a186416c8b5f13fa1984099843b165a1034116441b8782016c045825313be003420d8af9097a3c8457a44bd8ab22c14129857716022b8c2c98b9d0ae60a8c29284bd06aa2bc428384f3171a20144df843d150912f658285730af2067c0d181a5092617ac5758afd0bb62a5a20dc2a9132e0034045841b048a1ab220dc5910b2a0b645af89fd181204cc50c8b2c8507164416c8ae882a3164c2ca87cd00bb147c509400d85460aa400680cb01862d7482c8ad6801b0f0400689970552091402d801902a22dc402e8aee82a3094c4ef85930b2a0466026838e81170aa400c400d801a016e154825f00331644751400d8552003400c802f132e174c2ca808b15f22b6c1e5825300b6277c032860f0cc212ec57e8151086a190c57a9105091a2b4c0c1818b039a046456741518d962c12045c997055209141e085911d460176356805b8b2a04f45af89fc8033164416c8b6a801b013c2bb857305460aa42ac83c102a200345ae8b7117064164129802f13be2d9413f801916fa016c1f18f210a0e2e3425e40198ab22e0c13f8ad7078211b400c805b9e422ddc2928a0c803315645c185930b2a091421e8f210db22a145bb81890836022a006c151078215642bb857305460aa4122800d0a12141c02d8425150a00641f1805d172e30ac82c81430d5a2bba02ec189009e00bc02e825504be2e2c5d68ba504fe3c440a18b9f159a019202ec5910506074455e804905b227f46058ae9027a00bc02e4283848a2e9456d81430d5900662128edb004e191a006c3c10ab2013c2c985910546003402d8b8d040a082c5d48bad004e071c5c5801915422e6c2798a30803315645d6827f00f2091421e8f21150a2e7c0c4852508363e3a006c3c10ab20a8c1548ab120b2094c4ef8a37050600640068abc946f2a844f389bf8b2616444df8a31946e147c51842838ab20f040a88ab104a60aa4151905913be013c122843d080a2a140c48ab5185e31545808c4317a200bc20d8282956b2ad410b8bd4956b2ad410b8bbd1762) (ReplayFast.packedGroup 6 0x289e087845c943b28742b74a258a36290a510c43307e5287e0338c06943b10cc2ae4a1388a2163a501c6e104d527ee00e84ef09d20e1458749df8c26231427749d98f9200745e78a3115a6022a4ebc4270ab927461bc893e938b147c28d8a7493573194216899e9353146c52f49a58a3e22ba4d0c1bb05fa05644d047c58a361f124d0c9c50e51267e2228b6101f2125a4c6c2ad0ac925560538fc692a725442ed8cd3043a37ba4a8ccc5043a379a4a5c5b1090d24ee23d84710a3e21aa496c5950b9211142c748d5802a101242dc01d16122862428c58915b2277a426c82112962922425c43d087e02fa41ac51f14f5208628f8a6c8ed317542af46b38a3e27ba336c51f13f5180e25681ab092d134e28585090862134a2b8c267171209aa2a7c76908b10176291805c89c32bf422e44758a8e0e9428542b7836202fa127c10f088d058e16a8e6681fb03f415b824f1d3211c450f8163099211ec2708821139a212a127c54f16221ba44a6857108ea110c1888b110dd619ec5648f770fce079412788f88ae3153c4d28f131351153e0a28a3312aa3ddc47f89cd145d0ade4a782b70a9e2cd43da8a128a9f253c15b899f0f6a11d658886e91d4a2d7c50f42b7828a28cc496828183d63bda127c22502dd03f60a281cf0a9e0adc07e8281109e093a07ec145039e153c15b898d106a03f441a8e9d0dd219c44d0811f13a10ade0a289d91356214415b847514490ade15b859f0c062bec0988bd8850318a44eb424f856e3a7459b8b7b0502180c37586f5084219ec34482df10b641bc139824e8a9f05140e789550c522542221c3111d4a3fec2218f1a8403047c100444389360b840a58c64849f034435941cf839e24ec0e78a971319073e5b3830511aa25520a2c8a51406171c35380f5140616545ed85c7144216a4353874303ea05142228ae3146a153c5d58bfd0d7e1e9431e81ce8397077c1204145940628845138c170b8e1a9c23688f903da254c35282b30cd61994336866f0cee072c33886011a9621343e38a1d0992169c2b884431346212c085824f023e087c0a24bdb8c6a288251ac4a31c0606a46324a21941e13f4504484d909a288451a8bed17692f5e2ca8ef897ab1a9c07a47e58992138207ec47513410216042813b0fc9012e07e804a97a3061c0238b3c977f06f40dd8ec7170e057c3f5401b80362efc6d7813b1ab12efe00d8c84955b041c5df48e9868a2dda2a7c5a90b8e0bf42ca845d0a9e2f440c3454f88ba1c5437b82fd1d5616540de8bd5030a153c2d485c711d212845c789730aa218e638982bd1559153e2d485950b8e3dbc3a28f4d0a9e2efc77f863897ab16a42e38bd1808e2ef25dfcbbf0bd92f2e057897297332e640c24bc58bda3b2c2f54bc185aa0d4a5dfcb0d19752ef6389838a95b70c140db8c4115b52e765a3812e954b15ac552463b894217ba0b4c31d173a393a07dc62302d20aec31d409981b6026200bc01701f5111e00b8446970f005c5c34b8f802e2e3a2c6c0170b19113600b844c8e1f005c3874afd802e2bf25bbc01716ed0dee00b837a960b005c5824ad9802e2b62569c01715a5093600b824c932b005c4ca4abd802e2af25ddc0171f6d1ee600b87b89067005c4194b0f802e2c3a255c01709551d1600b8744938f005c4e34771802e1dc23d8c0170f6107e600b81f8895f005c2574293802e0a4a5d8c0171f4925ce00b89729333005c4cc42cb802e0b2a4c7c017131d1e5e00b879682b7005c0ad493f802e24fa526c01714990b6e00b82da975b005c5fd4227802e089a5bcc01716f12d3600b8b4c96ff005c5bf4b09802e2c2218ac0170629225e00b8896864f005c1934bab802e3c025d4c0171d9902fe00b80be8053005c0144ba3802e3a825cfc53114a12e767dc85ea889712542258f2095772aec24a4a2383ca2caa3afc2430ebe0a442f541138576044a427c84f14452e6e2438b26973323a40c342c185ea0b0460a47a78a661e9a5cbc2ff04cd2e365c68d94972b0274032483d88aa20f2432cb8d1b251c8e0de87228e1f0bd418e8ee70e1d16364b9824c887310e46748ce11d0d161e2c585830b0e16342868fdf103110e621c886519c52c4e2c0847f162503ee2ca80fb08a62bf2362c6c505992e4626881d109d12e3e03f8e3e93fb17a4196439d883e0e72223c44708b921864fe8860971b2e3423484631cd92e3673784651ce50dd601c8374889b11342258028811b023435a4b8b88a63b225c4c04503ed2e1e0408d848d9b01dc3664b83863a2df617a82ea96f73a747538e9e862f39ac18b8e1696ef17ac3cb85ec909f2124239884e8d8f01e403a8d0c86f714cc36381ef06f5288e424887108f2288a5bac46108c636425b9c1ab085a3cc401291068fbb160c2c5850885cf07ac3ee851705cd2dc617f88b48673086419c42c985920cd25b5c1ab1f112d9e46a89aa96cb166c28d85b48d8f139c58781f109dd12f669d88b11ac90a263638f0502cd0a061448b1084fb0a0413e8dfe8837106c25e4b6182da125a5afc311206d2d761888f1a95a7039c56941cd83160732365c1b10d9521961de8864969f0bf461047b58a3e1ed2358c5cb0d612ce60118b38854f0bf41534a5194a218f2109c21317092d2620b8c48962f0f8c58b471d81861c720b7c2a902dd066e09a819a816f118405b4b2b8a62))) (q (q (ReplayFast.packedGroup 6 0xdec47a837f02a200440e081f7054614e482c83f9047211b419285ff119108e61298011057602ec13541f786fe23d42b1897b1d8228820adc08d0745056600c85b11592017421f808d001a006429885b1003a0b440ac87af134a0dec64a80110afe3b0441585590bd60c9c2f441598b620b440068595003214c40ac815b04ba1ddc0968a1f11c1056e0ad85b105a205640468d310555056e0ac805d087a006400e815b05760dec4d2415b80320bdc02e843f02b202340f28f5d001a14c400e8a03047226941bd837f09c211242238457021611b477a415980ba00344d2815186fe3eea046c019011a28c4006853100ba2bfc52185950b620b4450d82ff02b615240ac841b064a2ffc559815083bb172c5ea41518a621b9c71b851f02a1056600c82f702b2056c2e5800d0b2a2aca0adc0190a6202342ae4159803214c42b2808d8032290c00685b1011a286c17f81590b9204b416a800313b20c920acc5311e51054610a8e08811b003400c85cb14be2f5400c805d087a00342d8801d05a2023415185591612148c0a883e50fba15a44ba408d85ee10fc2988aff1406076411c808d03ee00fc415408d8a6210fc3198a02801b22a400c8531048a01741d885b1003a056451882d1001a07741bd81ef00220094103835b017a02ec2068fc10656056c2c383c120b212547238d1b0192023421d43c1817a02ec1958fbb0f8a12547248e091bce0fb4381435b80ba006400e81dd06f6009400681590a6216c442d80a7090a2872155c3250a360f0470482151c6d07764e2800d8b6200640ac8a3105a2017400e800d06f607bc00881dd0556191c76088610a01077650c8018801b208400c85870536077429a8a4302b228c4006841b13d225c41ad866c801b00644548587001a359a0a8c1d91f0a076c0a845878032056450c451f83b23e140e8826683bb05643e7801882b300642d88ac9003205640f7805d003a0dec2d882d103ba081c008843f0f8a3b04280c485199a085c70942bb857615a20eec1dd03de164c29884cd18d63efc39e8eb70b0e2e8c28f85590a0220aa28fc53115dd056600c85b11592056451242d38a62157a0acc5b105a2017421e8019003a290c0ac8b090ab2208416990771c3e1f742b4851e85a7006452185b105a20174169841b064a147c1f7895085a7148c1f183e518c5056600c8a4300ba22a400e82d30a6a152451f815909362132169c8210a620bfc2d882d10d6618a452182d308360c9471b821f19890b4e314843d087e14c416981f703a2387c71c821f19990b4e17f8013152627ec2b882d3171d1ace133863383b21d42314c3e50e02142a2ffc5b105a2125437e8dc10976391a2dbc2fb154d15a6584825302a1125628d83c080c3018424a43c1878215a22bbc57b0b0d148e40c850b03b2054228fc41b1599144e289886a8a1314241d14443887e2632199c59b0a45006602e833308860064284c52f003a12b664a837f09c216245138b0e80330064512444380320e8e28f89a88667269402e88a906fe3eec64a832389a214bc27081f285bf059449e41dd8b0a047475b8b4a8033017450d801903ba03d45288c110c7a06c42a285ad003a22841918509051621442b141dd80ba006458c893b143603d402e80191632077416f851f14c50b7e56c859f0b6e1bac33d86e908860b7c52c822b15d5077656c859f0b6e1bac33388e513621f941994019803200744e388210032304431e8a1b01ea06c42a2805d14a20c8c450828b0a16158c1d1863307c62bca00cc0191f7e079450d80f5149228fc4ab85c91dee0acc485847503ba15dc2ff44758a5e164c77c401990420062225c6a511dd0566425815908962042199c1ed1dee40d449a4019943603d402e8019064a106c41a83330b6207d416889e90dfa392429a83ef12a50cce41a8a1b01ea006420d89e916221bd434483330c521aca00cc01d143603d42108a3f134201742d881f5095a151c21e83a508ea158c3238013003212141f844ad85fa16c400e8bab017e2ca425685491e2212442c0858915fa1422594c2fd0b6200745d580bf0a92142c57ec29515f70b541a54af38b620b447b24a51803a171c2d68a510a8a18f419085d1063e212c2b18bab074a11d433187a495d72bcc47244218152029c05581bd065a2af20cec4210339106e28f841a91cb147c4724ad98a3e256a53ac3a5094d28be4258562943701744d28b19115125c628f89868b3b2c2c4cc45238b3a167c4b8405d8a4601745174a039406099a3cdc973133503f655380c680bb03f402e8a1b0b2a135207ec5230b62017453a8a1b003a03f4266853303de13843cd88f503ca24fc2368ef71299253e4a78a3a95a7267c5934a1b8b62007450d89c7018e29d629188a49437148c2d880fd13ab03d445240fb835603ea135c2f70a622ec413582a30655253e06e826a902b20546578cd50792337237fcb2919960f1472a405d80ba00744e38fbf03ca29d429189d51436253c56982b30dfe085433286711de529d652f8a7495a73d7c4a74ac985aa276254bcaeb0ab929ee196834e94eb32fc02e4a5fa0fa2762521c01d173d284e2c984e3142528ce21988370bd127ee0228049030d175e2668c5106be2b9a19dc33b0bad232628d88c889c300441c284e113f528be28d8a0a89c323d42c9801d09ce16242c2857f09c1) (ReplayFast.packedGroup 6 0x7ac5e389b48cdb0aa40b78b2b0d4e077471185fb01ab0354282424f801a08e427e824f1ffa1bac333866d1209093e4c3824f124119b6352895a8ca7156c1a7465185fa2bea324c15f1ea2180424d857b1a560c0c3bf463b91c21afa319c4050c5315ac60e460185fa1dd227fcb0f125905960b2828082372b4c5938b3306c2046a151cb0306a509a62c082a2847308e40a384ff05fa16c413444ff947e08e40a385c908e909a60a880fc847318044ab8fbf028e08e45958269055213fc31442399f7e18044b4800d0472220a314c2070b6218a2300c1510c02051c2d88b2b02de0aa460d81d90c530b5442c46018c52220400685b91e4a1802314c47711491806352888c8bff25d477687548a0f151428345f78b8e2eac559863a8bc7351c4df45078b5a30342f58507036229d20efc5c703be1d7a2a8c31f0aa116ce7e18bcd034211aa2cdc0e90881161e05d8166847b2e6411e8fca8ad31b5c37245618f3e1e8228fc5e3161913260b58f630bd508f6023851e83c313240f08697047a2a12264cee509922a1211ec0b9047a132617581a91dc912f625e84c918e1148e5b783ad0ab9147e5cc8feb014e3cba28dc0bd1db9143e45b8941062221ec4c8401980323922249cfc9092514263b1826487ff17243454331831606341988f5707fd12f625e813d0e4d11e635486f907ab0f5423c83d9079a0f4c66b4395923a34f46a883948a0307fc40e43d588f20f541e783c719d10f5666d83d51cfd11e623c850107920f2c676450199ca0f4474844c99162320a1b8c371099112c62588cac86f7213c424837a8277384c09d8d7689eb140427a84f71cb9140670684f31c31132672b8d45199912c670683bf1c2112565448a9688f33a0473e83d719b111be30f8ce684973754682824b1bfd0b1e7258d8d058e3852225c0a9017206fa21cc81508710e5669e8cee871b17c429e83b30a7d0ac6158838d07ae0f24663438d99a20f2c729436d8dfe0db219cc68706723234665437b88f211bc438437186e2332c1dd8cc886e30f0c6a1436d99a2398c1df8e5a86731d9c1d98cc685af02f47fa42b19cc6332c1e88e508447194411142a388922ab2140c44503e20d8424b420d983632b20f8c445189a31920a3c20d03e2051c238886e841b08340f8814708e220b2127c59f047316d437586670d4908360a381f110a600342cf85b50dd6199c364846d1792042c22f884904720dfc15841f188f6051e0068147041a252441781f10672236a0f8c147041a224c0a3820d12d6051c10687730b6207c40a3820d09fa260a106c20d028e22ca106c24f050200342cf85b30dd219c43758667028e0b5c006820d0d4a0a8a16bc0f5049f00342cf85b30dd6199c2d88f5f03ca0db416b824e86db00342cf85b30dd6199c140814706da094c53b436d801a167c2d986eb0cce1ba43388155041a094c1868a9c850300342cf85b30dd6199c0a382810d4a23ca140c1470f4616c414089f903e227aa135c66704a707ac7af4147828e09ac40b814704d60034129881f0b721bac33380f5165e20a2135c00d06da051c129826b067221f21b6c37b04d7094c0a3826a867316e437a86890de2194c19c426b8896003413585b90dea1a24378865311a20ce614e907303ce088c09e836c84d7003413580f5089616e437a86890de2194c375866706e20db481a88cb053a0ce483943718b721ba437581e503ce05447df88d91196233c2cd84cb00c617dc4698371072a0e32225c8cd001a16e43758667165e03d4493426b84d616e437586f10dea1b2433386530d121ccc5e388d7053a41cc1628339827a088a135c26b1289094e0a38339001a16c416b81c104a6371a1bdc14711110ce619c82ff028e16c45d981f112ad0ce60a382ab89fa256a135c4c903d6143a106c59f1ebe36d41068fac841f01bc60d8bfd0f55056e8558528828f003415585b105ae056c0a381510b623efc29782d704d637ac1078e131a8e08242b3856084d7051c0a8894a82b700342d8815a849f3efc13581ef040d07c617f80fd02a20dec1bf81ef03e2093a155c1e50ad9083e107820d199a1cfc71c426b9cce3eec6f68e17186e25720a3c5b105ae00342258147038209ac6e34147828e112c52041478556112c258800d0b3e16cc37586671ebe1bd434486f30c0219ec07a84950a02047c0db8339028d12c60aa84b114c50aae15588a3089700342cf85b30dd61b2479142ab801a167c2d986eb0d92199c1558f2308950aae17f800d0b620b5c28d884313de0aac284451b801a1f1a284c11f1b1d14064138d5b107113861dc8cd089bb2f345a39043014e06844e744959222356c4de41558b8e1a9a080d0ab179a04040aa425384a62222223c31d1795106e17d872287f3030c324436386c62e2a1e0c0e70f0d0e8e0128b3886cb3f640088cb50b9e172c2e4803b007a2e621adc2fd149901660a080588657034436e423b9ed208ea15dcee717610aae8218b9c85470c14473426b914606dc40d4253836e205a11cc4dd06e2117a08dc99f080a02ec08d89aa83ef163c1b284531365056e2428e6682b3029c4d0408d979a3f0c0d0834c80bb109c21489fc8033361c09d8cc4801b023402e800d0a12023400680190a6201740ac815b1f82269447a837f02a202847f2415b811a00640ac8a31001a14c402e801d02b6)) (q (ReplayFast.packedGroup 6 0x36cc15381bf0bf632b402f8db3034235dc0998212806b00d42fd8035022b017c6d98115042702546a0411580be36cc08a8cac82772dfc2b14115826603ce0938d76806b00d4705837701e602ec1438cad02762b1c682805f1b6603cc0d28e15050e0ddc6bb80351c1632b409d81331a8211540d18e09042601440648075176e2ee470b8257022a05ec5594287806a382c153893281e70ddc6bb8213006a382c682805f1b6603cc709813b026a32b46a08ed91c2e0ec41f0828715563822143ce0d08ca007402880c900ea066425b8e150f2e386427a87cd1fa20e7212bce1909ea0672079c21300be36cc554821300be36cc1bb8d77176e0a9c01a8e0b186e32b40998d41127238240cc80511a0a03245dc81bf02e23be46d080f3082a38542098aa31bfe0a1c12b823e882b032403a82a71aae38342088aa31bfe2e1c70c82851fb62d8a1bbc05f024e36ca16ec3d71c2d084e70b82a7006a382c49986ec8283384c09d81412136350209fc0c91316022201ac2a7006a0ec41e5806f195900d6682805f1b6600d410980ad127204fc554421380be36cc09b80c908761ad47f08cb2827f382403f80810fda36846ff82dd0f0500d61098d05027e00fc6ea8e1709b600d420a869906ed105630a8cb2836b42746bb4137882a104c70c87971c29017e153805f195a04dc6bb81310d86350209fc2a71d8104de02f8cad054e04dc6a0813f036a384a350c2a7036b26ec8548e15036a0fbc25d456d8bf634120dac2a700dd04de02f8cad054e1a8202fc05f036a04f46a09043026d0a9e153856c897712ec70846b18976385221bc1cd1b410a9e21b82a71b6510de05480ab01be32b40518b79086d19e62608e108c8f13046d942a7854e12fc70845d18c86383a2b6c2a71c22385425d8db301be0394109c2131c0114366568e0d09ef0f1470b449f87a2385a1ecc3d91c2d11be0c8818f1c2a1b2c7044437970a3802153c0e91c02038c109c21319590a7e6d08b471aed08ae5c8829e82b310dc0ac89db048a22a407a8a450ee226b20acc159147e1724454847509fa29020acc8a9147e172423a8a4111520bf451f85c902b21bbc5234159947e22a421b82450ba20074523815912ae0acc6b389ad04560c0c1888a49054e3c3a115ca45086e07b4115878e886f240451f85c911520e4421b8a46889b1dfc81a443789fa255c520823903ca15b21cbc2d5072d101e61f844c86630cc420342758b963a3c79842258536089413a43ff863a28c45e78429133503f625680fc871b1c9c43242b7884e0ada084c5890b16042213ac531172d073e03c88dc81832af4035c1bd017d019e4fd81f280a707ac0f3891e800300540128021004e172c2e385c9000201ac0338647086e014c06080030b7a339c1928f4705ae2c8465d807b0a0a0cbc13a86b11e6e09147f38299112e20cc54785f51f523fbc20c82a08183172400a8025004e3ba479d812d0719019e00a806b023a1e7c00a806b0b96009c323843700ce11bc1ff4067802a01ac013879f0c8e10dc2e485850afa171c2e587a11f36030467380670626127c77485f9039e0b7428684f7055219e411588fa8f431e7c00a806b042a1412323c5cd0c8e41fc7c2446f8b0a15f40fe82150a1a11bc282479f802a01ac11943ff925207fc4d3406b8b8e172c03580ab1e8a0ffa3c3cbb514091b1615981ff0d8a1a923a9c4cd0b562b9c3a980bd052e3b6c74643838706355c185470d8e1a2afa3bfc1e501b11dce0f282388ee30a743b8456d801a15b23b8c1e70cbd168e24e85a2885f14bc74984051f8a10bc2f744cf9e222d2c2678f2107e51a3e02a807b082e3f52224c187030603e4347426d809a011c136423d964e116422f8449047908fe07a823e8ecf2a440ff897c8ec730b4550855c8ea30c94001441d954a3b6a141c3b305050e66317869d08d210741cc83da889f113c0eb473d83460694701472796ea2e32391c5590ee11c0e7718ad48a03140440b46f3830e1bcc0c247018152230237fcf93075e2cc237ecaf50ace3c3a37ccd39192204cc6af46f59c1a107470a4397872e0d32379c19f15511bc633a8b0c8dd311142e485951f3a1fe236ec705206d0e5e1cb834a8daf285458e46c983562aba359c0b90176154a34bc9d1095d1a2e7b8834c8d1315f47344687804e39da261d09f09860602336c1f501b1192623888548bef0514508451181b2051a1adc5c717ad0b6e5898f2a851332d414442bb886a2efa0cec28503390a9e2a5835a8097012c593424f830e03e465d40d981b2093c2d882bb0a620aa45d382a70ca20c844c78bce857713f406c82bb0472093c52a87430a960bf42d881590a22263a15dc4fd0472295406c8239049e0aec190874305fa16c416d85ad15c617da16dc4fd05b517de4b9851197560cce0de8bc085b703641998239001a093c15d8321060603d43a182fd0a22052c2fb84a112e606f483e82da8bef3d3c2f445118b6a1bac28889b085771d0c2d886510bd615cc15d84fd14a90aee17e81590bed093e27e8239115d05be5b682ba81b3003411c80d909fa298a06cc0d902de3ff437586c90d0d036612780d90a6219240ee8a3e82df093c06c866d049e2cac2fd80d90a620aa411c85b114da29c4300848515862fdc10c8ba481b3093c2d8816f16560b543e4808b1dbe03645d646878f6a) (ReplayFast.packedGroup 6 0x17c6a080571b4203c4015846d1c1601040bc40b7816a38540618d051c260fec5db8bb9195a032409680cd019638447008db31e22226470683c3016e05f447040b788c200ac56285111c1604d405b40b5816a00547e240b58cae382c216805f1a82015c6d080f10186341401582a71f062d543138007016a36cc7f883a3029e064c0da40b580be350402b8da101e200ac5aa862b096d015e02b8e111c26059c70a842d091a308c705805f1a8200ac0c28d7701de2d54313869d016a100a0c2c1671c2a03fc854416780ae0612096ccad019e032202bc12d1c2a384c02b819f0329015e02b805f164e2ee415380c31a0a09247c18ca10dc20044288816711760bdc3f14249818634140968e150492384a02bc0c31a0a04b470a8e1300ae09260b98195897236ca061c0c31b6605040048e15032a04b46d04195818636cc00484b70c56133a061ce13010600ac1248cad06ce38341e1871d032a0fec12480c30fbe38521b3c3fb0492030c70a8cad06ce26242b44307854e1862124c05f005600240208e170b8a117c21d41418972384a061ccad018603267098e0f019205e209fc05f1a8206840d384371b65032602f8d41195a00b401582a7084611041d880650c0e1a7438d8e131c1602dc7888e0c811300241f8800900561c7435686070d3a022470085591c321c6c70780c91c1a0f741af84251f1612a2064c35d10610226122804d0492423c6ff403186c21c5c77440099c22032402f8d41006200ac0448e13027e382c1e38cb309be185400487f2827f02247098e1100be350401881411c1e103c09f83d31c2d05060448e131c2205040448e131c22191c183898906be0a9c1e08569810600ac38e8805032b06546d043078112384c708805f1a8200c470683bb05bb104409f408985ba3844064805f1a8200c41838e0d0112184434885690c36355c3588db28ad30f9c30f8e0f1c220ff470543079c22017c6a0803108220c1c70583b3027d0c1e16e82a707da01c216ec05f1a8200c40158cad060e384416e8cac832b017c6a080f103290ed602f8d411b4232b406180f10056382c54380591c22384c36f8bf30e3a06563038609000e3f840a782a7032e065470a8e09085a2eb45bf83b48a27017c6a08a010fae18c2146c423054e0a342898cac851b15a4706858d0c0e183434e864b05190fe646a8f82851b00ac15385c11c16385c1ab8e190ab211bc1468e01177611f41fc45c188460a9c41d458d8196017c6a0802d1c1a00ac27b80648ad315a4656805f1a82368421182a708820ec40e6456988460a9c289c3ef0881133e02f8d4101e200ac70984cf16aa32b40208e0a896f017c6a080f1031612da201cee91c190a36015828d0532380423e8e0880830d8402083eb0805133e02f8d410982384406584b900b2385470580a51c1a0f0c0e644b78c7e053a23ec0d10bf911b605b8fd316a9118e598861d073d10ee0068866882b0f3470b402f805e050a1fcc1a91c110fc675b8cac8783186465643b59bfe0fe470043a587c21fda1ceceb71c150e3e3058377a092385a096c48d0259017e02f8158860f1c7406189c880a3109c0178e0d003a014401582a7019606340dc90490366181c27a80070d261b2c1388e09017e0c1c0d58b591b4107ee656802b0e3a20ac4ba90571a0906167098179896e38420a0c4b71c2904ce153838f04ee386444b8e08825f32b4015860b0e3a3414099882a81ef14bc7c98be7086a2f84492405f81ee38340bc835f025e38440a08e1300be12dc3fa8e1482f304bc70881411c2603dc7068b33030903de0a08e13025e38441dd805f01ee281202fc01d0282384c0978e11054e0ddc1bf839d07c205e402f83a5098212dc6d98e15034a070c63780970b5a163202fce171c2600ac372856900be02ec70a81fb08c635da0bcc5c10b8605e42b486f0873b385c0a08e130056383407b85c5001a21c207bc46108ca385407b8d7686ef384c7088b3307e2061626084b71b663bc470a4141830a1154705812f1c2200ac15381411c1a265c30f8cad1c1e0a1e1e5802f04af1f4c109c359037d050622a8e0b025e38441d98140837f193c30441418056211a097c2a7025e382c0a081bf0df6110456a84291c2a2c34109890717e62c547b78486842738547068e13076a118450241bf825e06145998e13005605e42e0886908e2217a0c2c47f1c2e00ac006885e82833c840a08e13120e32b409782a70846110470b821d1baa0124267878a82f300ac25287bb1c290506097846d166604b2097c2a7160205041f58455025d04d635e847c825f04d40974141854e2c0422a8441085204be70b85c50a1613d40068a6480bf21b428988708057017c6d9812f195a00ac0a041158ab2380201ac7211c1900ae015805f1b6600d47088179162e386470b801d022a34140978cad0186013c03a80351c22017c6d984f5105624e4704819d1c2a0f04152831482f300d4708805f1b6610a4360402b825e00d470883e307d200ac09ac559105500ae7058e0d1c2e0454682812f195a00ac0618e1906ae1a7c7f08088825f00d4708870900be36cc09790651a8104be085805f1b66384c09a8d771d8a0a9c0d08c6f022a2d1c0c24115825e0452099c89912e904be02f8db3026605cc0bc8d4102fa00d47088c1b01ae0fbc70981351aee2764097413380be)))) (q (q (q (ReplayFast.packedGroup 6 0x38540028417081e38347088007014a382a003ce15000e00c47078005082e38340178e1300be35040238cad005a084c0a140479c2a00c47078005082e38342078e1107ca011c0d78757004a04aa023c05f1a8200ac6bb80ef18361a14682402f9c260ec43fb84151c1500160038e15000a00bc0238e10805f001c709800507b232b41ce80071c261054002c0051c32015c704818f000e384c70a80311c1e01ec02f8d41054e0144656802d0196050c017860d04ee09f43258e01170e01c40d58d050982368412a8e1100b2221c7054051800a386402b8e09000e384c70a80311c1e017c6a082a700fa021c044827704fa38045c3892b035637546d080f100a23adc70b8e0b09b60d6455883750cb218b2043ce1500aa38341d280871c1501f606980d100f902260028e1900ae38240038e13031e00c4707807b0d261914015847d098201f670085591c2101c60c7802b001211f408a402f809e00ba002c0071c2a0a9c00283b1008e02da002c0571c120a140c780071c2600c4707807b00be35040028cad009e00b4065802f9f3e050a002c0051c16001c7098e15054e1304708842707d61102002c0571c120a140c780071c2600c4707807b00be3504015802f195a01c400286851a0a01f4043c0311c1e0d6402f8d41007230c2038c0311c1e01ec0038e1300ae38240c78285005e32b402f8d4100e201f468280c501071f5c846407d8762306a038c0311c1e01ec0038e1300ae38240c78285005e32b470a807101a603140688e111a0a380470b807d0d2a1a741ab8e0d07ca217203ec0311c1e0d6402f8d4106ea136c44c8dd480e300c4707807b031e0a141ac805f1a8200e47ea869906e500be02783cf01963e7c0174057800e384c0188e0f00be350402b8e0b00720d640388cad079e06fc017407180be350470a802b054e01c470c880b112e341403f868501e23682038c0571c2a06c41538051084e2d340038dff04fe00c4707852500be384c7058e17079a01c470683e508be285a038c35709e6150202bc05107e201440038e1300ae0f0c01a40578196017c6a0802d1c2a06c41538051084e2d340038e13028618247f080571a0a021c12580891c2d015e30386550c16032c02781b1054e109c5a68dff060600c403e8887112e0adc19382451c322fc41388e01039e08c4117818b202d014600386791c25011e70983b1078e0eec70587f71c19001e70a805700a2001c0238009018612c2023ce1500a20a9c56a40079c2a01441538ad50056017c6a08e1500e232b401680cb00ca181c003862f0c16020c0188e0f00ae383420b805500f600246828047019a35dc077818d02421a4c06481ab03623684704830f0299033670a80830012341402380571c1a00ac02f8d4100e232b401680cb00ca181c30581af0192062c5a38da0819301f40188e0f082e015403d82a70d2609c409980bf1c0210d470c81cf170237fa038c08300a20a9c0384083854e020c21380510881020e0188e0f00a2382c04186b51c22034c32140c398363412041c0311c1e0a9c04180b795aa3842028c051076200c470780571c1a0d7420b805500f6017c6a0802b054e0fa41f68e11195a385c069802d00ca007409786070c7e1a74317839b09ea225c704818f06561b646ff8b87035606bc6d08d7701e205340dc8605024101461d880311c1e015c706841700aa01ec01582a71c1602dc21383ef195a385c06581b32092007427a860708de1a4c13880bf035e01446bb40b780ae382c0188e0f1c22034c70682830d6a020e4fb83fc80af00c4707802b054e355c70580571c22034c04183b107ce32b43e9860f0cc2190a041c7ff17c2020a04ec6030949020e2188edb06d2017c6ab845d0901015e21890d6807700ac38340318062384401d84bf1b6501063508d76806300ec6d980310dbe0a3201dc03b1c1600c401582a7176e2ee402b8d05016e108c58b86c11c1a0fbc02a8cad1c2e010413880c31c32387c27a8357083e1f2c0d9809d0105030e21185550da20fe2041ccad1fa23f540668e011132251a020c031016e108c36083b1162e383401d8e0b0106017c6a0802b054e2654165822d1c2a1bd46d08d7708d203c402083da816f00ec705808300560a9c70880b7195a013c06787d30c0e001c06180c91c1a10ac70b81271aee03cc05f8995171e06240d18e151b422e4c70484130d9a0c3c0a940f38056020c70880b7019238342158675024e35dc01d8e0b195a1f4c30580b91c2232b4067804f054e03cc7048199123604dc11386d91bfd03ce14c813a819303cc20880c3005600ec70580b7195a1f4c303862f0c16033c02782a707b638541b789951b4209c403b81931fa9030e02f8d4101da03bc0da40b78ada015e018803b00ae002438480830769015e01d8e0b00be350401580571aee03bc3ef8e15001202dc70686f507b611a431b9099110a0edc70b40b78dbe00c205ac3db08d2010631b9099110900ee01d8d050082002202bc0ff213901062e08030807700c402f8d41005600ec656802d00820ec41f48e11019e01943048f53021a03bc078829e8083011c1538f8315720d845dc83890f4e2be201dc047054e0714018c05f0186341405b803b0082015c70583e10061015e02b8da1016a38540cb805f1a8203c40158b550c4e001c0a74041816a38547098e0d016e) (ReplayFast.packedGroup 6 0x3cfc01382070252281417e859108ea1a1c47e86be825b13c4502812907560bf423a820f07220e541c38c19011104a617e85c50b92033c094820f009a0d0c82388688253083c2f9412785f61f8a091c40516c1048657a8d470695046636b8eda822b2dfc5bb410d800227fa084c47b0c9104067608f45182e0b5207fcf4d080903ee1d1830081e700342da40f1898e094c0f5851717a502960f7852f0149030e26680c2806300c427340ef8b9209d202ec0bb00b9039e0738ad480cf15d465a85cd0b9e2a54033825f1ada06a42e4869a81db03ec5b540d78b160782069c3b108f1017605e805c81a3028c21040cf8b92000417240cd8a5e0322065c5cb0fc503266358fbf06160d7c3a940c5979e28c421482fb019203143b58ad6818b14cc0f780c5014a0aa43de8ba714622f3c214879a819327642998b4b05aa161476840a5979e28c4214870116161b04052846b0c9a0ffc19640c5946227642998c6b05aa1c8418540c38b56175c27540b78a5e12b406340b583d60a7415f8222816718842978c6b06160f7c1af87531911029617d82a9129e28c204fc7731ebd024e29784ac81130bf407a823c810f111458f4083991e04c463e407f997213a203ecdb90ab901c6265851880cb0c6c3ec405f80460b7a02cc4f5062d015e0e98e2480a307ac0f38920809f014c6f6404da086040c080404781ae1122022c2f5046e0c64177404183fe001201dc04d071611fc08c40399d6e118a01bc58909c61172018c57f057100be7fe86eb0cce1132016c2090b5a307a015c4330ad63f8a005c6bf147a0026004800b19e208646fe400b843e086c65440099c86330c10e8de4800f02b40d58109005100160158009195a00bc1d8805f1a8200b400580051c160f7470880cf00ca183c33080310ba1001601783b100be35040048cad005a00146d980311c1e00ac5db8bb904ae384470b821d1baa00dc304871d03f634144158045000d00de02f8d41001232b40188e0f06b200bc01683b10c9d00be0178e110076002a017c0311c1e00bc7058009195a00ac143402f80160d7c76d8a891e72002c00487211c2220ac70c800b086238540048cad019e13c402780051b6600c4707807b005e0674704402f868a304428d400980160c1c0048e13005e38440188e0f00be35047058039078e30d2017c7091d6e002c1f28425000a36cc0178d77034221d2017c05f1a82384c70580311c1e0d6401c800b07ca0a9c70b83cd06e61a54317819b15aa3852005c0051b66049c7068d77005e002c2328e13001317ec68287090011002e0188e0f1c1a002c31889f7169100d61748b20801700c47078e0d1aee010405983b106ba105c017805f1a8203bc02a80051b6601ec01582a7176e2ee45d083db02461f540c48e151b4238240948dd5006e00d420086af0016071c0e48dff14de2d045d6829115a20ba459f8345094217947c4850904b61b4201ac2a700fe225c0188bb70069010602f8d4101de00c4707835d082e00ac1538bb70d3e1a8c4fb8ed508020f6c09187d51c2a3684704807f112e00d65f88a6f15a20ba42f281de805f35dc70680311c1e017c6a0802b195a00b401a850d005e02ca01accad1aee38342348e1509ee017c6a0802d0062383c7068417005600d470880cf0d6e019201ac0051b66069470680311c1e0a9c5578e1716920074357898f1fa213d438f402f8d46426476a860f172a2e82003ca9f0da1001600284bb000a06440188e0f00be350401580071c1600e40178041006a0ec41f783e3195a383406580650c161a3a01dc2a70df500d602f8d41000e382c01c802b007636840788035021900ee585802f000e382c0188e0f000a10640c8807b0056011c01d8d0500a2015c656804f071e3f5202bc03b01850146065820c807700bc0188e0f000a10640c8807b00be3504062803b0105011e003805f008e11740ee8408808f00ac42940419c2612e400240358db6024a017c005054e00d40178cad008e010439c8e0c8083001423084690082384a023c3e507de38342308e12805f027c138805f1a82001c70580390062383c0028419005600bc02883b100ca181c02b80471c19015e1d8805f1a820a9c1f184251c26066c00e8d77027e02fa028c0071c16127c0038e0b000a0a9c02886fb1c190146015805f1a8200e404f80650c0e00c470784190726011e0d983991aee011c700855909ea385a01ac09f000e382c01a8cad00a2127c502405180be35040038e0b007200c47078005083200ac1d880650c0e1a744428e0d07c6050201ac0351aee017c6a0805101da03c461e8da080a300d46bb80471c0201446ff827f0ab23862028c0351aee011c7008271000e382c002805f1a8200ac04085591c320a1470481ad06aa38342368e1318d2341470b8b5315820d5a023c2a704ee09cc13c8e091bfe38640408202806b001c705805f1a820014500802f195a144c6828c1b00be350407780311c1e106401583b107ca02d4706402f9daa183404f80071c1600ac1bb4007800e3adc6568e17078a00d2003c0071b4201fc01781a707e200c470780050832017c6a0802b054e013c01680cb00ca181c34e8691104609c405f8429084a3864706835d0e3e14ec200402f800a017c6a0802b1aee3adc656802d0196019430383990069001e02f8d41039a0fc2002c0311c1e)) (q (ReplayFast.packedGroup 6 0x1d627e889080e71d9c00240658b5a0484045806500e600140ff895880e716b44bc85ad0b5229942388149123101960908a81008225ba030c53109f1010e17e831b02ae01940c0818300861faa022c343038100d601a80450b3e16640304045808a03cc01a4061808a00d403984fd0ef21dbc4e38b650f95011602286eb00c201ec32e807500f2027c4e6807715da1d6203bc6d50cba01d403c8add00ed027e3ed84fd006901ee01a84fd0fe101de128875a80c301842c9852f18290186375867b1636199c01a809f0ec101160a380358e6a1f44022803501ea1e0409f806101de0c94050807700f601d40808779060a0b846d58d210cfe05dc3418c8710062b744094101806a04fc03080ef064a02842c8807700f601d403c8b2306121a046d58e311a421c140b98dc9096a39c42f081070b2e072a077c0770ef61ea43b28fb30d021c145af879c80c301dc030849b025a03bc3bd87651f663ebc5ae40ef806a018424d812d020204fc19281250d7203bc03b807500f227841848e5f0b42169467e81e503da1f2c6eb8c890edd040603b807902021d2a096c035027e1ea43ae8795025a1a3433d8b1a825b0a747de872a824b04fc01a812d006a01dc03c81250e9a2cec3bd4125827e018435c807700f204941928761061a368a092c07700f20c241928da280c301e40308125028201d468981731b7a04cc3bd81b70e2104ce01a813f024a01e40998077167504ce03b80790e9a1d2c080875c824b04fc099813b024a12743c44125827e04943e581330276127403b807905c619fc34185ab00f601e43f4852d0a5613140ac85351d163cac30f413b80ee01e43d4879505c619ec34684b5066904ce09f803502761274096c75d02661e52092c4f100c2050409f803500ea01e433a8143029e1fbc092812d0d8d04960bb8173024a05320a7c07700f212742d0878912061e720a6c07700f2054a0a1c4f10cea01840a0813f006a01dc03c814302ee05cc092814d029e176c0a9c75d0f2a397c0f68bc31005053e03c8e2f09e638ca0a6c061028204fc2788675028605d401a832903522ae43db845d02b1050e03a80790d8e13ec681814320ce342a0a1c07500f204ec096c469168e33d2030c141027e00d42c88075206218940b58eb9047e018405c815d091e072c2d5812b0cea1f2c0a1812d029a053c68384fb1a3d053e2ed87a90f2a0c143bc414d9a46349c67c84690a1d050e01a90311bae05dc3774141806a050411f8241017a365a0a0c07700f236a403b80790e3200d436984b31b4d04fe2c885c70b5204fc7a68632827f16a401a859100f601e409f8143029a05d40b981a902b2102422e823b110e05046dd414d806a16a403b807b00f205320a1c0350b5201dc03d8079028605362648da482873c3c7018035027e01ec03c817502e6041c0b581591b7611744438141897e38d209fc5a900f601d403c84c91a1d04ee3ce87ef06121e2209bc6a702b104d634086dc806b00d41c8412d9a1234a427d8d2480c33a3c75d8f2e806b01ec03a80790b9617245a1803515ca018457b403596862a542e485cb205e049401a8243000602f47f84125968601ec03c8be3024a2dcc5f441018e9216944f040ef8ef61d84697879480c33aec07740458f8201140968734808b17243a3880f008a1e4458d867f0d062b7423a8800808b1d1c17e810100ee01ec07a815f008a106c19b80610af62d443c9842d095504063e88101025a04cc398831d0e5e1c2c3a085a7023e1b1431e87ca82672c6c15a8f910cf904b62c882fd0cb61dd2080c65b0b22180439682fb0eee1cea04ac139012902862e58750812b0dc442340858ac21be2028c4cd0a0d012e2a28a2e803706ec4df4015a15616cc565400982b204b4099804b05fa17147858b070b0615fc2d5868908b2153c00485fb118a24cc831906506f2028c5a78785004224fc08082e903c5002602581331e1615fc2d5839f0afa0bf42c880090dee006c103863b01090026004804b02663c2c2bf85ab073e2c1c22c810b05fa165c60b804d014212a409a86bf002a07f40ec80f915ea05c40dd809504ca124c557838d00a225641598ead0cca19c4166811f0f7637ec2328df480a3079c399805106221db209ac04b05fa3c2c2be859111c102860258f0b0b560fdc0ee80a08037171402581331e1615fc2d5839f05fa013437b88471412081c35f834903d6006a099c04b05fa04cc6a6845709ca1a247854133809607d4785857d0d4d012e099804b115904ce6a6813108ae0a047678f0a8263188c2a78ec308b104be0d28798825b353422b4129a15616cc00884dc8013002445540f984162d6c57a8b7c812f13940fa40098c42002452740858d523ce41ea402195ea178a00ac6bf15ea26fa004c0211e1615f42d4858109e20bf423a804d0d120e440fa80f501a202842b7855b0aaa10f407c8097002a0fd435f80091572082c09489e5048e021428b886a8253245429b8912802b17ec76086c3002200545cc8405092103e617e89bf15ea1afc75b80470d86116a050c5c51e1615f423a839103ea0bf434485a90b0203440508027002a0e841038ec10dca034e2ad86be814319d417e80a1086620dc05d843d0922158c1a48a831e5e004407c8f02804313c40968129025a005479f84f1004e00845028f39075a12bc0694129802a) (ReplayFast.packedGroup 6 0x1bf43a18be706863c3c35d802b00ee0e9c343803b07e6153418a40778b5223a439e86bf01be263a03ace0306862f9a027c63d06862f82018c1f5009d001e003803080e73bdc446403189fa00c452a406586920192020c2fd049e1ca2018c00709fa22bc17e85b100820ccc02082fd17ca00c425085b112e61942020c2fd17ca01d4018c031029631940ac4031808200c42b984668063010400684fd000e17b42f488af0a962fac18184fd0062001c4b981bd012215e408585d31262167c15985b50dd6199c51182c28083001c0794031863a0bcc17a85b105aa01dc1264007801a001c2d88861090a16c40b140078b6e001a014c4451e6e2b2c03c858703e10056018807d002e005402080290b5621dc37f40298082005403e80170a5e3c2c1c186ff155e02e4359802880830024241804100fa005c00a852f094a255451d83470eed010600a807d002e14bc2df8be101ee16042bf842700e6139a00ac01500630b6c0ac4015806201fc04c852f00fe00c4052807d002e02544a689df054a2f841048975008200545278a39093a0b1a052c33d06821a242df4095812a00c429789df00fe0a940528be11f9a04741048bd70147140400240998b2614bc4ef80a315150256052852f0062026403f89df0012028c5eb80b30a460ab403e85bf06da15fc220839f09ce3b7c5658094814b00c4297807f13be028c2c98a8a814704747cd80ce813300c42418008806314bc018809900fe01f415782cf0b8a0fa42cd4099907e01fc03e8f93002e0eba04ac83d02b501fe03f80938012258a03fc07f08fe056203fc0b300fa005c355407d80fa15fc06282b880fb01fc29984e900fa097406285650abe10a406686350e02154a03fc53309d201f412e8565051e03144b3407d8a66031434482b880e7029404e4059818a051a024c155001500e631a82d0805301f42af401782b2002e0058151003e00a40058151192a162401c80070b8e164c04981c1159601241a882d9028e42ac076400b802e14bc2b28a3b01c6157c2a285350052171c2c98059073e162400540598a5e005c2b28a3b01c600a402c86c10072171c2c981d500e60e142718a1303ee040c09040738a5e005c5658a3b0146139c2c48f95161d005e014852f11ea016400b8aff06fe05445198fe50ab203a42f585e903620a2c40482b6802f14bc47a802900b2101401c801700e6111424b8b0d090e04c2039c8ad002f14bc01488f50b8e01cc088810f003a2c3c1cf801709cd01ce03f852f012a01cc0bf40959132036c55c84ee80e700a401c852f00b223d4202859b00fe01cc00e809901fa2e6c4228edb02ee2d14134809501da1f0c7a040998a5e00a402c803911ea3b6c039852f005201642cd8099116a025611c800d0c3a0db472d8e631a3a2da416e407f8a5e00a402c801d022901ce003803905b101662a589d7153100e600386348053001c0a3857f0a5e13a401485ad0b520b446988072805315fc64a85ad0a5e23d43b184e900fe139c2d48007028e29945d78777007200a40e882d11eb2147c02c403982ca03ea003c52f06b6048c1be80070b02160c2bf84e900ae2e0c01c877703e20494565816c810f14bc08040398a5e0d6c4564007824600e4297835b06fa164c3a189c7000e1ddc0f88ae3182a04940b681611756041408d80230abe1594271854d040a227a003c007063a164c2978123070a00e43a189c7020e001c1908087055a159407185c7067608240908858810f02fc4c7805d0ab9001e091837f0e86271c79c852f010e00e41be83850b8e164c2f585ed0a963b8c38184a7147606bc3e18121073e1344003845515160252043c087014602c45d784471789021e474855f0aca15342ce403986fe14bc2c48b07010e0d8c2288aa70072040c19f8bc48207040c1bd82d51cce003407641258a5e3cf419e842e820b0df40f8892d15c604146d8816c8093012409041238a5e13bc19184e68243171c3fc4107817202f418f854d17b9040630988c509d903ce0fa851081df28c44cc8bce806b00d415040ed8a52217a072ce5309c2396a06cc2f503aa0baa052c71b1249028609a87e6813f2094476407180e218d2045ca37182101c604585d900a20ec42d484d9001207d40f580710a42027c05680a701761cf419087450ffe02841a785dd0baa1c243d7877d1bc502861d887231bee37e439f83bf194d01c62ec80710c79027e2ec807113b9022e31a85d900a20ec40388a311c06039c235407194ba0c8418e805103d601c40458c110a8a140c786408b8a2a295a038c6cf0cde149a028ca5d011601440a28a5b0b523cac0ac405180e2281c028852f0f5e18d453282d1008225f2038c0710fc2056416d88c280e3164c3d98a2d138e16a43d88a290a6a029451588f900e2268c18e82f501ea2cb40768e4e8117051c045852f0b6e144402b81e5001a04240ea8b830bbe16e2045c8ad0b8e13f44bb887305663acc375866714e23e34353891680f707fc28e826b03d6088203bc5a905aa019203ac4a109462eaa032c7430b020d341a580e500ca01d4152842f00ee17bc24c854b171d01e679b8acb024501d62d68121000a16a403a808b03ea03640ff8a6480ef12845bc407580ca16b42d4858300ea1efc1558a65130a0b9c49b407580ca16b41a585a900ea29944c2851703d625b43bb82611bd9))) (q (q (ReplayFast.packedGroup 6 0x2b8c2e38081010e13243af84450a6208d40298e0309462c2437786e7010216a44258f7880a7012c2d484c90ebe02040e982b90b522b8c4b98b2b01ba28c2025c039016a02c401980a50d4a19ac33b8d4b002e002a01cc54500f618f401c874301161544025831d0b5a30442e38563084e134c048866300e500e62a2807b0ffa0b4c00e807b0c7a022c2a281f50072014c51782950ea9014e01c806517c2014c00581f50a4237b203dc5ad0a8a01ec62382b880f700745cf801f138e0a6c02980a50092197c03d803680bf14c4578403380fa001a017c03303ba02cc01d805f006e027c058849d11e2168c01780a08017002c530407d801601f2018c00b006102de005885e816b002c53240538016014a059c00b042102c60058960814b002c484409f8016294a02fc00b13c5012600588b48077002c5344037801626da014c00b117d007e0058a6680371114003400b828e006c062801b02b208e42d8800b003e0122005c01b02b208e4014809f00360564005823906fe051c01d85b105ea00dc02f8baf164a3e742d7811309fd00de0a382f500360564005823906fe2d2c06b8036813f006c0ac8b190015006e00d84fd115d006e079801b028d01b65928006806700cc35340678922001a02acc65000d010616a8004806b0df42978494806700cc2e682fd055209bc2fd80330b9a0bf41548267210a0352019c0330a7217242e582fd074e0d3c2fd80408067047419780330626000c01a82fd0692097c0338182806b0fec2fc80550b92091428282771f463fc47eb840d00da00d2019c5c90b9a172c12282fd065e0d0c02083411e86130c19882590a0a00cc7fb90031fde2ad42fa8dcb006a10642de407d96e214c403e4049809202da02dc05b0c51026602d8bbc812b016c1b5409180b61072043c05b03bd01f602d877480f7016c6b3407980b60b0203bc05b051101d602d871280e7016c3d2407180b60cda034c05b183d016602d88e080af016c0eb404d80b6163a006c0650562039421281188017056402685b100b2002c063800d1f7e07940848072801b01342d880590016031c11c800d0afe1ba4456400d809a14bc02c800b0b6208e40a3806900ae00340638087046628ec03880d9005300a4456407180b6150a034c2ad0c2d016602c804d828e19b4032801b08ee13f428881e51dee224200dc05b05fa14c43ba8007800e0054026806913e601a40268841003601940318943000e0b3c03d8be113e9014619c8064809b013400380090036120a026c8ad03ba001c4ac89af10ae292c5748a5d00e2005452a401b8122001c026800908fe2594003804d001211fc03a83b100a229ac24e85d9094a016c1598007001222b417e886315d2047c10089b900f20c0c2e585bb025207ac6b881f5089e0aa4298846b179e28c42b8801b052501361d880510bb212940348007115a27b44a1849d108211cc574811f1326056417c847f009a366a03ac069000e27cc004847f14e101a60ac8069000e01f4034807710ae06dc04c8007056616941868075059208040f281fd14fe0b6c061406980ee215c0db8069000e0564839868d057e148404a407790ae06dc034809900ee07b43348adf115a29cc0ee89c280ef215c04c8007013e0acc186820100ed027e03e800680d3292c00388ad10ae06dc03482ff013212743868229019624ba034c0910132176442b832f115a245c04f84a5121e01a4239870d121a238c17c80a503d607d46fd40a5915a245c003847f03d607d4107806500c6329204cc00714ba01c403e80910132215c0038a5d00e222b453f8adb03ba270204cc00714ba01c453840958c820192048c015000f001c0a38a5a805f0794112400794b613f452d800714ba00340178a5b000e295406288ad01ea1e3405b89b8811b016c26a407d802a25da03cc08d1b1901de00a8a7e80eb2fd4403868c80b701d402d85910b2a218203ac59105a90196032807700ea01e40648a0880f3019404881eb108e002403c80750b2228142418095013218045eb807d162a129430985f4813301e4445811f114e2b8444a409580ca024403a8f728123019441f807780ee282a03ec2fd17ae083c205407980ca00540a2407780ee01e403e8091112a01941c885c913450246032801505ce282203ec065002a282417388de80f301dc2e5807500ca164426a86ef05f221fa03bc07700ca00545048d4b0d9e19bc597892900ca00545048d4b0d9e19bc0f482c50a2e01d42e58f730dde0be444d80b515be04f4423407780ca03c400a8a0880eb17542e6806500ea13642fb807d13a601dc47b81ed141a1d3c03c407d941a1734032807d002a049c50481eb108e0ad481a8bef0cca19f4338894d028a02444f385f681230ad447f83110f0d01fe59786651ff6279a03ec0650b9a049c03cc9d5133901de2ea80650b9a1f8a03acbc3141101960328a09141e00ec06388a480cb13f4507404f9bc61cfc653403b800e051a016c02b063a0bd40168e4f00761eb418e82f500560e5a016c02b063a0bd401682bb0bd600ee0328650805b0c743d682f5072d00ae01585910b8e16a4727873d02d2122c387831d1e1e0aec225802d025e0d243a1801501de07d435f402b802a01d4027802b0ffe039c0a28c45087216a400485910b8e1bdc1c3871508a218e2015c00900ea013c2d485910b8e) (ReplayFast.packedGroup 6 0x2423f8003001a3dcc04b82f51e7216ec228800100420a6c1a0802f09120154015402f86fa0e14649816e8043007c0018f73012e03e400f800908fe000c46286be803b2b2c02b81f8802b007c0178015003e000c004847f001a231479c85bb003a01d422887150dee0082017c01f0006002423f800d118a16ec228800b005a08cc0218715009500360018001001a026c00f800d0006000417d802f0dde098c151400d80360032017c01f0006002423f88c50239006e00f800305f6005429882a900be01c4023400d803e000c006800b002a07d400084891bd9003600f8003001211fc4628be11e7200da001c01f001211fc0018bfd1e7e1c24037873f04f6004c05480ab08ba2e8c0174003803e002423f8001000616ac2dd800780ce0032001c01f001211fc2df800305ea001c1a382fb00a600543b481f5113e0a5c00d8068800f01640034003803e0004004847f000600d430f80390231000e00f80530dde000c019801f001211fc0008119005a1c042cd80710aaa07d401886be8067007c004847f0002014c05e8425085200c4285802d00e2019c0fa84890066329a001c01f0002014c37780031dbe016c02e865280b7007c004800308fe016601a861f007310c40274003803e002423f8003000d00c600f820900d216247454003801e007c004847f0e022c2c360859b14f5000600f800908fe0bf400180310b76083c00080bb00722c2c003c007012200d601a805900fe39fa02cc07900b6018466e4035806a01f4039808d19a900d601a8cdb00ca338a000c01f001211fc17e8031041e16ec001800100d601ec02c807f00ca0204671407f9d0e022c6744059803e002423f8003006216ec17e820f0002016203dccdb1cfe021c02c8e7a80d7007c000800908fe0bf4018820f0b76000c035807900fa023402c8cd480f3335c10b821d043e38746f890771c7901ae00f800908fe000c17e8031041e00042dd805b00c201cc66e805983ba187c00380950fea013a003c2330a7a01cc2f84001803e002423f82fd041e000c0ee8007000208cc29e875700c214fa003c01f001e001c17e800908fe1c0402c832d137d001e0078006803b00741194067803e005402ac0a7013d001e001800700d900d604080871cf500c600f80030b7e160422e811105fa1a2401881bb069a0d4c0d48b3d030500c600f82fd17ce00c434589d901e900c600f80030b7e160422e8be7000d000e00f82fd00620d6c3778f73001211fc10782330016007430f8ac705ae000a018c01f00ce01542e682fd00121154755847f0fc607740188ab9030e01ac2b185470a9200d2035c71b15aa013a033c01f002a019a02ac01f00aa002422a82fd06922f42033c01f001211fc37b871500aa16ec2e6845103ba012e03a8020806f012c01b8cc880ab007c004847f17c23ce45f382fd0b9a115410789d900aa00dc02c81dd1f961c0480f89f0806f012c01b8e5a80ab3344664800b009501265f0801e807733146f382191c6d00de03e8e54806737dc0458df2805b005400fc00f003d001e00d8171037a0154003804d1329007e024801f005a00cc01d8037016100ce01980a4809f006c033404d81723c7a01bc07f006d012e025807b011a332a025c08f19a10106007880c805b00b407a4035837601aa016c02d02b100ae0278df9010e37da014c07d011a020a00ec53f011a17c200cc5ab18a23a34266857704561734583804c8017002c0078b070e36001c364806680170124025800b07d20e041ee843f087a3adc007801d0d2e008c2bb802905a202dc85589230272070c4758b8f02f6068c17680b3003100a621e83e9001e00cc38d808908a60274033400b805201dc005402980962c640158b0b0a5e3efc1c28eb7001e00cc0f98acb03a2010410a8217006a2a5c557812b0ab229e453e80288097024c05a8079012602d41bf804a8127024c05080a780f201dc5278015001e2a6c43c8ae91396077446340a1802a027c049c3e90125027e03c80771301023e0438e6280cb0ecc032408d877a0192045c3b900c9021e1df806481030f2c032407d87ae019203dc3c500c9018e031806480f3147403240778a420192039c3c900c901861db806480b70f440324007892e001a029c5c9000d011e009826c8087005402340398376010a018c00f01a100be0078a8c805b003c017402b801e031a00bcd470ed22b3a007c00f011a005c2d4802a802f00e400b8031005a01e2018c2cf0b7e00c405a804b8a2e002a023c02700261fec37b402b81ea0122010c2bd09ae0132007c007009616a400a803915c6014c030805b00e63cac03b807b0746003c03e802b17560bf401081f5157a011c4b9843f0ac603ac2f3808f080e124203ec6350095003e0078743022e1c9203dc737009616a4039807715c601ec21f898f1e1e25cc31a407b80fa01dc0258073010201ec2b185e70c6a00ac2ee407b80ee012c2d48ae30aae01ec78740819752110c31a407d80ee012c02d8aba80ef012c2d484a315c602b405387450c6901ce02585a91e1600e402585a900c22b8c00a807300ee3c3c057807b0ac61bf40fa889e80f72eac5ab40778072012c2d48483088a016c58685e700e615345718baf002a125c03b80c10c6901ce0258a3500e5016e2d485c700b603fa030c04b00c20bec31a407392be012a029c04b0b52)) (q (ReplayFast.packedGroup 4 0x62ea8000800f0014003800d0016004c103875480171c240208ec0800f00b42fd803f03ea14e417f8ab6800b003400280190016012400680050032003c22a8006801f012400a852901460054294800f00922bd46a385671a62081c01d81db002e0072002c049002a22e444781ff000a007c57a8209117a008c6e0801b0051008e45e888f061a008a014c04d052a392a000c0010de50096000897e803f1bf400f402380022272010cfcd003d007600082f080370004339401988fe007a00ac001038100362e2801e801723145fe806c80130004167400387520142000c159001228c400480030002006a004c01f001211fc00e8701003e0034004847f0006005400e8721003207d43a188c5001608cc2dd845100d2142c01087b90d7d007600f8015001200342dd800308fe00745a390ab179a3f0c0118011004a2b2c05c80bb021a3e1458280c30131007600f8003001211fc00688c50b7611440008029008a0d2476f844b0e86043400e80690d7d00a600f801500060024000801f08fe1154014861f1aae013a014c01f118a00640fa84890052206c03b8df7194e021c6fc402980c612f4042802918c100560018001002a00ac00dcac5003500ae51880148043007c004847f1615005600f8003001211fc46280151ee603e404b80d3003e) (ReplayFast.packedGroup 2 0x9005a00048558d350022012437185fe80030124006800100320562000c005000200b408e800303ea1a9c0104003800200b44ba8209040e02f438080270dee000a000c00d000200f4776800a8003001400687090bf6001c77680e106ca00042ae81370049))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29662 : (runProg 6 (evenMask 217) (s29662,get4 s29662 0) p29662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h46 h48 h64 h76 h84 h90 h91 h102 h107 h112 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2360 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2362 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have good : Claims4 f s29662 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4687,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,Z5652,Z943,Z943⟩,⟨(R Z1897 u45 45),(R Z6538 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3337,(R Z7578 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5791 u45 45) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6761,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3596,(R Z7813 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5258 u38 38) u42 42) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1547 u90 90),(R Z6094 u116 116),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2652,(R Z6957 u116 116),Z2652,Z2652⟩,Z3882⟩,⟨⟨(R Z701 u110 110),(R Z5494 u91 91),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1753,(R Z6344 u116 116),Z1753,Z1753⟩,⟨(R u121 Z2956 121),(R Z7225 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4379 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4772 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5676 u107 107) u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1997 7),Z6592,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3386,Z7614,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4983 u14 14) u45 45),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),Z5960,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2441,Z6801,Z2441,Z2441⟩,Z3645⟩,⟨⟨Z514,Z5302,Z514,Z514⟩,⟨Z1589,Z6172,Z1589,Z1589⟩,⟨(R u20 Z2682 20),Z7003,(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z5523 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1792,Z6380,Z1792,Z1792⟩,⟨(R u57 Z3029 57),(R Z7322 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4830 u45 45) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z5711 u38 38) u42 42) u102 102),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2078 u102 102) u112 112),Z6664,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3446,Z7727,Z3446,Z3446⟩⟩,⟨⟨Z334,(R (R (R Z5032 u14 14) u45 45) u117 117),Z334,Z334⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6012,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2472 48),(R Z6837 u116 116),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3756⟩,⟨⟨Z561,(R (R Z5434 u91 91) u107 107),Z561,Z561⟩,⟨Z1637,Z6240,Z1637,Z1637⟩,⟨(R Z2848 u56 56),(R Z7097 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4087 u14 14) u107 107)⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5560 u45 45),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1826,Z6422,Z1826,Z1826⟩,⟨(R Z3120 u128 128),(R Z7444 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R (R Z4523 u38 38) u45 45) u102 102)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z4859 u42 42) u76 76) u107 107),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1115,(R (R Z5741 u38 38) u102 102),Z1115,Z1115⟩,⟨Z2194,Z6734,Z2194,Z2194⟩,⟨Z3531,(R Z7760 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5224 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6052,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6866,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3833⟩,⟨⟨Z638,(R (R (R Z5462 u38 38) u91 91) u102 102),Z638,Z638⟩,⟨(R u65 Z1692 65),Z6298,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7198,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4315 u91 91)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z6468,Z1848,Z1848⟩,⟨(R (R Z3234 u61 61) u64 64),Z7518,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4586 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4706,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5657 u38 38) u102 102),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6550 u28 28),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3352,(R Z7588 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4953 u14 14) u91 91),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u71 Z1161 71),(R Z5823 u45 45),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6782,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3613,Z7827,Z3613,Z3613⟩⟩,⟨⟨Z436,(R (R Z5266 u38 38) u102 102),Z436,Z436⟩,⟨Z1557,Z6104,Z1557,Z1557⟩,⟨(R Z2661 u116 116),Z6968,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z3974 u14 14) u76 76)⟩,⟨⟨Z705,(R Z5502 u91 91),Z705,Z705⟩,⟨(R Z1760 u102 102),Z6352,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2961 121),(R Z7250 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4799 u76 76) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,(R Z5682 u45 45),Z1030,Z1030⟩,⟨(R u71 Z2013 71),Z6610,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3413,Z7627,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z5002 u14 14) u38 38) u42 42) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1223 120),Z5976,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2450 u107 107) u112 112),Z6805,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3658⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5419 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1603,Z6188,Z1603,Z1603⟩,⟨(R (R Z2741 u54 54) u61 61),Z7035,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4046 u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5528 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,(R Z6394 u116 116),Z1814,Z1814⟩,⟨(R u121 Z3045 121),Z7340,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4467⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4840 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R (R Z5716 u38 38) u42 42) u102 102),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6680,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3471,(R Z7737 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z338 7),(R Z5050 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),(R Z6022 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2512 57),(R Z6841 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨(R Z572 u28 28),(R (R Z5439 u91 91) u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1649,(R Z6256 u28 28),Z1649,Z1649⟩,⟨(R u120 Z2858 120),(R Z7133 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4195 u91 91)⟩,⟨⟨(R u1 Z817 1),(R Z5565 u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z6432,Z1830,Z1830⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7455,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4534 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4868 u45 45) u76 76) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1125,(R (R Z5752 u38 38) u102 102),Z1125,Z1125⟩,⟨Z2207,Z6739,Z2207,Z2207⟩,⟨Z3566,(R (R Z7766 u28 28) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z370 71),Z5233,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1487,(R Z6062 u28 28),Z1487,Z1487⟩,⟨(R Z2608 u116 116),(R Z6876 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3858⟩,⟨⟨Z647,(R (R Z5468 u42 42) u91 91),Z647,Z647⟩,⟨(R u65 Z1700 65),Z6308,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2941 57),Z7203,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4326 u38 38) u91 91) u102 102)⟩,⟨⟨(R u20 Z877 20),(R Z5611 u42 42),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1855,Z6484,Z1855,Z1855⟩,⟨(R Z3258 u128 128),(R Z7524 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4716 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z974 20),(R (R Z5662 u38 38) u102 102),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1984 7),(R (R Z6564 u28 28) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3372,(R Z7592 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z287,(R (R Z4960 u14 14) u91 91),Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z5830 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2342 u110 110),Z6788,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3619,(R Z7844 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z484,(R Z5279 u107 107),Z484,Z484⟩,⟨Z1566,Z6124,Z1566,Z1566⟩,⟨Z2665,Z6978,Z2665,Z2665⟩,(R Z3995 u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z5512 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1764 u102 102),(R Z6362 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7258,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4415⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4812 u76 76) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1047,Z5693,Z1047,Z1047⟩,⟨(R u71 Z2021 71),Z6632,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3424,Z7654,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5007 u14 14) u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5990 u28 28),Z1235,Z1235⟩,⟨(R u48 (R u46 Z2455 46) 48),Z6813,(R u48 (R u46 Z2455 46) 48),(R u48 (R u46 Z2455 46) 48)⟩,Z3668⟩,⟨⟨Z547,(R Z5425 u91 91),Z547,Z547⟩,⟨Z1614,Z6200,Z1614,Z1614⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7050,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4067 u14 14)⟩,⟨⟨(R u71 Z751 71),(R (R Z5536 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z6402,Z1818,Z1818⟩,⟨Z3071,Z7412,Z3071,Z3071⟩,(R Z4482 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4848 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2164,(R Z6704 u116 116),Z2164,Z2164⟩,⟨Z3509,(R Z7743 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5212 u42 42) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6036,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2542 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3787⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z5445 u91 91) u107 107),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R Z1657 u128 128),Z6270,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2869,(R Z7156 u116 116),Z2869,Z2869⟩,(R (R Z4210 u38 38) u102 102)⟩,⟨⟨(R u65 Z840 65),Z5586,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R Z6442 u116 116),Z1834,Z1834⟩,⟨(R u126 Z3204 126),(R Z7486 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4547 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4874 u76 76) u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5762 u42 42) u45 45),Z1129,Z1129⟩,⟨(R u48 Z2248 48),(R Z6746 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3572,Z7784,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z392 1),Z5242,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1498,Z6074,Z1498,Z1498⟩,⟨Z2613,(R Z6883 u116 116),Z2613,Z2613⟩,Z3862⟩,⟨⟨Z679,(R (R Z5476 u91 91) u107 107),Z679,Z679⟩,⟨Z1712,Z6318,Z1712,Z1712⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7212,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4350 u91 91)⟩,⟨⟨Z909,(R Z5624 u107 107),Z909,Z909⟩,⟨(R Z1865 u116 116),Z6508,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z3318,Z7541,Z3318,Z3318⟩,(R Z4627 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z982 20),(R Z5670 u42 42),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1992 7),Z6576,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3380,(R Z7596 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4971 u14 14) u45 45),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5837 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2347,Z6794,Z2347,Z2347⟩,Z3635⟩,⟨⟨(R Z491 u90 90),(R Z5287 u45 45),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1581,Z6144,Z1581,Z1581⟩,⟨Z2674,(R Z6990 u116 116),Z2674,Z2674⟩,(R (R Z4010 u42 42) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5517 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,Z6372,Z1787,Z1787⟩,⟨(R u57 Z3019 57),(R Z7285 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4428 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4820 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,Z5701,Z1054,Z1054⟩,⟨Z2030,(R Z6648 u116 116),Z2030,Z2030⟩,⟨Z3437,(R Z7693 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5016 u14 14) u42 42),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),Z6000,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2461 48),(R Z6829 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3696⟩,⟨⟨Z553,(R Z5430 u91 91),Z553,Z553⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6224,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2837,Z7077,Z2837,Z2837⟩,(R (R Z4082 u14 14) u42 42)⟩,⟨⟨(R Z779 u14 14),(R (R Z5543 u42 42) u45 45),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1822,(R Z6412 u28 28),Z1822,Z1822⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7421 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4853 u38 38) u76 76) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R (R (R Z5728 u38 38) u45 45) u102 102) u117 117),Z1108,Z1108⟩,⟨(R Z2185 u110 110),Z6717,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3522,(R Z7751 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z362 71),(R Z5217 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6044,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2560,Z6859,Z2560,Z2560⟩,Z3806⟩,⟨⟨Z629,(R (R (R (R Z5456 u38 38) u45 45) u91 91) u102 102),Z629,Z629⟩,⟨(R u1 Z1666 1),(R Z6288 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2914 120),Z7188,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4231⟩,⟨⟨(R u65 Z849 65),Z5597,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,Z6452,Z1838,Z1838⟩,⟨Z3211,(R Z7499 u116 116),Z3211,Z3211⟩,(R Z4566 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5777 u42 42),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2260 48),Z6753,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3589,Z7799,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z418 65),(R Z5250 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1536 126),Z6082,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2629,Z6916,Z2629,Z2629⟩,Z3868⟩,⟨⟨Z689,(R (R Z5483 u45 45) u91 91),Z689,Z689⟩,⟨Z1740,Z6328,Z1740,Z1740⟩,⟨(R u121 Z2952 121),Z7220,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4367 u91 91)⟩,⟨⟨(R Z915 u90 90),(R Z5639 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1870 u116 116),Z6524,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3322,(R Z7559 u116 116),Z3322,Z3322⟩,(R (R Z4636 u45 45) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5653 u38 38) u42 42) u102 102),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1919 u102 102),(R Z6542 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3339,Z7583,Z3339,Z3339⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4927 u14 14) u42 42),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5792 u45 45) u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6762 u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3609,Z7823,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5260 u38 38) u45 45) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z6096 u116 116),Z1553,Z1553⟩,⟨Z2657,Z6959,Z2657,Z2657⟩,Z3883⟩,⟨⟨(R Z702 u110 110),(R (R Z5495 u91 91) u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1754,Z6346,Z1754,Z1754⟩,⟨(R u121 Z2957 121),Z7227,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4380 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4773 u38 38) u76 76) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5678 u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u71 Z2007 71),(R Z6596 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3388,Z7615,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z318 71),(R Z4985 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),Z5964,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2443,Z6802,Z2443,Z2443⟩,Z3647⟩,⟨⟨Z515,Z5305,Z515,Z515⟩,⟨(R Z1600 u91 91),Z6176,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u20 Z2686 20),Z7008,(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u71 Z739 71),(R Z5524 u45 45),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,Z6384,Z1794,Z1794⟩,⟨(R u57 Z3030 57),Z7334,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4832 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z5712 u38 38) u42 42) u102 102),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2083,(R Z6666 u116 116),Z2083,Z2083⟩,⟨Z3447,(R Z7732 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5034 u14 14) u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6014,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6838,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3762⟩,⟨⟨Z564,(R (R Z5435 u45 45) u91 91),Z564,Z564⟩,⟨Z1638,Z6244,Z1638,Z1638⟩,⟨(R Z2850 u56 56),Z7100,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4092 u14 14) u45 45)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5561 u45 45),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1827,Z6424,Z1827,Z1827⟩,⟨(R Z3121 u116 116),(R Z7449 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R (R Z4524 u38 38) u45 45) u102 102)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4860 u42 42) u45 45) u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1118,(R (R Z5742 u38 38) u102 102),Z1118,Z1118⟩,⟨Z2196,Z6735,Z2196,Z2196⟩,⟨Z3550,(R (R Z7761 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z367 71),(R Z5227 u45 45),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6054,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2596,(R Z6867 u116 116),Z2596,Z2596⟩,Z3835⟩,⟨⟨Z641,(R (R (R Z5463 u38 38) u91 91) u102 102),Z641,Z641⟩,⟨(R u65 Z1694 65),Z6300,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7199,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R Z4318 u91 91)⟩,⟨⟨Z859,(R (R Z5606 u38 38) u102 102),Z859,Z859⟩,⟨Z1849,Z6472,Z1849,Z1849⟩,⟨Z3254,(R Z7520 u116 116),Z3254,Z3254⟩,(R (R Z4590 u45 45) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R (R Z5658 u38 38) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1923 u117 117),(R Z6554 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3353,(R Z7589 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4954 u14 14) u91 91),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1163 71),(R (R Z5824 u45 45) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2334,(R Z6783 u28 28),Z2334,Z2334⟩,⟨Z3614,(R Z7828 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z440,(R (R Z5268 u42 42) u107 107),Z440,Z440⟩,⟨Z1558,Z6112,Z1558,Z1558⟩,⟨(R Z2662 u116 116),Z6973,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z3975 u14 14) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5508 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1761 u102 102),Z6354,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2962 121),(R Z7253 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4390 u45 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4800 u76 76) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R (R Z5683 u45 45) u117 117),Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z6614,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3415,Z7639,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5003 u14 14) u38 38) u102 102) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),Z5980,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2451 u112 112),Z6807,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3661⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5421 u42 42) u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1604 u91 91),Z6192,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7040,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4047 u76 76)⟩,⟨⟨(R u71 Z746 71),Z5531,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1815 u107 107),(R Z6396 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z3046 121),Z7364,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4472 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4841 u45 45) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R (R (R Z5717 u38 38) u45 45) u102 102) u107 107),Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R Z6682 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3472,(R Z7738 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z339 7),(R Z5208 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1364 u28 28),(R Z6024 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2518 57),(R Z6843 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨Z599,(R Z5441 u91 91),Z599,Z599⟩,⟨(R Z1654 u128 128),Z6260,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 Z2859 120),(R (R Z7135 u28 28) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4199⟩,⟨⟨(R u1 Z823 1),Z5572,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z6434,Z1831,Z1831⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7472 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4535 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4870 u76 76) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1126,(R (R (R Z5753 u42 42) u45 45) u107 107),Z1126,Z1126⟩,⟨Z2212,Z6741,Z2212,Z2212⟩,⟨Z3568,(R (R Z7768 u28 28) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z386,(R (R Z5236 u38 38) u102 102),Z386,Z386⟩,⟨Z1495,Z6066,Z1495,Z1495⟩,⟨(R Z2610 u116 116),Z6878,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3859⟩,⟨⟨Z649,(R (R (R Z5469 u42 42) u91 91) u117 117),Z649,Z649⟩,⟨(R u65 Z1701 65),(R Z6310 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2945 57),Z7204,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4330 u42 42) u91 91)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z5613 u42 42) u117 117),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1857,(R Z6488 u116 116),Z1857,Z1857⟩,⟨(R Z3259 u128 128),(R Z7527 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4719 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z976 20),(R Z5666 u42 42),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1986 7),(R Z6566 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3373,(R Z7593 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z294,(R (R (R Z4962 u14 14) u91 91) u117 117),Z294,Z294⟩,⟨(R u71 Z1171 71),(R Z5831 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2344 u110 110),Z6790,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3620,(R Z7846 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5281 u107 107) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1568,Z6128,Z1568,Z1568⟩,⟨Z2668,Z6979,Z2668,Z2668⟩,(R Z3998 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5513 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z6364 u28 28),Z1765,Z1765⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7261,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4418⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4813 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,Z5697,Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z6634,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3425,(R Z7658 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z5008 u14 14) u38 38) u102 102) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5992 u28 28),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u48 (R u46 Z2456 46) 48),Z6815,(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,Z3689⟩,⟨⟨Z548,(R Z5426 u91 91),Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6208,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2816 126),(R Z7051 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4078 u14 14) u38 38) u102 102)⟩,⟨⟨Z754,(R (R Z5537 u38 38) u102 102),Z754,Z754⟩,⟨Z1819,Z6404,Z1819,Z1819⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7413 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4484 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z4849 u38 38) u42 42) u76 76) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R (R Z5723 u38 38) u102 102) u107 107),Z1103,Z1103⟩,⟨Z2171,Z6708,Z2171,Z2171⟩,⟨Z3512,(R (R Z7746 u28 28) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5213 u91 91) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z6038,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u121 Z2547 121),(R Z6847 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801⟩,⟨⟨(R Z625 u45 45),(R (R Z5446 u45 45) u91 91),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1658 u128 128),Z6272,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2877 u117 117),(R Z7165 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4211 u38 38) u102 102)⟩,⟨⟨(R u65 Z843 65),(R (R Z5587 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,(R Z6444 u116 116),Z1835,Z1835⟩,⟨(R u126 Z3206 126),Z7490,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4550 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z4877 u45 45) u76 76),Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R Z5763 u42 42) u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2249 48),Z6749,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3574,Z7791,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z398 1),(R Z5243 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1499,Z6076,Z1499,Z1499⟩,⟨Z2619,Z6903,Z2619,Z2619⟩,Z3863⟩,⟨⟨Z680,(R (R (R Z5477 u91 91) u107 107) u117 117),Z680,Z680⟩,⟨(R (R Z1734 u38 38) u42 42),Z6322,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u121 Z2949 121),(R Z7213 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4356 u91 91) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5626 u45 45),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1867 u116 116),Z6512,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3319,(R Z7544 u116 116),Z3319,Z3319⟩,(R Z4630 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4745 u14 14) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z983 20),(R Z5671 u42 42),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1993 7),Z6580,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3382,Z7601,Z3382,Z3382⟩⟩,⟨⟨(R Z298 u102 102),(R Z4979 u14 14),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1182,Z5856,Z1182,Z1182⟩,⟨Z2401,Z6795,Z2401,Z2401⟩,Z3641⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5288 u45 45) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1582,Z6148,Z1582,Z1582⟩,⟨(R u20 Z2675 20),(R Z6992 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u7 Z723 7),Z5519,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,Z6374,Z1788,Z1788⟩,⟨(R u57 Z3020 57),Z7287,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4825 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R Z5703 u117 117),Z1070,Z1070⟩,⟨(R (R Z2053 u38 38) u56 56),Z6650,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3441,(R (R Z7695 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5019 u14 14) u42 42),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),Z6004,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2463 48),Z6832,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3716⟩,⟨⟨Z555,(R Z5431 u91 91),Z555,Z555⟩,⟨Z1633,(R Z6228 u116 116),Z1633,Z1633⟩,⟨Z2838,(R Z7080 u116 116),Z2838,Z2838⟩,(R (R Z4083 u14 14) u42 42)⟩,⟨⟨Z787,(R (R Z5551 u45 45) u107 107),Z787,Z787⟩,⟨Z1823,Z6416,Z1823,Z1823⟩,⟨Z3107,Z7428,Z3107,Z3107⟩,Z4510⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R (R (R Z5730 u38 38) u45 45) u102 102),Z1112,Z1112⟩,⟨Z2186,Z6719,Z2186,Z2186⟩,⟨Z3527,(R (R Z7752 u28 28) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5218 u91 91) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,Z6046,Z1447,Z1447⟩,⟨Z2576,(R Z6861 u116 116),Z2576,Z2576⟩,Z3823⟩,⟨⟨Z631,(R (R (R Z5458 u38 38) u91 91) u102 102),Z631,Z631⟩,⟨(R u1 Z1668 1),Z6292,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 Z2920 120),Z7189,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5598 u38 38) u42 42) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1842,(R Z6456 u28 28),Z1842,Z1842⟩,⟨Z3231,Z7508,Z3231,Z3231⟩,(R Z4567 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4899 u76 76) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5778 u42 42),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2261 48),(R Z6754 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3591,(R Z7801 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z421 65),Z5253,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),Z6084,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,Z6920,Z2632,Z2632⟩,Z3875⟩,⟨⟨Z690,(R (R (R Z5484 u45 45) u91 91) u117 117),Z690,Z690⟩,⟨Z1741,Z6332,Z1741,Z1741⟩,⟨(R u121 Z2953 121),Z7222,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4371⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5642,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R Z6528 u116 116),Z1871,Z1871⟩,⟨Z3326,Z7561,Z3326,Z3326⟩,(R Z4642 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4694 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5654 u38 38) u102 102) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6544 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3341,Z7585,Z3341,Z3341⟩⟩,⟨⟨Z247,(R (R Z4929 u14 14) u45 45),Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5795 u45 45) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6779,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3610,Z7824,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5262 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,Z6098,Z1554,Z1554⟩,⟨Z2658,(R Z6961 u28 28),Z2658,Z2658⟩,Z3886⟩,⟨⟨(R Z703 u110 110),(R Z5497 u91 91),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1758,Z6348,Z1758,Z1758⟩,⟨(R u121 Z2958 121),(R Z7246 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4382 u42 42)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4776 u45 45) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5679 u107 107),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z6600,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3390,Z7624,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4991 u14 14) u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),Z5968,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6803,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3649⟩,⟨⟨Z518,(R Z5308 u117 117),Z518,Z518⟩,⟨(R Z1601 u91 91),Z6180,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2735,Z7019,Z2735,Z2735⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u71 Z740 71),Z5526,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,Z6386,Z1797,Z1797⟩,⟨(R u57 Z3031 57),Z7337,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4837 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R (R Z5713 u38 38) u42 42) u102 102) u117 117),Z1076,Z1076⟩,⟨(R u121 Z2115 121),(R Z6668 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3469,(R Z7734 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5035 u14 14) u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6016,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2507,(R Z6839 u28 28),Z2507,Z2507⟩,Z3763⟩,⟨⟨(R Z570 u28 28),(R Z5437 u91 91),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1640,Z6248,Z1640,Z1640⟩,⟨(R u120 Z2856 120),Z7104,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4114 u14 14)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5562 u45 45) u117 117),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1828,Z6426,Z1828,Z1828⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7450 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4531 u38 38) u102 102)⟩⟩,⟨⟨⟨Z163,(R (R Z4863 u42 42) u76 76),Z163,Z163⟩,⟨Z1123,(R (R Z5745 u38 38) u102 102),Z1123,Z1123⟩,⟨Z2198,Z6737,Z2198,Z2198⟩,⟨Z3563,(R Z7763 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z368 71),Z5229,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6056,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2605,Z6874,Z2605,Z2605⟩,Z3841⟩,⟨⟨Z644,(R (R (R Z5465 u42 42) u45 45) u91 91),Z644,Z644⟩,⟨(R u65 Z1695 65),Z6302,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7200 u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,(R Z4319 u91 91)⟩,⟨⟨Z864,(R (R Z5607 u38 38) u102 102),Z864,Z864⟩,⟨Z1851,Z6476,Z1851,Z1851⟩,⟨Z3256,Z7521,Z3256,Z3256⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4714 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z971 20),(R (R (R Z5659 u38 38) u102 102) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1977,(R Z6560 u28 28),Z1977,Z1977⟩,⟨Z3355,(R Z7590 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R (R (R Z4955 u14 14) u38 38) u91 91) u102 102),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u71 Z1165 71),(R Z5827 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2336,Z6784,Z2336,Z2336⟩,⟨Z3615,(R Z7830 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5269 u42 42) u45 45),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1560,Z6116,Z1560,Z1560⟩,⟨(R Z2663 u116 116),Z6975,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z3990 u76 76) u91 91)⟩,⟨⟨(R u7 Z710 7),Z5509,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z6356,Z1762,Z1762⟩,⟨(R u121 Z2963 121),(R Z7254 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4392 u45 45)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4804 u76 76) u91 91) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R Z5685 u45 45),Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z6620,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3420,(R Z7641 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),Z5984,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6808 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3663⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5422 u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1605 u91 91),(R Z6194 u28 28),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7043 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4055 u14 14)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5532 u38 38) u42 42) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1816 u107 107),Z6398,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z3055 121),Z7392,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4474 u42 42)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4845 u76 76) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R (R (R Z5719 u38 38) u102 102) u107 107),Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z6684 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3501,(R Z7740 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z340 7),(R Z5209 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),Z6028,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2535 121),(R Z6844 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5443 u38 38) u91 91) u102 102),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1655 u128 128),Z6264,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 Z2860 120),Z7153,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4203⟩,⟨⟨(R u1 Z825 1),Z5576,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1832,Z6436,Z1832,Z1832⟩,⟨(R u126 Z3197 126),(R Z7481 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R Z4538 u38 38) u102 102) u117 117)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4871 u76 76) u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1127,(R (R Z5755 u42 42) u107 107),Z1127,Z1127⟩,⟨Z2242,Z6743,Z2242,Z2242⟩,⟨Z3569,Z7778,Z3569,Z3569⟩⟩,⟨⟨Z387,(R Z5239 u45 45),Z387,Z387⟩,⟨Z1496,Z6068,Z1496,Z1496⟩,⟨Z2611,(R Z6879 u116 116),Z2611,Z2611⟩,Z3860⟩,⟨⟨Z650,(R (R Z5471 u42 42) u91 91),Z650,Z650⟩,⟨(R u65 Z1703 65),(R Z6312 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2946 57),(R Z7205 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u26 Z882 26),(R (R Z5617 u45 45) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1859,Z6492,Z1859,Z1859⟩,⟨(R Z3260 u128 128),(R (R Z7529 u28 28) u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4618 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4730,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z977 20),(R Z5667 u42 42),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1987 7),(R Z6568 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3375,(R Z7594 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z295 u102 102),(R Z4967 u14 14),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1172 71),(R (R Z5833 u45 45) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2345 u110 110),(R Z6791 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3632,(R Z7849 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5284 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1571,(R Z6130 u28 28),Z1571,Z1571⟩,⟨Z2669,(R Z6980 u116 116),Z2669,Z2669⟩,(R Z4002 u76 76)⟩,⟨⟨(R u7 Z719 7),Z5515,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,Z6368,Z1773,Z1773⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7262,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4419⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4814 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1050,(R Z5698 u117 117),Z1050,Z1050⟩,⟨(R u71 Z2023 71),Z6636,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3427,Z7673,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5010 u14 14) u38 38) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5996,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u48 (R u46 Z2458 46) 48),(R Z6816 u116 116),(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,Z3690⟩,⟨⟨Z550,(R (R Z5427 u91 91) u117 117),Z550,Z550⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6212,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2825,Z7069,Z2825,Z2825⟩,(R (R (R Z4079 u14 14) u38 38) u102 102)⟩,⟨⟨Z758,(R (R (R Z5538 u38 38) u102 102) u117 117),Z758,Z758⟩,⟨Z1820,Z6408,Z1820,Z1820⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7418,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4490⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R (R Z5726 u38 38) u45 45) u102 102),Z1105,Z1105⟩,⟨Z2177,(R Z6710 u116 116),Z2177,Z2177⟩,⟨Z3517,(R Z7749 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5214 u45 45) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z6040,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2548 121),Z6856,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩,⟨⟨Z626,(R Z5453 u91 91),Z626,Z626⟩,⟨Z1659,Z6276,Z1659,Z1659⟩,⟨(R u120 Z2907 120),Z7167,(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z4214 u42 42)⟩,⟨⟨(R u65 Z845 65),(R Z5588 u42 42),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,Z6446,Z1836,Z1836⟩,⟨(R u126 Z3208 126),(R Z7491 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4554 u42 42) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4879 u45 45) u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5774 u42 42),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2252,Z6750,Z2252,Z2252⟩,⟨Z3575,(R Z7792 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z405 1),Z5245,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1530 126),Z6078,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2620,Z6905,Z2620,Z2620⟩,Z3864⟩,⟨⟨Z683,(R (R Z5480 u91 91) u107 107),Z683,Z683⟩,⟨(R Z1736 u42 42),Z6324,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2950 121),Z7216,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4362 u91 91)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5627 u45 45),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1868 u116 116),Z6516,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3320,Z7549,Z3320,Z3320⟩,(R Z4632 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4746 u14 14) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z986 20),(R (R Z5672 u45 45) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1995 7),Z6584,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3384,Z7607,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4981 u14 14) u42 42),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1193 20),(R Z5859 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u48 Z2407 48),(R Z6796 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3642⟩,⟨⟨Z493,(R Z5290 u45 45),Z493,Z493⟩,⟨Z1583,Z6160,Z1583,Z1583⟩,⟨(R u20 Z2676 20),(R (R Z6999 u28 28) u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R (R Z4018 u45 45) u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R Z5521 u38 38) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,Z6376,Z1790,Z1790⟩,⟨(R u57 Z3021 57),(R Z7290 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z5708 u38 38) u42 42) u102 102) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 Z2062 120),Z6652,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3443,Z7707,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5020 u14 14) u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6008,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u48 (R u46 Z2467 46) 48),Z6834,(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩,Z3725⟩,⟨⟨Z557,(R (R (R Z5432 u38 38) u91 91) u102 102),Z557,Z557⟩,⟨Z1634,Z6232,Z1634,Z1634⟩,⟨Z2839,(R Z7093 u116 116),Z2839,Z2839⟩,(R (R Z4084 u14 14) u42 42)⟩,⟨⟨Z798,(R Z5553 u107 107),Z798,Z798⟩,⟨Z1824,Z6418,Z1824,Z1824⟩,⟨(R (R Z3118 u116 116) u128 128),Z7431,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R (R Z4518 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z4855 u38 38) u76 76) u102 102) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,(R (R (R Z5731 u38 38) u45 45) u102 102),Z1113,Z1113⟩,⟨(R Z2187 u110 110),Z6720,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3528,(R Z7753 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z364 71),(R Z5221 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,Z6048,Z1461,Z1461⟩,⟨(R (R Z2581 u54 54) u58 58),Z6864,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3824⟩,⟨⟨Z632,(R (R (R Z5459 u38 38) u91 91) u102 102),Z632,Z632⟩,⟨(R u1 Z1672 1),Z6294,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7192 u28 28),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,Z4251⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1845,Z6460,Z1845,Z1845⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7510 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4570 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4922 u14 14) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5788 u42 42),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2266 u42 42),Z6757,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3593,Z7808,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z422 65),Z5256,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),Z6090,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2634,Z6923,Z2634,Z2634⟩,Z3880⟩,⟨⟨Z692,(R (R Z5486 u45 45) u91 91),Z692,Z692⟩,⟨Z1746,Z6334,Z1746,Z1746⟩,⟨(R u121 Z2954 121),Z7223,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4374⟩,⟨⟨Z917,Z5646,Z917,Z917⟩,⟨(R (R Z1893 u38 38) u45 45),Z6532,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z3328,(R Z7566 u116 116),Z3328,Z3328⟩,(R Z4646 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4702,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5655 u38 38) u45 45) u102 102),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6548 u28 28),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3351,(R Z7586 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z268 u14 14),(R Z4931 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1158 71),(R Z5810 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6780,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3611,(R Z7825 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1555,Z6100,Z1555,Z1555⟩,⟨(R Z2660 u116 116),Z6962,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z3973 u14 14) u76 76)⟩,⟨⟨(R Z704 u110 110),(R Z5498 u91 91),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1759 u102 102),Z6350,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2960 121),(R Z7248 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4778 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1027,(R Z5681 u45 45),Z1027,Z1027⟩,⟨(R u71 Z2012 71),Z6602,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3412,(R Z7625 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z320 71),(R Z5001 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,Z5972,Z1222,Z1222⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6804 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3651⟩,⟨⟨Z519,(R Z5418 u91 91),Z519,Z519⟩,⟨(R Z1602 u91 91),Z6184,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7021,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5527,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u107 107),Z6392,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z3034 57),Z7338,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4838 u38 38) u76 76) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R (R Z5715 u38 38) u42 42) u102 102),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z6672,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3470,(R Z7736 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z337 7),(R Z5042 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,Z6020,Z1358,Z1358⟩,⟨(R u57 Z2509 57),(R Z6840 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3764⟩,⟨⟨(R Z571 u28 28),(R Z5438 u91 91),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1643,Z6252,Z1643,Z1643⟩,⟨(R u120 Z2857 120),(R Z7105 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4115 u14 14)⟩,⟨⟨Z811,(R Z5564 u45 45),Z811,Z811⟩,⟨Z1829,Z6428,Z1829,Z1829⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7451 u28 28) u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4532 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4866 u42 42) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1124,(R (R (R Z5748 u38 38) u102 102) u117 117),Z1124,Z1124⟩,⟨Z2204,(R Z6738 u28 28),Z2204,Z2204⟩,⟨Z3564,(R (R Z7764 u28 28) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z369 71),(R Z5231 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1485,Z6060,Z1485,Z1485⟩,⟨(R Z2607 u116 116),Z6875,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3854⟩,⟨⟨Z646,(R (R Z5467 u42 42) u91 91),Z646,Z646⟩,⟨(R u65 Z1698 65),Z6304,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2939 57),Z7202,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4322 u91 91)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z5608 u42 42) u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1853,Z6480,Z1853,Z1853⟩,⟨Z3257,(R Z7522 u28 28),Z3257,Z3257⟩,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4715 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z973 20),(R (R Z5661 u38 38) u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1981 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3359,(R Z7591 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z284,(R (R (R Z4956 u14 14) u42 42) u91 91),Z284,Z284⟩,⟨(R u71 Z1167 71),(R (R Z5828 u45 45) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2339,Z6786,Z2339,Z2339⟩,⟨Z3616,Z7831,Z3616,Z3616⟩⟩,⟨⟨Z473,(R (R Z5277 u45 45) u107 107),Z473,Z473⟩,⟨Z1564,Z6120,Z1564,Z1564⟩,⟨(R Z2664 u116 116),Z6976,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z3994 u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z5511 u42 42),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u102 102),Z6360,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2964 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4402⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4809 u76 76) u91 91) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z5686 u45 45),Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z6622 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3422,Z7653,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5006 u14 14) u38 38) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),Z5988,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2453 u107 107),Z6811,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3665⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5423 u45 45) u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1606,(R Z6196 u28 28),Z1606,Z1606⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7048,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z4063 u14 14) u91 91)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5534 u38 38) u45 45) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),Z6400,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7407,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4847 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5720 u38 38) u102 102) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2131 u107 107),Z6688,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3503,(R Z7741 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z341 7),(R Z5210 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6030,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2541 121),(R Z6845 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5444 u42 42) u91 91),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R Z1656 u128 128),Z6268,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2868,Z7155,Z2868,Z2868⟩,Z4206⟩,⟨⟨(R u1 Z827 1),Z5580,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1833,Z6440,Z1833,Z1833⟩,⟨(R u126 Z3199 126),Z7483,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R Z4539 u38 38) u102 102) u117 117)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1128,(R (R Z5759 u42 42) u107 107),Z1128,Z1128⟩,⟨(R u48 Z2247 48),Z6745,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3570,Z7779,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z389 1),Z5241,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1497,Z6070,Z1497,Z1497⟩,⟨(R Z2612 u116 116),(R Z6881 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3861⟩,⟨⟨Z651,(R (R (R Z5473 u45 45) u91 91) u107 107),Z651,Z651⟩,⟨(R u65 Z1704 65),Z6316,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2947 57),Z7211,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4347 u91 91)⟩,⟨⟨Z897,(R Z5619 u107 107),Z897,Z897⟩,⟨Z1862,Z6500,Z1862,Z1862⟩,⟨(R Z3261 u128 128),(R Z7530 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R Z4619 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4736 u14 14) u76 76) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z980 20),(R (R Z5668 u42 42) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1990 7),Z6572,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3376,(R (R Z7595 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4968 u14 14) u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z5834 u45 45) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2346 u110 110),Z6793,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3633,(R Z7852 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5286 u45 45),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1574,Z6136,Z1574,Z1574⟩,⟨(R u20 Z2670 20),Z6988,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R (R (R Z4006 u38 38) u76 76) u102 102)⟩,⟨⟨(R u7 Z720 7),Z5516,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1779,Z6370,Z1779,Z1779⟩,⟨Z3018,(R Z7276 u116 116),Z3018,Z3018⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4818 u45 45) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,Z5700,Z1051,Z1051⟩,⟨Z2024,Z6644,Z2024,Z2024⟩,⟨Z3430,(R Z7688 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5011 u14 14) u38 38) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z5998,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2459 48),Z6818,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3691⟩,⟨⟨Z551,(R Z5429 u91 91),Z551,Z551⟩,⟨(R (R Z1631 u28 28) u64 64),Z6216,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2836,(R Z7072 u28 28),Z2836,Z2836⟩,(R (R (R Z4080 u14 14) u38 38) u102 102)⟩,⟨⟨(R u48 Z777 48),(R (R Z5540 u38 38) u102 102),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1821,(R Z6410 u28 28),Z1821,Z1821⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7420,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4494⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z4851 u38 38) u45 45) u76 76) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R (R (R Z5727 u38 38) u45 45) u102 102),Z1106,Z1106⟩,⟨(R Z2183 u110 110),(R Z6712 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3519,(R Z7750 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z361 71),(R Z5216 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z6042,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2556 u117 117),Z6858,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3805⟩,⟨⟨Z628,(R (R (R (R Z5454 u38 38) u42 42) u91 91) u102 102),Z628,Z628⟩,⟨(R u1 Z1663 1),Z6284,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2908 120),(R Z7170 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4224 u45 45)⟩,⟨⟨(R u65 Z847 65),(R Z5589 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,Z6448,Z1837,Z1837⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7496,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩,(R (R Z4558 u42 42) u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4882 u45 45) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5775 u42 42) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2259 48),Z6751,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3579,Z7798,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5247 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),Z6080,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2623,Z6906,Z2623,Z2623⟩,Z3866⟩,⟨⟨Z686,(R (R Z5482 u45 45) u91 91),Z686,Z686⟩,⟨(R (R Z1738 u38 38) u42 42),Z6326,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u121 Z2951 121),(R Z7217 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4366 u91 91)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5631 u45 45),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1869 u116 116),Z6518,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z3321,(R Z7550 u116 116),Z3321,Z3321⟩,(R (R Z4633 u45 45) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4769 u76 76) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z989 20),(R Z5674 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1996 7),Z6588,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3385,Z7613,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4982 u14 14) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1194 20),Z5956,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2427 u45 45),Z6799,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3644⟩,⟨⟨Z503,Z5301,Z503,Z503⟩,⟨Z1588,Z6168,Z1588,Z1588⟩,⟨(R u20 Z2681 20),Z7002,(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5522 u42 42),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1791,Z6378,Z1791,Z1791⟩,⟨(R u57 Z3022 57),(R Z7310 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4828 u42 42) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),(R (R (R (R Z5709 u38 38) u42 42) u45 45) u102 102),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u120 Z2075 120),Z6656,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3445,(R Z7725 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5027 u14 14) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6010,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 (R u46 Z2469 46) 48),Z6836,(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,Z3754⟩,⟨⟨Z559,(R (R Z5433 u42 42) u91 91),Z559,Z559⟩,⟨Z1635,Z6236,Z1635,Z1635⟩,⟨Z2842,Z7096,Z2842,Z2842⟩,(R (R Z4086 u14 14) u107 107)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5558 u107 107),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1825,Z6420,Z1825,Z1825⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7442 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R (R Z4522 u38 38) u45 45) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4857 u38 38) u76 76) u102 102),Z141,Z141⟩,⟨Z1114,(R (R Z5738 u38 38) u102 102),Z1114,Z1114⟩,⟨(R Z2188 u110 110),Z6733,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3530,(R Z7759 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z365 71),Z5223,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6050,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6865,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3830⟩,⟨⟨Z635,(R (R (R (R Z5460 u38 38) u91 91) u102 102) u117 117),Z635,Z635⟩,⟨(R u65 Z1689 65),Z6296,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7197,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4314 u91 91)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,Z6464,Z1846,Z1846⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7512 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4582 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4925 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5790 u45 45) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2282,Z6759,Z2282,Z2282⟩,⟨Z3594,(R Z7810 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z424 65),Z5257,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),Z6092,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2635,Z6955,Z2635,Z2635⟩,Z3881⟩,⟨⟨(R Z700 u110 110),(R (R Z5487 u45 45) u91 91),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1752,Z6340,Z1752,Z1752⟩,⟨(R u121 Z2955 121),Z7224,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4378 u38 38) u102 102)⟩,⟨⟨(R u20 Z926 20),(R Z5648 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z6536 u28 28),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨Z3333,(R Z7568 u28 28),Z3333,Z3333⟩,(R Z4648 u45 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29662 ok29662)
