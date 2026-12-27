import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s36541 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 1564831) (lf 1116987276057215004) (lf 1564831) (lf 1564831)) (node (lf 96114251527134608588390430) (lf 8412697198885266473044) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510329936) (lf 828752501322055700) (lf 6510329936) (lf 6510329936))) (node (node (lf 9740205138888510980100) (lf 918833285130780683) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 8855419034664868462636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276495052932) (lf 1103490769752735756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2040037) (lf 828755800930730020) (lf 2040037) (lf 2040037))) (node (node (lf 5435957257) (lf 1008918475777507404) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 1116998272918487094) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 6493884492663606050824) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 8781587036667273412678) (lf 974899) (lf 974899))) (node (node (lf 10256632915856606773254) (lf 8043555118842196099096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 1117004870659440704) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734747664404) (lf 7453367386077380771848) (lf 46734747664404) (lf 46734747664404)) (lf 3293449))) (node (node (node (lf 1597573) (lf 100064618266635) (lf 1597573) (lf 1597573)) (node (lf 15101075613) (lf 85770363273244) (lf 15101075613) (lf 15101075613)) (node (lf 4362584112) (lf 136353669955668) (lf 4362584112) (lf 4362584112)) (node (lf 1876195) (lf 7231979442191768993812) (lf 1876195) (lf 1876195))) (node (node (lf 42334217707533) (lf 1008906378532012043) (lf 42334217707533) (lf 42334217707533)) (node (lf 1368201) (lf 7822284277342989189172) (lf 1368201) (lf 1368201)) (node (lf 40136939708425) (lf 1103475377529241626) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857051963562) (lf 936849888703545382) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3422740499) (lf 136353669611527) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 8412724203990356328502) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 7453151213295266594824) (lf 16040714439) (lf 16040714439)) (lf 2040053)) (node (node (lf 10268876937) (lf 1116992773347000344) (lf 10268876937) (lf 10268876937)) (node (lf 135802505322647) (lf 1117018064799170624) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005383) (lf 7231790286609372577804) (lf 14967005383) (lf 14967005383)) (lf 3293461))) (node (node (node (lf 4630585349) (lf 136349643497496) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 1117019161894895644) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 136354475262048) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 7305658333195195957270) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7526974222789667537028) (lf 136351924568075) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816082665643) (lf 8043735278220454035508) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980291) (lf 1103492970520854566) (lf 13758980291) (lf 13758980291)) (node (lf 110621361578709332299202606) (lf 936849889374634032) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801155093) (lf 1080987064931844192) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460909) (lf 1026922976333332538) (lf 12953460909) (lf 12953460909)) (node (lf 101553310987325458780586000) (lf 828752500516749320) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249018041)) (node (node (lf 120407194837147) (lf 136349642981400) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297241) (lf 136353669611592) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 8191048000041778364428) (lf 1794139) (lf 1794139)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 136349911965724) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 1116998272247398444) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 134702523547656) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 6272631660065350516762) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695889) (lf 123154362794056) (lf 1695889) (lf 1695889)) (node (lf 24741830492172) (lf 1117018063993864244) (lf 24741830492172) (lf 24741830492172)) (node (lf 130306155323595) (lf 1103490773108179006) (lf 130306155323595) (lf 130306155323595)) (node (lf 17248952559) (lf 999907981276201030) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516339626117) (lf 136354878021734) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 1117015865373229114) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653840) (lf 7305703361494888349704) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 17248821441)) (node (node (lf 15944663597068) (lf 1117012564556595224) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911276699) (lf 8043735291414593568844) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 936849886958714892) (lf 1826911) (lf 1826911)) (lf 3309887)))) (node (node (node (node (lf 548871) (lf 3244383) (lf 548871) (lf 548871)) (node (lf 14966579355) (lf 8486313007608072929308) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 981901275455766612) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843423) (lf 828753600833699860) (lf 1843423) (lf 1843423))) (node (node (lf 10268778629) (lf 1080962874132037643) (lf 10268778629) (lf 10268778629)) (node (lf 11745419427) (lf 1117019162968637484) (lf 11745419427) (lf 11745419427)) (node (lf 56629748359235) (lf 1103472078591655956) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040960203) (lf 909828290805055524) (lf 16040960203) (lf 16040960203))) (node (node (lf 11879456909) (lf 1026932871938015243) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 1080963973643829302) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 7305541231908302716936) (lf 7449731147) (lf 7449731147)) (lf 64877763379250)) (node (node (lf 6715326495144419672198) (lf 7527082313574408159256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098977826827436180) (lf 8855392024062220468288) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 117112149942421) (lf 8191246156226359771144) (lf 117112149942421) (lf 117112149942421)) (lf 3244301))) (node (node (node (lf 1597575) (lf 16644136967) (lf 1597575) (lf 1597575)) (node (lf 864778000343957648) (lf 8486457122796149047324) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 106115691389105) (lf 8855464095949909688410) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 7674728321559367811092) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 136351656099851) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515685) (lf 1116998272784269364) (lf 1515685) (lf 1515685)) (node (lf 43985364631560) (lf 1103478676735262756) (lf 43985364631560) (lf 43985364631560)) (node (lf 1941677) (lf 7305793449980110340134) (lf 1941677) (lf 1941677))) (node (node (lf 12013707411) (lf 116556688949259) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446959) (lf 1117019163639726134) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412365) (lf 6051207670890045292552) (lf 53331750412365) (lf 53331750412365)) (lf 2023543)) (node (node (lf 1253513) (lf 1116994972370288664) (lf 1253513) (lf 1253513)) (node (lf 9076626847213796245654) (lf 1035933475868033088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577519767) (lf 8191020978444014092300) (lf 16577519767) (lf 16577519767)) (lf 3277079))) (node (node (node (lf 2483200005) (lf 819740903416971292) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 8264952087519248678956) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 1080989263351119972) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 7674638250666331865110) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 139275) (lf 981890277923356683) (lf 139275) (lf 139275)) (node (lf 12550774955) (lf 8855392017465150701620) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 1103489672657010736) (lf 14698504387) (lf 14698504387)) (node (lf 132507192058031) (lf 7674728336952530599984) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83418980732527781374738436) (lf 136354475368544) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607917) (lf 7822338323837052616762) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573325) (lf 7674584199774221926408) (lf 123709085573325) (lf 123709085573325)) (lf 2007277)) (node (node (lf 120407194820755) (lf 8412634115505134338072) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622745) (lf 119855223881800) (lf 12416622745) (lf 12416622745)) (node (lf 51683154083866) (lf 7453232280287582666764) (lf 51683154083866) (lf 51683154083866)) (lf 3326247))) (node (node (node (lf 188423) (lf 94562832187399) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 1026915279751938092) (lf 15369347237) (lf 15369347237)) (node (lf 55531042021381) (lf 1103492968507588616) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941383) (lf 828753601236353050) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302663) (lf 125353654517832) (lf 1302663) (lf 1302663)) (node (lf 130303739125901) (lf 1117024661063729204) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 1103503967650562116) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419363505) (lf 7305793463174249873470) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6641530511650192507012) (lf 131949851967499) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550856883) (lf 1035930177333149754) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 882806691161735176) (lf 14698586323) (lf 14698586323)) (lf 3195139)) (node (node (lf 86322065875085) (lf 8855446045267516456984) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155454618) (lf 8412697194487219961932) (lf 104466155454618) (lf 104466155454618)) (node (lf 12913153249393756454942) (lf 7305793435686459179020) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (node (lf 12953313437) (lf 8043600157037493141532) (lf 12953313437) (lf 12953313437)) (node (lf 105015911309471) (lf 1117015867118059604) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843409) (lf 7305703368091958116372) (lf 1843409) (lf 1843409))) (node (node (lf 221195) (lf 98964502642699) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 8043600170231632674868) (lf 15503646887) (lf 15503646887)) (node (lf 12027736542807803314182) (lf 1103490770289606676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040878283) (lf 7674728330355460833316) (lf 16040878283) (lf 16040878283))) (node (node (lf 14026940553) (lf 136353132675083) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 1117004869988352054) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 5534689829625983565832) (lf 14027448523) (lf 14027448523)) (lf 2007219)) (node (node (lf 1677885448) (lf 8486313005409049673752) (lf 1677885448) (lf 1677885448)) (node (lf 105015777091763) (lf 8412697187890150195264) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728711) (lf 5534689831825006821388) (lf 1728711) (lf 1728711)) (lf 3162383))) (node (node (node (lf 1335443) (lf 83571943997464) (lf 1335443) (lf 1335443)) (node (lf 1008911880251703440) (lf 8265123215508996046876) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 17248559295) (lf 1117024663613866074) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 8191246162823429537812) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 102263910105146) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515657) (lf 1026919677798449204) (lf 1515657) (lf 1515657)) (node (lf 50032947060803) (lf 1103492970386636836) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676941) (lf 891813892698193962) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 1035947767908483083) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 864793387868880954) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395977) (lf 7010438362724686807048) (lf 53331750395977) (lf 53331750395977)) (lf 2040055)) (node (node (lf 50031738740763) (lf 8855301930079440338968) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 1026932871938015304) (lf 12416639157) (lf 12416639157)) (node (lf 1745049) (lf 7453160222693544607756) (lf 1745049) (lf 1745049)) (lf 3244315))) (node (node (node (lf 10000343173) (lf 918820090991050763) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 1116992774689177644) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 136355549003888) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 936849887629803542) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385055) (lf 1080969471201902603) (lf 385055) (lf 385055)) (node (lf 6862972516324592599178) (lf 8486484157588052852788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 1103512762401538096) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 936853188446388286) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 1080989262411497483) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607889) (lf 8855392020763685584954) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085556881) (lf 7453232278088559411208) (lf 123709085556881) (lf 123709085556881)) (lf 69826908110910)) (node (node (lf 8043492070650799079562) (lf 8412670144302153367576) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9150449853405433594008) (lf 1035953265466703944) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122610245066907) (lf 8191120057635816423436) (lf 122610245066907) (lf 122610245066907)) (lf 3309867))) (node (node (node (lf 1237127) (lf 1035922479140667403) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 94566456295468) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 1103463281961631756) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 891813891624452122) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 131950455947336) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 8412553067204515938358) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062963875027697860) (lf 1103503967784779846) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057660081) (lf 7674755366246876266558) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957683957892) (lf 8043483061248158040088) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 918839882200711232) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 999900281473581064) (lf 1728707) (lf 1728707)) (lf 3260675)) (node (node (lf 2080595991) (lf 8855464059666025971736) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 8855446073854818779212) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 8781559983183671934988) (lf 123710025195727) (lf 123710025195727)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 12953297049) (lf 8265006121918684200988) (lf 12953297049) (lf 12953297049)) (node (lf 864796144299262110) (lf 1117019165652992084) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 891813891221798932) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 954863185889493046) (lf 1269899) (lf 1269899)) (node (lf 1368229) (lf 8043618184630142189620) (lf 1368229) (lf 1368229)) (node (lf 15503777987) (lf 134702523662358) (lf 15503777987) (lf 15503777987)) (node (lf 130857723248842) (lf 855785095410728998) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1204243) (lf 1008922874092453972) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 954863185017077814) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 828743704423596040) (lf 13893198023) (lf 13893198023)) (lf 1859795)) (node (node (lf 12416393367) (lf 819738699897421848) (lf 12416393367) (lf 12416393367)) (node (lf 135802505339063) (lf 8412724209487914467392) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826967) (lf 6272559594774731063308) (lf 1826967) (lf 1826967)) (lf 3293455))) (node (node (node (lf 1089541) (lf 981868290979348504) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 1117015863359963164) (lf 2885984291) (lf 2885984291)) (node (lf 17248559281) (lf 1026943868799320160) (lf 17248559281) (lf 17248559281)) (node (lf 6778552356) (lf 7305604289999667413014) (lf 6778552356) (lf 6778552356))) (node (node (lf 112710479093893) (lf 1008908580441292858) (lf 112710479093893) (lf 112710479093893)) (node (lf 32438613270563) (lf 98964502806580) (lf 32438613270563) (lf 32438613270563)) (node (lf 12175256455500754599946) (lf 1103478676869480486) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826572574823) (lf 7305793452179133595690) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 119855223881739) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 8486367067296275890234) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 8191029983444245594120) (lf 62128917192777) (lf 62128917192777)) (lf 2023607)) (node (node (lf 85232590957988797898440714) (lf 1008889885857742872) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115288719513) (lf 112158642372680) (lf 106115288719513) (lf 106115288719513)) (node (lf 16711950549) (lf 828747003226963980) (lf 16711950549) (lf 16711950549)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 1026906483658555403) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 864785691287486508) (lf 11611185315) (lf 11611185315)) (node (lf 1613893) (lf 1103472077786349576) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 7674728322658879438870) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187979) (lf 112159514787912) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 8486511179185817124916) (lf 24741897609229) (lf 24741897609229)) (node (lf 43985633099788) (lf 134703731900490) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129789599792) (lf 999906881764573252) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 117108525703317) (lf 1080990363466727526) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 8855419042361449857082) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 7305676339897124077576) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249018081)) (node (node (lf 1286173) (lf 954846692342661144) (lf 1286173) (lf 1286173)) (node (lf 34088820293658) (lf 136354877718600) (lf 34088820293658) (lf 34088820293658)) (node (lf 122060489244826) (lf 855785093665898508) (lf 122060489244826) (lf 122060489244826)) (lf 3309873))) (node (node (node (lf 40133852209157) (lf 94566456066059) (lf 40133852209157) (lf 40133852209157)) (node (lf 8412526040113556504708) (lf 954857687458938924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 1103473177566429196) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974503) (lf 7305793443383040573466) (lf 1974503) (lf 1974503))) (node (node (lf 1140957193) (lf 9060728904) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693858444) (lf 7822284278442500816950) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062963875027648652) (lf 5534653800828964536328) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303419117745) (lf 8191291225207982391364) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 30238650343447) (lf 8855139800492854706200) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557179412) (lf 136352327336000) (lf 3557179412) (lf 3557179412)) (node (lf 1744981) (lf 7674701293364533772296) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 6375596055) (lf 1117024659184680984) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956079) (lf 1117019165116121164) (lf 69823350956079) (lf 69823350956079)) (node (lf 1008928926708908190) (lf 6051225691885624573972) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 1826975) (lf 810733699665920028) (lf 1826975) (lf 1826975)) (node (lf 96114251522628260181950494) (lf 8486484175180238897236) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 794704) (lf 7010501419716539875348) (lf 794704) (lf 794704))) (node (node (lf 9740205143286557491204) (lf 918833289358835764) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 1117012565898772524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 1103492968776024076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040049) (lf 855785095276511268) (lf 2040049) (lf 2040049))) (node (node (lf 5436219409) (lf 1008918473160097803) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 954863182198407222) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 828739306377019400) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 8191291228506517274698) (lf 811091) (lf 811091))) (node (node (lf 12282175639) (lf 1116987275788779544) (lf 12282175639) (lf 12282175639)) (node (lf 101716973625493) (lf 8265096213702441074752) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704810516) (lf 7674728314962298044424) (lf 5704810516) (lf 5704810516)) (lf 3326217))) (node (node (node (lf 1138823) (lf 9060286475) (lf 1138823) (lf 1138823)) (node (lf 12953264273) (lf 1117004868243521564) (lf 12953264273) (lf 12953264273)) (node (lf 532542) (lf 8412724223781565628506) (lf 532542) (lf 532542)) (node (lf 15369789635) (lf 7305766418486741418004) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217674757) (lf 1080963975187660854) (lf 42334217674757) (lf 42334217674757)) (node (lf 12416589989) (lf 8043645206227906461748) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 1103489671180615706) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974509) (lf 999900283486847014) (lf 1974509) (lf 1974509))) (node (node (lf 5570224147) (lf 136353670029396) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 1117015865104793654) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 7674512142180183867400) (lf 16040845519) (lf 16040845519)) (lf 2007269)) (node (node (lf 1253525) (lf 837753098406936600) (lf 1253525) (lf 1253525)) (node (lf 7010591510958326464662) (lf 1026926276613275712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14161600663) (lf 7305577262904345001996) (lf 14161600663) (lf 14161600663)) (lf 3162391))) (node (node (node (lf 1409392645) (lf 136349643530264) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 1117024659453116444) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 1117019166726733924) (lf 5033746499) (lf 5033746499)) (node (lf 15906676933) (lf 7674593214670058078230) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 136351925231674) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745468587) (lf 8265096207105371308084) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 1103496269055787046) (lf 14698520779) (lf 14698520779)) (node (lf 16175194343) (lf 7231979457584931782704) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004465157) (lf 1080987063388209163) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686289) (lf 1080966172667084858) (lf 11879686289) (lf 11879686289)) (node (lf 101553901283135817486237712) (lf 7231862342004387381256) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2039993)) (node (node (lf 102814874558611) (lf 83571340017688) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526453) (lf 116556688949320) (lf 12953526453) (lf 12953526453)) (node (lf 52232909905947) (lf 8781343810401557757964) (lf 52232909905947) (lf 52232909905947)) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 85770362912779) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436579) (lf 918828887084433452) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 1103486371437723656) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 6493992588950267789338) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302667) (lf 123154631229512) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 1026919679543509044) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1103496270666399806) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194321) (lf 1071965575314260038) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108525670533) (lf 126452293746699) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550840499) (lf 1117018064396517434) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 7453277314084833198088) (lf 1728595) (lf 1728595)) (lf 1157561459784024256)) (node (node (lf 1946320908) (lf 981868290106933272) (lf 1946320908) (lf 1946320908)) (node (lf 105015911211163) (lf 8855392030659290234956) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 1071957875780075532) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3277151) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 8855247889082935050268) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372719) (lf 8412724220483030745172) (lf 106115691372719) (lf 106115691372719)) (node (lf 141302345490641) (lf 7305658332095684329492) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 684626317392527492) (lf 136351521865735) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282290339) (lf 1117024660526858284) (lf 12282290339) (lf 12282290339)) (node (lf 56630151028807) (lf 1103478675661520916) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040960171) (lf 936849888569327652) (lf 16040960171) (lf 16040960171))) (node (node (lf 14026940557) (lf 1035940071326973963) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 136351656247350) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 7453115184498247565320) (lf 6375989319) (lf 6375989319)) (lf 2023669)) (node (node (lf 1253401) (lf 7822230218754297856024) (lf 1253401) (lf 1253401)) (node (lf 1098979476296204436) (lf 1117009268706017344) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14295802005) (lf 8781541966586139164680) (lf 14295802005) (lf 14295802005)) (lf 3260685))) (node (node (node (lf 1204363) (lf 16644104203) (lf 1204363) (lf 1204363)) (node (lf 1008893188419813520) (lf 8855392004271011168284) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 12953575609) (lf 1117018066544001114) (lf 12953575609) (lf 12953575609)) (node (lf 15504007331) (lf 8191237155624174780436) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 136351656796214) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351817) (lf 918833285130944564) (lf 1351817) (lf 1351817)) (node (lf 43985364615176) (lf 134702523777060) (lf 43985364615176) (lf 43985364615176)) (node (lf 16175177957) (lf 7674728331454972461094) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 1008926169741606923) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605713) (lf 1035927978309894198) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 6124994647185017716744) (lf 53331750412361) (lf 53331750412361)) (lf 8523800679)) (node (node (lf 1515673) (lf 864774696171208728) (lf 1515673) (lf 1515673)) (node (lf 9076653869361651826838) (lf 1117024661869035584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568218308758) (lf 8781316788803793485836) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293463))) (node (node (node (lf 4630683653) (lf 837755296490422283) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 1116991675177533484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 136354743697508) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 855785094336987158) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 981890281211904064) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 1117009267900710964) (lf 102816082649251) (lf 102816082649251)) (node (lf 8043708269824413548682) (lf 1103490772168654896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 7674737344151785357360) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840614172431630340) (lf 123153758814219) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132503030833297) (lf 8855355991966666555450) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595533) (lf 828753600028393480) (lf 132505178595533) (lf 132505178595533)) (lf 17181868268)) (node (node (lf 120409073901723) (lf 8855355973274968883224) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 1026943867054456904) (lf 16711622837) (lf 16711622837)) (node (lf 51683154018330) (lf 828755799320117260) (lf 51683154018330) (lf 51683154018330)) (lf 3162411))) (node (node (node (lf 319495) (lf 918828887084204043) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 1035922479140896812) (lf 12148056197) (lf 12148056197)) (node (lf 97926090784102505085681668) (lf 1103496267042521096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 828755800259641370) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433735) (lf 126452897726536) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 136351522471988) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1103512763743715396) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 7674728344649111994430) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822122132367603810436) (lf 16644104318) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388643) (lf 1117024661466382394) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 891813890416492552) (lf 14295916739) (lf 14295916739)) (lf 3219847)) (node (node (lf 10537312397) (lf 1117015863091527704) (lf 10537312397) (lf 10537312397)) (node (lf 104466155389082) (lf 8855419052257054507084) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913288357932668928030) (lf 7674728317161321299980) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 15100797085) (lf 1116992773615435804) (lf 15100797085) (lf 15100797085)) (node (lf 7084410014100092207262) (lf 1008922873220038740) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2105569) (lf 7674638249566820237332) (lf 2105569) (lf 2105569))) (node (node (lf 352267) (lf 837769590141796363) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 8264961099116549947444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736546106405347334) (lf 1103496267847827476) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040878251) (lf 7674737337554715590692) (lf 16040878251) (lf 16040878251))) (node (node (lf 1450129) (lf 136353133191244) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 8265096208204882935862) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 6051198663690790535176) (lf 14027448519) (lf 14027448519)) (lf 2023651)) (node (node (lf 10268893333) (lf 8855247886883911794712) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957911) (lf 8486484164185122619456) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728663) (lf 5682263784414951669772) (lf 1728663) (lf 1728663)) (lf 3211535))) (node (node (node (lf 1597587) (lf 918817895927611416) (lf 1597587) (lf 1597587)) (node (lf 1008911880117485712) (lf 1117012564825030684) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 12953526449) (lf 136354072608858) (lf 12953526449) (lf 12953526449)) (node (lf 6778798148) (lf 7674755343157132083220) (lf 6778798148) (lf 6778798148))) (node (node (lf 112710479126669) (lf 918836583665713163) (lf 112710479126669) (lf 112710479126669)) (node (lf 828759099600830600) (lf 1035926877187407924) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 1103496268921569316) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 936849888971980842) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 1080983764853276683) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 7822284280641524072506) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 7231799291609604079624) (lf 62127843418185) (lf 62127843418185)) (lf 16712130743)) (node (node (lf 50031738707987) (lf 1116998270905221144) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107974297) (lf 1035940071326974024) (lf 101717107974297) (lf 101717107974297)) (node (lf 2040033) (lf 7674521151578461880332) (lf 2040033) (lf 2040033)) (lf 3277083))) (node (node (node (lf 11074084997) (lf 954848892238331932) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 819749698637578284) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161633475) (lf 1103458883646619656) (lf 14161633475) (lf 14161633475)) (node (lf 531485236082262086) (lf 7231979443291280621590) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 647199) (lf 136352327270411) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 8855419039062914973748) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 134702926594110) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 891820490707484740) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670547) (lf 136354743771236) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 1117009268303364154) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178579089) (lf 7674593206973476683784) (lf 132505178579089) (lf 132505178579089)) (lf 69826907979838)) (node (node (lf 8043618172539944263818) (lf 8486457120597125791768) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 1080989262411497544) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 8781415867995595816972) (lf 122610245001371) (lf 122610245001371)) (lf 3178801))) (node (node (node (lf 1368199) (lf 1080958476085461003) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 1117004869317263404) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 1103464381473275916) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175128805) (lf 909828290133966874) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695919) (lf 16643588103) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907620) (lf 8486340043499488362550) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 936861435992506508) (lf 1103496271471706186) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248952529) (lf 8781587032269226901566) (lf 17248952529) (lf 17248952529))) (node (node (lf 7822230220957885309060) (lf 8264843990133075312664) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6863008549520194945170) (lf 954868679756546112) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728659) (lf 1071957875511640072) (lf 1728659) (lf 1728659)) (lf 3285391)) (node (node (lf 4228112411) (lf 1117018062114816024) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 1117015866581188684) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 7231799298206673846292) (lf 123710025195679) (lf 123710025195679)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 15100780697) (lf 1116998271173656604) (lf 15100780697) (lf 15100780697)) (node (lf 864796144030826654) (lf 1035944470984310868) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806339) (lf 909828289731313684) (lf 6778806339) (lf 6778806339))) (node (node (lf 1400971) (lf 981884780365135883) (lf 1400971) (lf 1400971)) (node (lf 12416589991) (lf 8264979113515059462196) (lf 12416589991) (lf 12416589991)) (node (lf 15503843527) (lf 1103489670912180246) (lf 15503843527) (lf 15503843527)) (node (lf 130857723248810) (lf 882806693175001126) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1543675923) (lf 1026937272333533268) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 8412697182392592056374) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 7010429355525432049672) (lf 14966972619) (lf 14966972619)) (lf 1859763)) (node (node (lf 1253527) (lf 7822239225953552613400) (lf 1253527) (lf 1253527)) (node (lf 101717107859607) (lf 8486511185782886891584) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023623) (lf 6493920523659648335884) (lf 2023623) (lf 2023623)) (lf 3326223))) (node (node (node (lf 872488965) (lf 1008889888475185176) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 1008892086894460956) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231119024) (lf 1117019166458298464) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676963) (lf 7305649325995941199894) (lf 15906676963) (lf 15906676963))) (node (node (lf 112711552835717) (lf 1035930175722176523) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 8265060178308352278580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 134702523793446) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856897071) (lf 855785096081817648) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29139004465171) (lf 1026943869403299936) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030849709) (lf 1116998273186922554) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750363153) (lf 828747002958528520) (lf 53331750363153) (lf 53331750363153)) (lf 2040055)) (node (node (lf 85232590957989897410068490) (lf 1026904284635660312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 1026937269984591944) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101239449) (lf 7010456379322219577356) (lf 15101239449) (lf 15101239449)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 1035913683047514123) (lf 13221601413) (lf 13221601413)) (node (lf 12148056227) (lf 7822284272944942678060) (lf 12148056227) (lf 12148056227)) (node (lf 55530236715075) (lf 1103473177297993736) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040911047) (lf 7453376400973216923670) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187975) (lf 116557292929096) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 8855446060660679245876) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336164282380) (lf 134704134553680) (lf 42336164282380) (lf 42336164282380)) (node (lf 7583957040) (lf 1071964475802632260) (lf 7583957040) (lf 7583957040))) (node (node (lf 99516071190661) (lf 1080990361923141643) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187619) (lf 1117012566838296634) (lf 3557187619) (lf 3557187619)) (node (lf 1080978823360118928) (lf 828759097586614280) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 17249018049)) (node (node (lf 15944730714125) (lf 8412697165899917639704) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820228122) (lf 136355548889160) (lf 34088820228122) (lf 34088820228122)) (node (lf 122060489179290) (lf 882806691430170636) (lf 122060489179290) (lf 122060489179290)) (lf 3326257))) (node (node (node (lf 40133852274697) (lf 837768490630152203) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 8265123224305089069100) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839618) (lf 1103478675124649996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2040039) (lf 7674728324857902694426) (lf 2040039) (lf 2040039))) (node (node (lf 3288473613) (lf 8456306699) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 8043645207327418089526) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 6051162634893771505672) (lf 1695823) (lf 1695823)) (node (lf 9445818464107209818288) (lf 7674755370644922777670) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84022336846697872777953286) (lf 1116978479695626264) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140413874196) (lf 105561572573248) (lf 29140413874196) (lf 29140413874196)) (node (lf 46734814781461) (lf 8191210127429340741640) (lf 46734814781461) (lf 46734814781461)) (lf 3211529)) (node (node (lf 6375858207) (lf 1080947481909264408) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956063) (lf 1117024662674341964) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 7305604288900155785236) (lf 1843297) (lf 1843297)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 8043591149838238384156) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 8855419056655101018196) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321425) (lf 7305649324896429572116) (lf 15101321425) (lf 15101321425))) (node (node (lf 9740205143287027277830) (lf 954862086377865268) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 1117015864433705004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276964839556) (lf 1103496267310956556) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136355549855972) (lf 882806693040783396) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 9731940489) (lf 1008918476045942860) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1026920777310076982) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 7010393326728413020168) (lf 5302214727) (lf 5302214727)) (lf 811059)) (node (node (lf 12282159251) (lf 774702707247513624) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319140) (lf 8412670166292385923136) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14295916741) (lf 8191237149027105013768) (lf 14295916741) (lf 14295916741)) (lf 3178765))) (node (node (node (lf 1204359) (lf 112159246352395) (lf 1204359) (lf 1204359)) (node (lf 15101075609) (lf 8043735265026314502172) (lf 15101075609) (lf 15101075609)) (node (lf 4362584112) (lf 8855446081551400173658) (lf 4362584112) (lf 4362584112)) (node (lf 15369789603) (lf 7674701299961603538964) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217805837) (lf 1080963973643681803) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450149) (lf 8265006135112823734324) (lf 1450149) (lf 1450149)) (node (lf 44535120437257) (lf 1103492969715548186) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 1071957877524906022) (lf 1941733) (lf 1941733))) (node (node (lf 10134659219) (lf 136353669611531) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 1117018064128081974) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 8191020976244990836744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007253)) (node (node (lf 10268876937) (lf 7822257240352062128152) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361651925158) (lf 8855473088855513284672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966907031) (lf 7453151215494289850380) (lf 14966907031) (lf 14966907031)) (lf 3211543))) (node (node (node (lf 2483134469) (lf 774704900767711243) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 136349911859228) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1035953267077333092) (lf 13356277955) (lf 13356277955)) (node (lf 15906676901) (lf 7305676347593705472022) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582794) (lf 102263037575179) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102815948431523) (lf 8412670159695316156468) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198019) (lf 1103512761730449446) (lf 13893198019) (lf 13893198019)) (node (lf 16175194319) (lf 7453340386469849055280) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801187861) (lf 136354475335776) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686381) (lf 136351924682810) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461298487312) (lf 7305649318299359805448) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2105589)) (node (node (lf 120407060603027) (lf 7822338305145354944536) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288703129) (lf 1026940568519524424) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232909840411) (lf 828752500785184780) (lf 52232909840411) (lf 52232909840411)) (lf 3260711))) (node (node (node (lf 1105927) (lf 837764092583575563) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 954857684640268332) (lf 12148121765) (lf 12148121765)) (node (lf 55531042054213) (lf 1103489669972656136) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 828752501724708890) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433739) (lf 125353386082376) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 1117019163505508404) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 1103490773510832196) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194289) (lf 936859785516154954) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136348821) (lf 136355549077616) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 1026922978078392378) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 7674638242969750470664) (lf 6107603027) (lf 6107603027)) (lf 3162371)) (node (node (lf 10537361557) (lf 8412724187497681911832) (lf 10537361557) (lf 10537361557)) (node (lf 102816351084699) (lf 1117009269511323724) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701855) (lf 7231979437793722482700) (lf 69825498701855) (lf 69825498701855)) (lf 3195205)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 14966841503) (lf 1116991674103791644) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 8486511196778003169364) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321425) (lf 7674593213570546450452) (lf 15101321425) (lf 15101321425))) (node (node (lf 1138699) (lf 136351521865739) (lf 1138699) (lf 1138699)) (node (lf 15503515811) (lf 136350985601068) (lf 15503515811) (lf 15503515811)) (node (lf 12027628456416746422278) (lf 134702523645972) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906660523) (lf 7231979450987862016036) (lf 15906660523) (lf 15906660523))) (node (node (lf 1187977) (lf 1080976069815566412) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 100064014434358) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 7674476113383164837896) (lf 7449731143) (lf 7449731143)) (lf 2007267)) (node (node (lf 13745439023113) (lf 8043591147639215128600) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 954868682575216704) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 8191291192222633558024) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293453))) (node (node (node (lf 1335435) (lf 702645114081869848) (lf 1335435) (lf 1335435)) (node (lf 1008911880251736216) (lf 1117009266290098204) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12953575601) (lf 1026940570264436826) (lf 12953575601) (lf 12953575601)) (node (lf 1859779) (lf 7453376399873705295892) (lf 1859779) (lf 1859779))) (node (node (lf 95117487743109) (lf 100064014286859) (lf 95117487743109) (lf 95117487743109)) (node (lf 1515697) (lf 981883680853655604) (lf 1515697) (lf 1515697)) (node (lf 1663051) (lf 1103489671851704356) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 7674737338654227218470) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 1008926172627337306) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 1117024661197946934) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 6493929528659879837704) (lf 62127843434569) (lf 62127843434569)) (lf 8523800631)) (node (node (lf 1269787) (lf 8265006119719660945432) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 136352327778368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843413) (lf 828744804203675660) (lf 1843413) (lf 1843413)) (lf 3326231))) (node (node (node (lf 4630814725) (lf 864776894657298443) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 6863008545114027376684) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1117024664419172454) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 882806692101259286) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 253963) (lf 1008911876090232843) (lf 253963) (lf 253963)) (node (lf 12550791339) (lf 954862085505450036) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 1103492971191943216) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 882809992917844030) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190675) (lf 1035953265466703883) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460881) (lf 1117004870256787514) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353743) (lf 7231871349203642138632) (lf 132506252353743) (lf 132506252353743)) (lf 69826438225983)) (node (node (lf 120409073868947) (lf 1117004867975086104) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526425) (lf 136354475016264) (lf 12953526425) (lf 12953526425)) (node (lf 50033282596890) (lf 7010528436916257636364) (lf 50033282596890) (lf 50033282596890)) (lf 3195179))) (node (node (node (lf 581639) (lf 954857684640038923) (lf 581639) (lf 581639)) (node (lf 15369412773) (lf 1080958476085690412) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289283) (lf 1103503963624030216) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 7674611231267590848538) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695879) (lf 126450682888203) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 837769591081353270) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 1103492972668338246) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177937) (lf 8781532989073698357310) (lf 16175177937) (lf 16175177937))) (node (node (lf 7822230220957885309074) (lf 16644030475) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 1080966173606936634) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 909828288926007304) (lf 14295916691) (lf 14295916691)) (lf 3227907)) (node (node (lf 86321998758028) (lf 1008889887871205400) (lf 86321998758028) (lf 86321998758028)) (node (lf 102816283967642) (lf 1117012568046256204) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913288357382577569822) (lf 7453376395475658784780) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 15101075615) (lf 1116994972638724124) (lf 15101075615) (lf 15101075615)) (node (lf 864796144299327662) (lf 8855464092651374805076) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 17248821457) (lf 855785094202769428) (lf 17248821457) (lf 17248821457))) (node (node (lf 614411) (lf 864791188308672523) (lf 614411) (lf 614411)) (node (lf 11879637157) (lf 1116992775226048564) (lf 11879637157) (lf 11879637157)) (node (lf 12027736546106338197510) (lf 1103472078725873686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040681643) (lf 828755801064947750) (lf 16040681643) (lf 16040681643))) (node (node (lf 1712273) (lf 112158642372619) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 8855392018564662329398) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 6124985639985762959368) (lf 14966989007) (lf 14966989007)) (lf 2023635)) (node (node (lf 10268893333) (lf 1116991673835356184) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091751) (lf 8855419045659984740416) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827015) (lf 6051198665889813790732) (lf 1827015) (lf 1827015)) (lf 3244303))) (node (node (node (lf 1597603) (lf 954846692946640920) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 8486511165991677591580) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 8855464099248444571744) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778798116) (lf 8191291198819703324692) (lf 6778798116) (lf 6778798116))) (node (node (lf 112711552868493) (lf 954865381221548043) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 1080962874132201524) (lf 1400875) (lf 1400875)) (node (lf 12175202411205714526218) (lf 1103503965503078436) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906480301) (lf 7231979454286396899370) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 136354072313867) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 8043645209526441345082) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192781) (lf 7305586267904576503816) (lf 62128917192781) (lf 62128917192781)) (lf 2023655)) (node (node (lf 85231410240267290920763402) (lf 918817891968155672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 1080976068271767624) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843353) (lf 6051225687487578062860) (lf 1843353) (lf 1843353)) (lf 3293467))) (node (node (node (lf 13221568645) (lf 981870486713761803) (lf 13221568645) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 1116994973712465964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 1103463281693196296) (lf 15235375299) (lf 15235375299)) (node (lf 531485236082262054) (lf 7305766419586253045782) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 647215) (lf 105561572507659) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 1117012566435643444) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 134703329247300) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584202832) (lf 909834889216999492) (lf 7584202832) (lf 7584202832))) (node (node (lf 117110136283283) (lf 136354743484427) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 954865384040333370) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 828755799051681800) (lf 132506252353681) (lf 132506252353681)) (lf 69826371108926)) (node (node (lf 8043618171440365453450) (lf 8855392002071987912728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 136354743484488) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 828759097855049740) (lf 120410684874907) (lf 120410684874907)) (lf 3211569))) (node (node (node (lf 1630343) (lf 136350984929291) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 8265096202707324796972) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 1103466580496564236) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711999717) (lf 936849887898239002) (lf 16711999717) (lf 16711999717))) (node (node (lf 7600842271574581133446) (lf 16644104264) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062946280693907596) (lf 1116994974383554614) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062963875027697804) (lf 1103503968455868496) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17248952497) (lf 7674737355146901635140) (lf 17248952497) (lf 17248952497))) (node (node (lf 1237015) (lf 8412417942723020161048) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1026926274868215872) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 7231979435594699227144) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 6375596059) (lf 1026904286380720152) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956091) (lf 1008918475173527628) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070927) (lf 7305586274501646270484) (lf 14967070927) (lf 14967070927)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 12953297041) (lf 1026906483658915868) (lf 12953297041) (lf 12953297041)) (node (lf 860289795624386718) (lf 1117024663211212884) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778806307) (lf 936849887495585812) (lf 6778806307) (lf 6778806307))) (node (node (lf 1663115) (lf 981884783653765174) (lf 1663115) (lf 1663115)) (node (lf 1450151) (lf 1116994974249336884) (lf 1450151) (lf 1450151)) (node (lf 1035941177349128326) (lf 1103490770423824406) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723052202) (lf 891813892429758502) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1812111379) (lf 1026937269984591883) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 8855419040162426601526) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 7231790284410349322248) (lf 16040714443) (lf 16040714443)) (lf 1728691)) (node (node (lf 10268893321) (lf 8043600154838469885976) (lf 10268893321) (lf 10268893321)) (node (lf 105015642841239) (lf 1117015865775882304) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630359) (lf 828743704692031500) (lf 1630359) (lf 1630359)) (lf 3195157))) (node (node (node (lf 1409359877) (lf 1080947482513244184) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 8855464061865049227292) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1035951068054077536) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 7674584207470803320854) (lf 15369789637) (lf 15369789637))) (node (node (lf 112711552966797) (lf 1080966172666970123) (lf 112711552966797) (lf 112711552966797)) (node (lf 10994466657705893576714) (lf 8855355988668131672116) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893214411) (lf 1103489671985922086) (lf 13893214411) (lf 13893214411)) (node (lf 13503521126143398363182) (lf 882806693846089776) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004497941) (lf 1026943867054456843) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 918836583665827898) (lf 12953460911) (lf 12953460911)) (node (lf 62127843385361) (lf 7305604282303086018568) (lf 62127843385361) (lf 62127843385361)) (lf 2105593)) (node (node (lf 87421711769747) (lf 1035911484024619032) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639129) (lf 1035944469373550664) (lf 12416639129) (lf 12416639129)) (node (lf 16711852185) (lf 7231817308207136849932) (lf 16711852185) (lf 16711852185)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 1080949679992307723) (lf 11074183301) (lf 11074183301)) (node (lf 15369281699) (lf 8043645201829859950636) (lf 15369281699) (lf 15369281699)) (node (lf 55530505150531) (lf 1103475376321282056) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911015) (lf 7674737329858134196246) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302673) (lf 116557561364552) (lf 1302673) (lf 1302673)) (node (lf 26391299309604) (lf 1117015864970575924) (lf 26391299309604) (lf 26391299309604)) (node (lf 43985633050636) (lf 134705074077790) (lf 43985633050636) (lf 43985633050636)) (node (lf 16175194349) (lf 909835988728627270) (lf 16175194349) (lf 16175194349))) (node (node (lf 117108257235077) (lf 136354877718535) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187603) (lf 8412724206189379584058) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906966672) (lf 7010555456314998652936) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 17248952545)) (node (node (lf 1946370068) (lf 8486484142194890063896) (lf 1946370068) (lf 1946370068)) (node (lf 32438948806682) (lf 131949851967560) (lf 32438948806682) (lf 32438948806682)) (node (lf 120410617757850) (lf 891813890684928012) (lf 120410617757850) (lf 120410617757850)) (lf 3162431))) (node (node (node (lf 9739988966106397196292) (lf 864790088797028363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 8412697176895033917484) (lf 56628540137507) (lf 56628540137507)) (node (lf 954875284410613892) (lf 134702523580428) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712081637) (lf 7674755346455666966554) (lf 16712081637) (lf 16712081637))) (node (node (lf 5435957261) (lf 9329164360) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 8412580088802280210486) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 6124949611188743929864) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 8191264204709729747014) (lf 974947) (lf 974947))) (node (node (lf 10256524826167014998022) (lf 702645113209454616) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557064724) (lf 7822338327135587500096) (lf 3557064724) (lf 3557064724)) (node (lf 5704925252) (lf 8781505937789120135176) (lf 5704925252) (lf 5704925252)) (lf 3227913)) (node (node (lf 1302683) (lf 136349643423768) (lf 1302683) (lf 1302683)) (node (lf 69823216705591) (lf 1080976069211586636) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510329936) (lf 6272631656766815633428) (lf 6510329936) (lf 6510329936)) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 8412526031313100505116) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 1117012568583127124) (lf 106115691405487) (lf 106115691405487)) (node (lf 17248821471) (lf 7674584206371291693076) (lf 17248821471) (lf 17248821471))) (node (node (lf 9731907717) (lf 1035926877187244043) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 1117018063456993324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1103512759985618956) (lf 1630279) (lf 1630279)) (node (lf 16040960227) (lf 891813892295540772) (lf 16040960227) (lf 16040960227))) (node (node (lf 1187981) (lf 1026932874287022156) (lf 1187981) (lf 1187981)) (node (lf 4228243499) (lf 1035927976699035702) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 7231754255613330292744) (lf 6375989323) (lf 6375989323)) (lf 679987)) (node (node (lf 12282224791) (lf 810731500642664472) (lf 12282224791) (lf 12282224791)) (node (lf 1098979476296319124) (lf 8486457142587358347328) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14295916693) (lf 7674737322161552801800) (lf 14295916693) (lf 14295916693)) (lf 3195149))) (node (node (node (lf 1335431) (lf 126452897726475) (lf 1335431) (lf 1335431)) (node (lf 15101075601) (lf 8412670146501176623132) (lf 15101075601) (lf 15101075601)) (node (lf 532528) (lf 1117015867520712794) (lf 532528) (lf 532528)) (node (lf 1892579) (lf 7305793440084505690132) (lf 1892579) (lf 1892579))) (node (node (lf 80999653353768227677749252) (lf 136351656763446) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 8855301945472603127860) (lf 12416491657) (lf 12416491657)) (node (lf 43985364631620) (lf 1103473179177041956) (lf 43985364631620) (lf 43985364631620)) (node (lf 1941709) (lf 7231979452087373643814) (lf 1941709) (lf 1941709))) (node (node (lf 10403094675) (lf 136353670062164) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1026920779055136822) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 8781316786604770230280) (lf 1712209) (lf 1712209)) (lf 2007221)) (node (node (lf 12416393365) (lf 8412553050711841521688) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 1117019164310814784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716375) (lf 7674512144379207122956) (lf 16577716375) (lf 16577716375)) (lf 3227927))) (node (node (node (lf 4630618117) (lf 810733704162213916) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 810742495758942252) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 1117024664284954724) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 7305703369191469744150) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980775231620) (lf 918839882200645643) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11611234467) (lf 8486457135990288580660) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 134702523875376) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 7305793455477668479024) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801122309) (lf 136354475016203) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751766673) (lf 102263037689914) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298454544) (lf 7453223270889304653832) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2105581)) (node (node (lf 120409073885339) (lf 8265060162915189489688) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184565) (lf 136354072313928) (lf 136902151184565) (lf 136902151184565)) (node (lf 51683154083914) (lf 828753600296828940) (lf 51683154083914) (lf 51683154083914)) (lf 3309863))) (node (node (node (lf 73735) (lf 837764098019508268) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 1008900880974020652) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 1103490769484300296) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 7231862351899992031258) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695883) (lf 125351037042699) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 1035926878798266420) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1103496271069052996) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363537) (lf 999913478834339920) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117110136283269) (lf 136355548889099) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 1117019163908161594) (lf 12148170899) (lf 12148170899)) (node (lf 1745107) (lf 855785093397463048) (lf 1745107) (lf 1745107)) (lf 3187075)) (node (node (lf 10537361549) (lf 8486511163792654336024) (lf 10537361549) (lf 10537361549)) (node (lf 104466155454634) (lf 8265123241897275113548) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825364451407) (lf 7453340366678639755276) (lf 69825364451407) (lf 69825364451407)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3342687) (lf 548875) (lf 548875)) (node (lf 10671595673) (lf 810733703289798684) (lf 10671595673) (lf 10671595673)) (node (lf 105015911309487) (lf 8855446078252865290324) (lf 105015911309487) (lf 105015911309487)) (node (lf 17248821457) (lf 828759098391920660) (lf 17248821457) (lf 17248821457))) (node (node (lf 106507) (lf 136351522578484) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 819754093060210740) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 1103489670777962516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906463915) (lf 7305793448880598712356) (lf 15906463915) (lf 15906463915))) (node (node (lf 11879456905) (lf 1080976068271767563) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 7822338321638029361206) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 8190984947447971807240) (lf 7449862223) (lf 7449862223)) (lf 2007251)) (node (node (lf 1677901844) (lf 8412526029114077249560) (lf 1677901844) (lf 1677901844)) (node (lf 34638307581975) (lf 8265123235300205346880) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827027) (lf 8781587002582412951560) (lf 1827027) (lf 1827027)) (lf 3326221))) (node (node (node (lf 1597579) (lf 810731505138958360) (lf 1597579) (lf 1597579)) (node (lf 1008911880251736208) (lf 954848891365916700) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 141300197744817) (lf 1117019166055645274) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859747) (lf 7674737328758622568468) (lf 1859747) (lf 1859747))) (node (node (lf 112709673787525) (lf 864793387331960843) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450121) (lf 1008905279020531764) (lf 1450121) (lf 1450121)) (node (lf 50033081294923) (lf 1103490771363348516) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177901) (lf 855785095679164458) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 1026940571136852058) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446929) (lf 136351656689718) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192783) (lf 828744803935240200) (lf 62128917192783) (lf 62128917192783)) (lf 7986798647)) (node (node (lf 50031738724379) (lf 8486367048604578218008) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 981896874993221704) (lf 106115288719541) (lf 106115288719541)) (node (lf 2040021) (lf 7305586270103599759372) (lf 2040021) (lf 2040021)) (lf 3195163))) (node (node (node (lf 9463472261) (lf 85766739034123) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275619) (lf 8043600165833586163756) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 136354877915238) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 891813891356016662) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647179) (lf 1035933474257109003) (lf 647179) (lf 647179)) (node (lf 12550758563) (lf 8412697181293080428596) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921925) (lf 1103496269726875696) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317645164718) (lf 891817192172601406) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117108257235091) (lf 1080989263955099748) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174817457) (lf 8265096210403906191418) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353741) (lf 7305658325498614562824) (lf 132506252353741) (lf 132506252353741)) (lf 69826908110942)) (node (node (lf 6862900449933387776138) (lf 8043735262827291246616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 123153758814280) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 7453250294686092181516) (lf 122610245066955) (lf 122610245066955)) (lf 3244331))) (node (node (node (lf 1122439) (lf 1008900880973791243) (lf 1122439) (lf 1122439)) (node (lf 15369281669) (lf 136350985158700) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311491) (lf 1103512759717183496) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 882806692369694746) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433759) (lf 126453166161992) (lf 1433759) (lf 1433759)) (node (lf 130303739076749) (lf 7822257256844736544822) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1103496271203270726) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177905) (lf 7674737351848366751806) (lf 16175177905) (lf 16175177905))) (node (node (lf 7822230218758660702340) (lf 16644137086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 136351925125178) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 936849886690279432) (lf 1794259) (lf 1794259)) (lf 3252619)) (node (node (lf 1302559) (lf 8486529178191163850776) (lf 1302559) (lf 1302559)) (node (lf 855786745484361882) (lf 8412724216084984234060) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321435) (lf 8191264172823892541452) (lf 15101321435) (lf 15101321435)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10537345169) (lf 8043645193033766928412) (lf 10537345169) (lf 10537345169)) (node (lf 864796144299327646) (lf 1117018066141347924) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859683) (lf 882806691967041556) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 100064618414134) (lf 1155211) (lf 1155211)) (node (lf 12416508069) (lf 837768491569725492) (lf 12416508069) (lf 12416508069)) (node (lf 13893165251) (lf 1103478675795738646) (lf 13893165251) (lf 13893165251)) (node (lf 15235375275) (lf 828759099599880230) (lf 15235375275) (lf 15235375275))) (node (node (lf 14027202705) (lf 1008922873824018516) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 1117009268034928694) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 6493920521460625080328) (lf 16040730831) (lf 16040730831)) (lf 2023603)) (node (node (lf 10268893321) (lf 810731504266543128) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091735) (lf 1117012567240949824) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023647) (lf 6124985642184786214924) (lf 2023647) (lf 2023647)) (lf 3260687))) (node (node (node (lf 7158066364012550996100) (lf 954846693215076376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 8855446047466539712540) (lf 2617548835) (lf 2617548835)) (node (lf 17248559289) (lf 1117018066946654304) (lf 17248559289) (lf 17248559289)) (node (lf 55531914428452) (lf 8781587009179482718228) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 95118293049477) (lf 981886979388424203) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438747504683) (lf 136351522029620) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256455500821782538) (lf 1103512761596231716) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1957999) (lf 7453340383171314171946) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 136354072715354) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 8412580091001303466042) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395921) (lf 7674521149379438624776) (lf 53331750395921) (lf 53331750395921)) (lf 16577781943)) (node (node (lf 85232590831888008332066826) (lf 954846689523990552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 136353132675144) (lf 12953526455) (lf 12953526455)) (node (lf 2039961) (lf 6272586616372495335436) (lf 2039961) (lf 2039961)) (lf 3326235))) (node (node (node (lf 10000375941) (lf 1008892084880637963) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 837764097147093036) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8338874188302428700867) (lf 1103464381204840456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 7305793441184017317910) (lf 15504007367) (lf 15504007367))) (node (node (lf 81605370723245044590002182) (lf 112159246352456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 981883683269722164) (lf 26941055131661) (lf 26941055131661)) (node (lf 43985633099844) (lf 134703463465030) (lf 43985633099844) (lf 43985633099844)) (node (lf 7584202800) (lf 936856486981271620) (lf 7584202800) (lf 7584202800))) (node (node (lf 99516339658901) (lf 136354743804004) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 8412697184591615311930) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898670284) (lf 7231889363602151653384) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17249018097)) (node (node (lf 8043618172539877081226) (lf 1117009266021662744) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34088820293674) (lf 125352782102600) (lf 34088820293674) (lf 34088820293674)) (node (lf 122060489244874) (lf 7674638245168773726220) (lf 122060489244874) (lf 122060489244874)) (lf 3244337))) (node (node (node (lf 1122313) (lf 136350985707564) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 1117009267363840044) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311429) (lf 1103472078054785036) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 7674701303260138422298) (lf 1892581) (lf 1892581))) (node (node (lf 1187857) (lf 16644137032) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 864791188845625398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 5460866824533992112136) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16174948529) (lf 8191246189211708604484) (lf 16174948529) (lf 16174948529))) (node (node (lf 30238247673875) (lf 8486204919017992585240) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557179428) (lf 1080969471201968192) (lf 3557179428) (lf 3557179428)) (node (lf 14698569875) (lf 7305766411889671651336) (lf 14698569875) (lf 14698569875)) (lf 3350935)) (node (node (lf 4228112407) (lf 1117019161626460184) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956087) (lf 1117018065604477004) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070879) (lf 7674521155976508391444) (lf 14967070879) (lf 14967070879)) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 83571943604235) (lf 1335429) (lf 1335429)) (node (lf 15100780689) (lf 136349911416860) (lf 15100780689) (lf 15100780689)) (node (lf 1581121) (lf 1080980467258097748) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 1071957876316946452) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 1008906381149601846) (lf 1155085) (lf 1155085)) (node (lf 1515687) (lf 864790089333997620) (lf 1515687) (lf 1515687)) (node (lf 44535120453701) (lf 1103496267982045206) (lf 44535120453701) (lf 44535120453701)) (node (lf 129757540335786) (lf 909828290939273254) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1812127763) (lf 1080980467862077524) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 1117012566569861174) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 7305577260705321746440) (lf 14966972615) (lf 14966972615)) (lf 1108019663920054450)) (node (node (lf 12416393367) (lf 8412535036313332006936) (lf 12416393367) (lf 12416393367)) (node (lf 100617327796375) (lf 8855464081656258527296) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023575) (lf 7010429357724455305228) (lf 2023575) (lf 2023575)) (lf 3277077))) (node (node (node (lf 2483101701) (lf 136349642588167) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 1117018062383251484) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1117024664016519264) (lf 4765294659) (lf 4765294659)) (node (lf 15369789605) (lf 828753600967917590) (lf 15369789605) (lf 15369789605))) (node (node (lf 6346382602072256233604) (lf 1080966174479351866) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994520702000933650442) (lf 1117004869854134324) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410282221763) (lf 1103490771497566246) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503584177088541343790) (lf 891813893100847152) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 46731190542357) (lf 1035951066443415563) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607919) (lf 1008908577555415098) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192721) (lf 6272631650169745866760) (lf 62128917192721) (lf 62128917192721)) (lf 17249018041)) (node (node (lf 102815008792731) (lf 1080947480969412632) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622839) (lf 1080980466318344264) (lf 16711622839) (lf 16711622839)) (node (lf 136354475966616) (lf 7453178237092054122508) (lf 136354475966616) (lf 136354475966616)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 136349911056395) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499043) (lf 8855301941074556616748) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 1103478674856214536) (lf 55531042021443) (lf 55531042021443)) (node (lf 16577781959) (lf 8191246163922941165590) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433745) (lf 119855827861576) (lf 1433745) (lf 1433745)) (node (lf 26391299309580) (lf 1008905281033994292) (lf 26391299309580) (lf 26391299309580)) (node (lf 114912724082885) (lf 134706147819630) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192107185) (lf 936857586492899398) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136316053) (lf 136354877718539) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 8486511182484352008250) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898670224) (lf 7231916385199915925512) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17248952513)) (node (node (lf 1946370060) (lf 8855419023669752184856) (lf 1946370060) (lf 1946370060)) (node (lf 105015911276715) (lf 16644030536) (lf 105015911276715) (lf 105015911276715)) (node (lf 999919527894007962) (lf 909828289194442764) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244351))) (node (node (node (lf 79791760533807327459983364) (lf 98960878764043) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 8486484153190006341676) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 1103489670241091596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1974501) (lf 828753601907441700) (lf 1974501) (lf 1974501))) (node (node (lf 3288473609) (lf 954875280248963148) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 8486367065097252634678) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 6272523563778688778248) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 8191291226307494019142) (lf 974931) (lf 974931))) (node (node (lf 10256632912558071889926) (lf 774702703623634968) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740181) (lf 8855355995265201438784) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704925204) (lf 7305793433487435923464) (lf 5704925204) (lf 5704925204)) (lf 3260681)) (node (node (lf 1302679) (lf 8855211860285916020764) (lf 1302679) (lf 1302679)) (node (lf 96111964126363120197550110) (lf 136353133084748) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794718) (lf 6493992585651732906004) (lf 794718) (lf 794718)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p36541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c5604d8f14893b01d424e418980e20622060c097018102fe04b80be818b025c06246498e4619222c6c7250b190e1e393838687171c9c1c543858e4e0e12788c0991e21074604c81d0839f02640e741d5813207527a8c7271ea1418e02a8f429e1301cc78450618d621d2a7cfc07103fe06640c4419383fe01c40c98f9ea0bf18b401b505d8ec61d2a7e9c0ff1fa5416e2768f2ca0b310dc3a586b1078609e282bc107012e030405f90538456414c114505580e207fc0cb81889f731ad417947cd9f721f32829c7611e25414635a84f0a09f1b8c814504d8c261d2a825c2030c1208aa3efcfb30fbd41262fc90478ade1772822c6a905e9410e08a855a8f871f0c40c87de8ffb1f8c3fe5041811e03ec16d8045014d40fe04c820920713f6603981ff073606227c6cfd9057d3c7e02a8f1e81af035c3698f8ca07b147c338428380d60a0a045c06f01151e5e3cb80d6a077045c28980f4a073045c81bc51501e9402e00b900b0f1140d67e680aaa0670cf407a479f90261e7a818c4a3205f1b4c2a1502d81261dba815c7e90ef140a6308855ea04f1ebc3f5479381ae1fdc3c95025888612e2811c5230b553ec67d880d69f270c147c950218fd61fde40e87f6a037026c18880f48f23019c06b879110361de404080051f290d2e1a580f48fdb044c115479581ae1e443ca881b10321de43f6901b0919407e039831301e940762528540a02f07cc0489016a037001c0405019871e1f1a80bc11f202b0e3c3b75013807602aa808c5fb0bd5403e03384a3091d40363ff85428f371e6c06b500b90321db22f6c74d0bd9100e3a68402a013035c3c8881b0ef20202803c77d100540163c880d69f1b3e3419a4f959f2a0a0a7dfc0671f7d400e3be87d6810b019c0424fbf807e01f27cec0671f151f1e0338fbf101a1f1c1408011000a3e727dfc0670f021eac7df4fb19f620a12200c74d080140067d987b08ee7005c06b87730ed11f4640687d09fff03cc2af47e183e602443f04ffd847a0bd23f9c7e30fe51f861ff81b50fc220343da4fcd9f9a035a7fdc79301ad1fee1ea80d70ff606d27fcc06701f2029c03f8ff78efa1e227fac31508310aee04982ba9fe70fd421047758eea201a3ccc79901ad3fc61ac83789fdf0d641ee4fed855a0e927f5c20708393fa62f185fe9fcf0e9c14f83ac9fcb0d7c1fe83d89f13041c7c44fe3840210727f0c51701e93f7e29185f88f7f04143df4fdd80e2082c1cb81889fb70d641bb4fd981ae1dcc3e647cb90361f2a7ebc8190f851df640c877c9fa701ac7e9476f80d21dba3d3c0f108391dbe06b87950ede1e9c0c04fd58f9a3ee419941a180a206827e9c03d00f91e1e40e87869f1f3e3c1994fc5812601ac11d8fc5057a1f047e8c81d0f993ec67d887c29f9f01ac7e24fcd8f22206c3c24fad81f60b6c19947bf812e013c05f4777809e01440f6477581ae1ddc3cd47678f7e1f1c3b387750ef21fc47d64fcb8f2a035a7d6cfad01013f2640c87ec9f8f1f1c40687f09f8b08ec1414fc3888612527e0c1150c2208c27dfc07d000605ea7dec0a706623eee3c38fb9903a1f527dbc09d1f6b144407a4faf9f5e035a7d9c8190f4d3ec640c87949f5f1e5c7aa817a8fb31dd43ec4fad800e123a7c4c09703d63e223d1c81b0f453e8e0348fa29f1701f406b8f8b0ef11ece40987b29f333e643df4fab863e0ea27d4c81b0f7d1ebe40e87ae8fd3206c3f44fa781ae1e543b787ed09191fee3d78773903a1e4a3b5c1b70f5e1ecc3b587730f261fec06b800909653e96216841883a702640e94fa3823e3e8606b87950ede1e9c0be4f9f824a06223d4c7a910261f127cec17b00fa3e6e3d18f9990361de23cec81d0f393e5e3ba87c69f2b1f1c06b87750f31075e04c81d69f2708ec14041d7825a075a7c8c3311f1f035c7c6c7d31f17206c3c84f8980ae02fa7c3c0dd1f0b037c20e4f838e561d427c0c52709e13dfe1368f62882f02640eb4415882e03bc20a4f7d8e0e17227bdc18307513de605984f89eef06bc0ee4f738e4e3dca7bac32708413dce1b083869ee33d3401b4f6f8aca17227b6c72d0ea53dae09c837882bf1c941b1815f070d0d461a8833f01e93da618d82d08ac31a9c26184f08aaf155c07085609ecf0074019847c8b4316942d081369ecb0e0409481689e5f11347974f638e4e0f0c1c24f61832604940b44f5f8f7e206c3e94f5d81ba03842fc47dd90361f727adc0e101e208aa7acc0750e6a12720d0c06f021a06840454f578fde3d5640987a89ea7127432b865f0e3d3d461b183849e9f039c07680369e9b08fc120871e9e971d0c0d585be9e8301bc08a8f409e93148c07a4f478bc618027a2c10d03fe065c1154f43821a01bc7a0c1a901153cfe0d185be9e7b064c79dc12502d508ce06d80e9045d08b611980dd04593ce63068f378a2a157a79ac0ef045d3cce08983529e630c5c3674f2f813a14642654f2d8c2a1d2a305c60b0e953cae114822b1e531d843a54f1d813a111c78e4f278a263c9603a844509393c8e289855e9e43080c30685150bf13c7e037811101153c7626f851109953c6e2b885730e3a1c3c1c28f1984ee098c01b4f178e1e1d2a78ac24305a13c4e35a874a9e2304d40e84f0f8ad615b401b4f0d865a1b6a785c35f07e60f5a784c24306320a4a783c32d05b93c16299853917e5) (ReplayFast.packedGroup 6 0x5b21e3c08f078e216c04881de878f0f1c4988887127e258c45dc09501224522443c5b312bd0f1e4af8721078e1d2c39e895e90e30c6c20d43c7929a1aa44388747230e256c45d895f0122023c04982e105be09341288327065a221c46783c7070a10ec7a8836503d607947b48db69177257c39088bb2306256a45dc95f0e42258c048809311da1d2c3ad9189119e07b40e3916d117523b604a808f0d4e242c26c853311d946264af8759127e462443880bd2256242a8c4c95f0eb645ac467518792be461639091838eae4606351874a8abb042c2ae517b889a12724a6d17b129912163ab874a88f711ec0108484a2ff042c061517d80b6139c223847ca2f71a044af517986ae0dda8bbc71b0c9145d6261910aa2e70254047846709b545c61b183eca2df15a42c6516d87ea0f6a8b5c08f012644d28b4c2730711459e1b18388a2cb071c0f651638d6e1d3a8b0c4730b19457e39c85aaa2bb1ce41d3515b84da0e2a8acc75d0e95455e2398648a2ab1ce40c183a6a2a70b241f651518c421a628a7c3f107d1453626185d6a297071c2ec51498bc6172a8a3c091012a448a8a2c70707b9450e18d8418a0c31c8c83051418ebe1d2a89fc1630b1944f63128623006d44ee0e3834b8ade176219dc33b069544e610f821301e944de0b28388a26b0cb416f5133828a0782898c2c90d3544be392874aa25b0b241f3512b812a023c8935129868210ea893c53509b14496048808f03bd448e2b285cc9fd70c6c1f18feaa24301ac3f88fc91f2e3f2c0068282a23f02542848810a23b025c08380f4a237016c06050d7822a435a6ebc7870fd535ee08080f901fe375a69cc48f20560202698cd7b1a6207ec69c4d7b83ee07e46bd50378406045481b4f5780d23f0c7ab8180a2331e8c3c251178c4e1a626f6cdf10c9e37b288ac04f018141560969054a22717d4888c56f0bad443e102812d039d443635a84f682f707dc1c7817aa21715bc2f785d6a21303f402384d5015542c635290b0a20f073c0e981350bad3f5616a82391fa9417e0ff842d04610bae8818f8903d6015c17682eb045a430c3928f2c9e0700fc0404efd8c5e417a77dcefd0a02142c77d4efd9e0613fc77e51058cc619a438f510388663e240f5805705da0bac861872521ed440618a8352a1ff1144227871ea1fb024c1838f8d0f36005487dc7f309191fee04983070ff53e36049830707aa3e3287ccfd1057d3e667cc8282a1ef10e43a550f58a261272879c361070943c61e9841ca1df01c410580f4a1db183411850eb8076129426a807f21d33fdc05450e7833208a2872c6a70d3d438e2148412a1c31b4435e5093860a08ec049806b1f961e647eb87d12125437e1a087be8df3133405446f18df21bc43a550dd8c3218da86dc0f9007601f286cc0f30ab1435e306822ea1ab06ac30890d38e8616fa868c3d503e606d2867c419219b106c865c36907d9432635782f6a18f102407a5039862a083481c50c58d5a1d2a7a4c20d1e91430e0b5817302520e12860c6cf217f189c34f50bd887e123285dc6c501e942e6030847ca16f41b424050b58a46425a859c3a1073a1c7a7a4c3231e9142c6310869ea15f1a8c34f50ad89aa02a2812d0a9204942ae2898558a04b041c81250a98de6429e376874aa14b0d641eb50a385de1d2a850c44508f9427e01a847ea13b0d7c1ec500d9022403284dc03104f142660a8825b006d425e19186cea12b202c35f509385020afc1c6909187a6104a847c5a31ea542361e981b4a1173d3413c50898efa0202843c5211e49421635482f2a107082c092c125031142060f8811f02f93f5617e8fd5057941fe1918418a0fb1a9c3a5507b83e205f283cc3f1084541de3238480a0eb0f4c20f8412a0e71df403e5071888a1202837c11504553e6e7cd807ca0db112c224871ea0d7016417784ef018541a60fa8810a0cf0c8c20d505b8f4605f282bc2ff1f7b03ec02282db1f7940ee08a8558a06b14cc26b50318f8a3d540c050258abe416c2ad501d80ae07ac82b43ab8e720e921d1c3a30e2e0eaa80bc11f03011dae04a876a9f7b023c7de5013811e40d27cac06b1f293ec60358fb09ea701d47a9500f820640c23b3c06d0ecd4016080901c9ff3025481245ed8a1e17b27ecc30b202d3f0e2838fc29f8b023c7fc481d80ea40ea40dc4ff201d20660479012902f0c147e2408180ce020203ec06700f9020e033808280ff019c03f41b5812206d2140c06b050102ae04780aa857b024c15e41b7812206da0ddc091037512460368490891f01b424740a7811e029a25ac09509691236036848c892b01b424a449380da124a143c06b050d0a160358284830301a40c0417d80d205f20bfc06902fd05ee034817a8967025425944b7812a12da054c08f0151205629a84d6857f024c15f44b9812a12e20dcc0910371204e0cc8fd88edb20643b647bb90321eea408c81b20091d9640d8764901f206c40847f590361fd23f1c7e3102d20363f1880e900f1f8c40347e78fc61f9a405c80d10291ef640687bc8fcb204c4054769903a1da23dcc81d0fc91dc640e87b8802f1dc400b476d8eda005a3b4c769002d1d963b280169f2701ac7c94f6981363da27b2c05d1ec941960888f229e73045479c44cb813a132a063c097018d030e04b80c287131c9c1c4429380e60a4a168c09b05a1)) (q (ReplayFast.packedGroup 6 0x45dc1c2524b80e601c41b083a8a49317f441d52478d021202922c0ed01b6482a921c77f0fde128c246800700fd490617f9120a47f0bfc7ca47678ece0a0a91ec36907d148ee11b9239861a0a0a844c5412112200a91bc04f020a022a91acf4f093948ce290849ca463189c350522f89ce48b622384caa457044c2168609045d48a608e81db036d489e18180fb1f9517462e88416a44b17140dd440383f60c3c201501783e2405a911c06903f21e62910c10703ce02fa22ac57108aa1c7a90fc305050d48760f48172a41f07dc0c04ac58976444a513c47900ba1922503c0bd0d6a13d24baca07158a25d40a08a26958b04f40a289d0940f263c503813f158947d62b391ed8e721c7a85fc70506f53e6637f857e9db70ecc7b94e898ade175c4b185aa9d03118c3194e6584024672731c7030af618da6e2c4c309ed24b630c8632924f029426e49198e8e12f427a48e386ce05541c448bf8bc6171a45cc6b5017a0bd2458c3f70845226602d80c690cf027404d90be90c310ec424c3270dad20a676d8d7309423b8a257cd4b1d36128474e42b7856e028215cc09701361acc13982f6856f025c04d834104ca0bc2051c2650715028605080a3118506ce7cc8080814702846da85b30d06219c45f88b901ce0364458855f0a72025c04d8de11d660b5c16c8ec1054a3a2a050c0a10b66028411088491b6a21dc43080a3108e027404d90b10d4e1a7c31386848147027404b809b0132244c05290b1014624b449b40a392ae244c07280e3012e00bc00d882f124e120c20e896f08ce0ff46f240a1913236d44718919122620bc49b88771052027404b808d0036026c01680992162255c731886103da0594447827904a239946e28e891d0206c40d980a301420adc15c84ae9cc7244c04b8099014a24b60d78db89233039c06c809d012e1a9c73184f4920b094416e48e3913221241af892711c6241404e809b0d4e1a7c30b86270e121cbc4b04905813a02642b185650bba24da471c8991b6a244c493894901ce0364017801b241e23da44cc5af23ea22648f6891911c624b4482921b8aca4866230857ca3db17fc8fa875b0e4247b43a5521788ce18e290ac5330da9484e30c8708a3db1d6c2f08731242647b407380e5005e026c33d86cf093a46dc38c85aaa42736d407280e30dde107421d5211813a02642ed520d8a721b52905c6e30abd482629a85fc9133039c06c809d012e00bc00d8899090213cc27b889d8dda157a44cc0e701b2027404b86b10cfa47e2424c8ab241221248fa889c909316bc9058849241a2262907c55908fa14c42308ed6a41b025c04c81ed027247a2905c0e301b207642db822aa41316cc455520788ce18ca902c6ab0e9547ee34f86a123e31a8c3674f6b8d6e1d426dac3cf1b69211e35688469cc71c943a5875f0abd221604b809b069247f2429c357027a0de2258c35706f112be25784b10ee5211e04e80970a9e13d241bc13903d920be04e809923f520b64168847105e051441b4847827e04f4442482d905a211c0a088529b6b230c6da8e6310c206bc8fa89369cc722ac1af809701320f0c4478f6b03d939862b281410afd36d61e1888f240a47c443b8433013a026c6da82512162255a6dac097013602646da8e6105ae398a902c3c3111e48061268fdaa3f715a42ee51f1812e026c21982f0a3db47ec8f891ed0056038c0c492010b6e21841af83d9035e24dc04e80990ade177c4b792038bc23db2900c02b01c606242db88aaa3f747b401580e3031216dc8fd51ff8a4e1b528fec6af05e947ee45583fd12dd47e62af84f4a3ef178c2e451f5813a026482351f38e4e1d2a8f8c0970132064c0f651ef812e02640f651ed8056038c0c485b7118547ae19386d8a3d315942bf51e78a4e1b6a8f2c05b0185478e12382490e3d478604982fd0f31477e2828443092a408425c476580d608dc3b251dd8a12110c3278494a3b702542838810a3b30c2c0fd8fcaa3af08dc12943c5878a47560ad838aa3a7081c1f181cea3a3044c8e7c20101e94736272874aa397044c8e4c20301e9471e70e84a51c2d471618882e3238708f416851c180a6022a8dfc6b917b546f603090b6920f467407a809907d9235e8dc88d708ca241a8dcc46708c223928d3d1a707a246e41008229082a0aa41c481e510e20fb28ddc32d084146e61b18414a34f08048d351b78d421a9c26551b58cf612728d9c115020e369a8d8c03b09a202a28d7c5c5096546b602e816ea3571e1405351a98cda0a4a8d3c5b3046146861009194a31f06ac215838d23420e340d5842b0402463c11851a58f1602a28d1c1f1023e06d28d0c41506c616cc1e840098a120c2407e84d101521e143e587f5096a12dc0048015223e06c415f5073a0e61e228cfcff7014d1be607c803b21ae18342ac81d90df1467604d831b01e9466e353869aa33303fc03e519787c210528cac3150835464e0998416a3231da43bd518f81be106a7d0c0691f4146360308036a31718a439b871ea3130d1c35a80b505e91f3617e83310f9a0aea8c3c2fd04720b5415e51839f760cca8bdc6d30669258e28c917a92bf081c1f1831b0825256e1f18f68929b0fc415a83e6927f16b423e493185da0424061490b880a0da41f348ed8c3218d2467c157070d221e132838490b71d6c3a54173824e073a0b6c173003a) (q (ReplayFast.packedGroup 6 0x248c3a5837f24ca1c7c6bf863b08ca254a77bd2911dee1284252861100ea182477f4ef78ca24a44304802900323bdc25186131df2068c2c58481252a11f277cc6111df13bde03a802900323bdc770858b090211f40d38613252b1ac40915293a1521d2c926c6a70ab538c601480190902418423e490185523a4244fc7392499194632880750052006444f92931c5e09fc7189297120211fc2999294a52f38c444f8075252638bc70c827f192201cc70580e901b64a5c15482ad045608c47028e1103b2107c21b90570e9613bc6d15297913e01d40d58e18a52b19fc4a04e31913e01d43048e30a52701d444f8e310c0a4a463288e2b82ee2512692c5670b19227e69284a10ca238ac44f928124ad227e25180e901b601cc0388df71c3a3834948823108560edc712838f113d4a461e68d729c57349425084a31c554a3e01480191c6b19dc2404e2ba50216b49488e351c56183c94752918b5a4a043028e2924ca181c3a54d259a4a16cc0bb4d258ca201bc692806f18aa25142d686050c0e348c13f928fa4ca1d2a943c06f00e6345417f8fa3855a345a328c5fb250d1936039806f1a963e8c6a64123804a00648f9816e82430bfc0328ffb247e1da4328864d0242048c3844deb834e03a406d80731d560ab46b9822b03d63b2420f81d920ae37aa946c7f70f8140661859018a51745041185289a28235ca943ce790bf94a161548e069ae703a406d8d72a5070ab470952818052006439287230902323a93fc89d0e9549f601d8f8aa4f33b7c920c4a11dad41de014801920ed48ae920800f092941ee07680db0abe01d466b90a89cf305dc03a806f122e39e46b5926b20f638642c58f3ea0f739e403a891700de35ac9358ee100e2393c0398e9d0a5614c429d853901d2063408d92790ef21dec3c087a30f0e1f640bd8ecf24fa377493f922b03ce41ec738527f80e201d472780731d3a036c03280191d7e0bfc19982d3018602fc2738edd012a20440f881e71ce149f603780751ad600f40748027015220640ec81db05a639c44ad922b1d620b5c75f527980de01d46b5803d00e2393c0c6807ca4eb00ec936d073015139e693684a5122e14ac298853b0a7249d40c5927902ee03a406d807500e601c40148019045608c40f2843708561aac2df87250e96259423f8e571d5224367748fd91cf11aae391874b0d621aac4865279a4ea062c93684a5122e14e40bb80e901b601d40388231086e49f40c68c9d1cae16fc2c29278a4fb245c93a80e90316036c11884370a7205dc03a827f1c6232442c785bf24f349e493dc6430e9549e6392817701d2036c0148019046210dc2c692778e9611fc4b2c6ad12c949d60d58177108145862b39160a4e7130c34c5271834e2102936c1ab24d949be2e985f8a4db01d448b806f00e6353c0388d350a5614ec07480db045608c42158d7703ee0e3c1858fd91a7a079c0f28d091a3e023c08d876ea4971ad405e84f8922f14e448b924aa4cf10ac118524b82ee2592923c685055a0aa43258d5f1a86469611b923e9f47069c2c585be923f110c8ee90210965245e251849f122e1d7c07480db00de247c6b48d739ae63d2a48fc0e901b6247c6b9c5b10461245e24f84a3122e01bc63291809a73110c259494f83e23e8a49dc5650af9247e0148019123d245e0148019122e247e33f8480922f23ac89748f184a218e2475c02900321ab4472c64308fd2096037808f012a209468184e71ad9236e7d085b1103d208e18682ff1ae61b946ad4177a34a1d0c0bb85af00ea01bc0148019104635ac923926a904701bc01480190946127c41148a3a4d635aa418c8a3113d05de4188177112f03a406d818b046120ce00a80051a7120c62db883082ef46940bb85b7106520f62528e5690671a0c41e88309047491c6b4452f907620f429886ad106505de3ad91a50e4201d4038806f004a00640c5874302ee492c2d7816f24de1d2c932827f0a5e14fc24f8d6a8a7f01bc6b4452f894a0634726427f80ea09fc25184a51c4d09fe03a806f1a3e127c68e41778b5e1d0c03780290032499c340926d090205dc470891724e624ea0bbc0290032469434084810e8601c403780650cf6247c411889711b62394475868304fe09f4478853f0a5e34bc6b4817902ee49c248fc5390d0601bc48f9273129d228e29c88a2a4e711946b4527188d2117c3b9526da34a1a043a1802900321204936926f8bfe2382936c07524d7128c2528ed2a4cf1d0c8d2926724d601cc0148019248e3a6a935c101031603a406d807500e601c425280411c7e3a740c684ff087e3824246822b03d61fac0ec8dc70f0e42b2934c7790fd21232933c07300de352a6ebcdd70151499601480190c861202931c6b30e9549860a08582907b20ec29c883ca4bf3efc3bc827f1021492e39983b5249549768018332a4b31cac924c6b90e9d469692491a524b146e68188286a34b03b407485f90b8216bc0c5872101b601d40388029003208c4115875b03b21d2c44e83cf24ba38740f581e50d02120492f8edf1ca2378473a8ed7007603e408f81f1094206dc46d87b32372469292fc06f1add4976038806f1ade496e0c68e50913b03b406d889ca4b31c843a18ee724af036c0769255a152157a924c5b72491494e927874aa4a30fdc7b6524f8032009c35886b504f149361b483aca2ef) (ReplayFast.packedGroup 6 0x12ac7658257094a01c403c80750956397409185e101fe0bfc35184890c960a0c7cb882b2446141c2878efb0d123c022c2c2db015512ae308889c89131a94342425780f2048409180db00ea01cc0388ed31c4e339472b8ea9034e07e412b8ef50202140424486130e9616141568ec705fe12ac140838d071e3ba440fc42b234d161603a80731d5208dc1548e8e895701d40398ea905fe01947eb8f971f9647840478eb91bd20ba47c4448980ea3bd42808101034e01d40398ea900e2395c07480db046208ac21581e51219095e03c8527094d01e612b84890316128c250812100f2184412bc4890316095c25184a10242161425588ff01d2036c3d68deb1d2208c421b838324a51eb607680db0f5a157a2c2c07524f2335492b448989461284091850b024203b406d807500e601bc032858503f2122493c8e9b103e157c92286f710523af432780ff2456000a40fc5b50d55122609084a1094612240d385b50955122609181210942128c12b858503f2142c244881f0a9e01e603c8e28903f207c039806509561eb47558003055a3b223d6c8ff215112ae94092571c51122609084a1094603b406d86ab0abe38a409084a10246178449184ab09111aae2d988408b1f17a440687ac895723fc03a80710e6a16ac2c384aa8b0b01c47268df30e8649c2255c1a7004a00640b7883506fe248c39a85810ac61c7a12bc4a30942048407680db00ea12ac12b81a70b6a156493c44aba5024a7471442578946128409082571dae01e46f5890089131d0c34282a904fb1a9432440798946128409080731d563b5c01280190b5a05ac0b783831d2208dc09184a3094204840388e5903f23b5c0398eab0a1607940f582ad1cf635ec764809100f2122491f425791fe03b406d8952824300a400c812108fa16c400c8029024211fc321864725361d0c037847d0b16161412b86510246178407680eb01b601d403885ad0b56156439a873909560f4421a867f0d9e163c6918d171a4e09f436989588b1f142c0398071094637dc7068e071c2638dc0fc823701fe0bfc32788271f2912ae09185e100ea01c40148019024211f42c285ab0e2e162c23f8647071109f6039806f1a2a193c69341218242162c94c41218b1e1164255929b0246095c2c7812104fa07e42858073055a1aac4b284eb09ce38347098e33012a110c03c49658c22369a355c4cd04fa07e4156861112ca384a13ec0710c2237da090c58f0246095c285929b0ca201cc03886ab24ae37dc70681f91a22369c2738e3308860ab4709809500f30bfc07f806500063f2c03c8fc902421254008827d0edd34463289257099a25949414435886a1d2a4b2c0f9007601cc706806509164a12355c06f0a1601c46918d1112ca137c27581f91a4233dc07680db0abe01bc0398d1500ca491437b8d271a2e47747e492268b1f048c12b850b2536128c2c784730d5617ec7a546ab80de25943238d13250e01c468881f9099a0194355877502063e8a3bac7750a891aae29e86aa92cb023c04a8cf709ce3482355c06f00e6345411b928700e234440fc80650f3620342f58f950da203b4075806f0c961ae43678d268b1f095c251929b00de4a1c3a1812300e234440fc80731a2a142c01480190902163c35586d10a7a1a1432582a92242344c24a8237001e3e52355c6510d5623ac2d692888d5716b44a0458f80520064240929b0e8603a406d85fb0a7225940d58231086e44ba12bd29b0ca2048c07480db00ea00a400c92a30b1e38bc3a182570bf614e429881ab046210dc355927684af01d40378d1f1c221d0c0388df503f2140408080731c16019401480191bf64a9c7e5879b0efa1eec7eb880704ae11fc26685450da21a1432582a9050608dc70242578c62191c702803f046e3efc12b828103160dd41c6838f07a210ac7114dfb8b8201d40378d1f1c2201c46fa81f90a0204040328dfb25531e6c40685e89c5b08dc1404dfb81b601d400c808f012a02446d18e2d1bf6079c27380c09c2301cc03a8e0b05fe0ab470852a781da01d404780951b4648bc716492380ea01c438c87130b55163e94d858b034e163c3a084590b06248a952c6b907ee3e0a951d2a30ca23bdc79652a39dee4a6c32880ed01b64a86944855ea5374a6c94fc651253b184492b529b80ea01bc94d858b1c33346470c84a31c394a6e94d92991c394a6e94d806f09464a6468c529b80ea386494cc1a30b1e184c39e85bea52f1c7494ac7170b55000e07f82ff10223e843bc800300f94a4667784a519c9491e11d8f949f9f09441be4eff860a3f3a77bc0ed01b613a4475855a9a7f1abc3a5448b85fe08dc16d90130156122c3c48fd7050533fe075806f004e0b4c1688d3f19f60b5467f4d3f85ae0b6c69f46518052006439287230901048e9488ef702461814307806f18da03b406d865112a742a42ad465180de31b483e458f8b163bfa091cef725221944037858f248e36346b8849f034e36142c589530c26048a923c60925213bfe4a981229b0313fc0378d811aae024c77cc6a30d4a491a6c0c06f0d461a943479247012a36024a9c58b24c923fe01280190e4e23fa48dd1f3004a0064897816e91ff1c940b748d7838e48f231dc8d711fe118c48d458f80de3bdc03a8d890b1e3bdc03780751ad61d0c9488d890c0e19440d38c67004a00642d6859702de)))) (q (q (ReplayFast.packedGroup 6 0x394408d80731d421dec3ce8779007a019401480191dca0254221876509123a2c75990770c8e15e423f8149029607641ba852b249e13d2407d29f0df11eee08d817c8eeb07e40be46f984ae128c2508ed70c22095c25080731d36128c76b8779101e03b406d807500de157c92286d10dee20a475e850d0c9e0c0c35e425781da036c03a82570eea335c37c926b1dbe184492a46f980f201c403a87751c9e095c0c6803d0df23b7c080882b0eea095c03c807100ea393c0c6811b007a1be476f81010f76182477081f90a0220843098cd7107a3afc21688270e9520f603a80731d3a01bc0328027064e0bfc42047bb84ae1dd403a8079007a01c4727818d0df23b7c080811b00e63a740378065004e1eec77081f90a02208441e8ebf05fe3f4c3bc88419022024c04780911d62377473882b305ce256a41ec77504ae01e403880751c9e063408d803d0df23b7c08087bb1dc207e4280882101d2036c216822f03b205f412b877500ea01e401e80711c9e063437c8edf0202046c3d28f550f3a1dfc0a48fbf0af241dc743482180e201d472780731d3a01941d18ecf06160e3c4108fae8f771dd403a825700f200f40388e4f031a1be476f85e102ee39e44a246f980e201d472780ed01d2036c03286110f6a15642af92451bba137c36886f71dc6023c07c8edd00fa3afc18185090ef21dec3c088110f0e1f640fc83351dc2107c37c458781b600a400c80c108fa07642c347b58ca203b48124775907a194403c8257055a00f403a813900e206ac44f8743055221040c6807b1cba391c71d89011caa1ed46d789650eea079c08e8e388f6b01c403a8073031a39040d5803d01b6019404782db0f6a076409e904b23ae397c3dd850123b11ed616d823705fe3ef44a9841f0f121eec7eb91d705020dd41c683d08eeb01c403a80731c820bfc328889f1cba06ac06d8065003225940f387751c721ed43d9809103e61f643cb852d09fa0ccc72d82d309ce030a4b2c0e901b60064114822b018213bc794477580e201d40398e4105fe03b40758065004e07640f38e39012207cc86881b7036a39142e083d3245e0b4472d82d305d213f47c8841f0ee92406038807500e639041548e3b046e0bfc3a181ab0ca203a406d8029003210ac4808229071a076414087c10f0e254c6d787750c862566277847e92a70b6c053490181d603a4215841322ce0f42420c7430356210241ec25700f224043a181ab107a0634420494185520e22491c32d084d20f603a8071107a3972480c89d113f03b406d84ab0c224a8244ec72521a9209e07580db0052006447583530d6a1acc23f4775a09a35ca326c1f72031161e2bc814884af01d4037807904ae35aa295c0db00320b9c05f4489812608ec3b4425780ea01bc0388d350236319c2448d73086e095c93f8d8684af35cc037807500e234d42158d7703ee01cc6a784331ac20bfc1c78257020614ac3b78fd9011e34f40f38d088a5701bc03a8c670a5614b44a086a3104d122603a806f035618440388d350c1236240fc8d870a02184c08d8257044201cc6a780db0b5a122469e80910b0e0ab46b081031fb21dbc6bb838d234d161e037807500e6353c17f82ad1ac1122603780751b0e07640398d4f18ce01940f38d090e96023c02180fd24ca35fc85682ad0f0a358417f881084af06ac039807500de353c0388d3501d2036c012904b045208ac6c48433085618440fc8d611aee361c17f8103071e14047ec876f1a7a208444f81ce8247010c0ed814882431c642c640798242095c0918079113a240213fcd250b7d01e6076825701b6048c2af807900de3184854412380f2048403a806f024635ac6b4849f1add069e35186e10e95048e09185e100e201e4037812104fe069c074825701b608c42158d31045607ac0f281d90866107c03a80730e863d2c2c385ab0e2e0fa415484890a1623fc48687750c9a246e24f8d52921b343424f8d0691ff357c24f8d648eeb023c03282ff01f633fc7c8448980ea01cc0378d4f1ac2342482b8d4484af01e4090812301d201d4038806f00ca17ec12b88ff091224346bf8d351a3e06ac308904d03f2361c80e85011a12023c02380fd09aa0ab46b082ff0eea404c36982d71b161a2c6ac490d891203a4038806f121a347469981a703f218448268d83203a16cc68380fd1b012436308843f093e142c24480ed01d603a4037806504fe20d40d381f9209a407468682ad1aca24343f984950c96193c8f88d8e921b023c17f80fb0f3523fe03c812100ea01bc6b58d69093e18446b7483580e201bc69987ad893e34da13fc06f04fe348a244c06f004a0064393872518aa069c0b7425780f2048403a807300de353c6a6849f1aa6183c037807318b603b406d929280f301d4039807904ae12942448e9d1c163ab40d386110f59122603c8075091220d447f860f121a335c3a5490d8c1e01d44868c910e9524360d3891a91ff20d4244812111fe240607680db0abe1bcc0d58f4b0f5a3c5c2c648ff80f241ea41ac48904ae129403c81210246178403a80711dbe38bc94881a70e860aa482685bf0b0e248c2d586490e6a4a243424827a2b24a22244c257094a01e403a8827091208dc25582a91d25209e12b84a5024203b406d8075104e49e2415c77900f912263a182ad0911209e376924c8913095c252807900ea) (q (ReplayFast.packedGroup 6 0xa023d0c10522291d962b485d882e708240b946f98c5600da377c75f0df519461f6841c8c77196c919452f81f2467c03e44ab826a175420b448b8a3649ba219c12d1fb90bbe353862d09821a6212bc75d1a7d08ce01e919881db082c20d40eb85920bca074c7710f8101e602d80be80df10fc27f91090f123f24246402980aa022a013c64f24710066038806f004e03ac12b80e901b601cc0148019046603b462b8d2b0356227c3d08d73045601e420f843303b234b41548d290e96415c321895919f103b607680db0052006425082ef0916156403c847f0f4249ea245c4a105de03b406d92550942122c177807909de1ed2245c4a105de03b406d9255094601c407480db00e6390c6d981ab055235cc11582ad1c7a107c0ec90571c910bbe0388651193508ce308802704ae01e4377802704ae01e4328904c80f301c441a84a109463962032c7250e4216fa013c23300f2009c07581390a5e01e4177818d00c90bbe013823300f203ac245861100f203ac1198027091601d403886090a7e01bc12b802700f203ac119848b0c120bbc6c2849f1b190bbe03c80eb0466009c37c848b0c261d2c12b850b03f201e401384ab01d608cc24585ad0e8601bc15688ff05de243404780fb0d4a18ec77c42ef81b601bc00c80c30d660ba435782ef0c761a146c18d571a86192c081809323491be624586f58d4e4132355c1e7018114be3a1827e8917434c09c8d2480cb08cc35540278916009c11980790a5e063494785ad00c914be075848b004e08cc01480190a5e16b471a452f8ca2227c154806f1a9201cc6a980e901b600a400c87a11ae608ac3a582ad083e07643218d6520ae11fc2778d0c891703ac3a1865109161e843a588eb0c861a12245c5ad0c2638c2032c6031075009e12b84ff094603ac01380650ca200a400c8d730f42122c93d847e891710ac219865100e601bc3a588eb09de13943588cfd1a02341468587430d0a040c17f81f7071e02543258fb080cb009c12b84a301d6184c304806509fe1944039806f0e860aa43a588eb09de139432182ad0d0a33f46878cfb1a02342c32581f9046e040c17f80951f2901963098029003211fc328927a804f095c119807901d6010c37a86f90b5a03f427f84a30ca203a406d807300de01940148019004e35cc11587a1086607643a588eb0a5e190c23f84cd0d6a02a482c87891f921d0c342864b076e1254418844302f235446b1848b1a8d1be63b286f901d619443dac74b0f4310dc6b947658052006427288e48df303ac11985ad0deb027c3288029003211f437a90d30c26473237ad2650052006423e852709e9161e2e981d08a7f1c3c38585aa8a570e344af44ab80e601bc48d8d4c846706ac075414b8c0a4952075c07901d6062c037825700e2052c6978c99094612ac92d414b80f203ac0c6814b00de318412b853f093e4a746b7414b80de03ac03c818d18c2062c03984ab1ade14ac0a588970c261d2c41382b2829701cc03780eb00f206346a5818b18c212ac6b7852b1a8208dc119802900321bd42c3847f0c86052a37ac06f01d601e40c68c610c261d2c377c5ad24c9161e0758079031a1334412811b0316095c07480db00de019411581d9029613bc2728d031ada03f405484432015052e075807900de0634630814a895703b407480db09561844945855e8a5703ac83b852b0b5a225a295c0190052191c23f86a700de03ac03c818d18c23ca40a5d14100e601bc0758079031a352c63080710e9610c40a5423380e601bc0758079031a352c630818b01d2036c0388043009601246818d691a8214ac835874b1ade184c11884310ebe052e1d18d67071e20c2075c25700f201c4037814b1a5e046c3778d6f093e13fc6b486f903f21e846ad86f5046613342c3806f029601e40388d2f02361bbc6b7825709fe127c6b486f903f21e846ad87650f4a1e743c380731a96318407580db00ca1ed493290771a8208dc3b484431ada139c87b8d0301fa02ac7d082d310460d4a3dac06f00e234bc08d80e901b615e40a481d90b5a16c4115423380de052c03c80711a5e046c3778d6f04ae13fc24f8d690df207e43d08d5b0eca1e943ce8c6101d2036c014801908fa11fc2bc86430c8e43dc6a080490292076411985bb0451161e3b287a50f3a052c03782570dde35bc24f8d6900f201c4697811b011e00044128d03099a161a3d0c06f00e234bc0398d4b0052006417f81031f42236c41284cd08f91be60a5806f04ae1bbc37c8d6e8ecb052c03782570dde35bc03c80711a5e046c3ba86f99ae2182448b8e2a8deb01241528d408ddf01bc0a58c61253914ae77b80ed01b613ac2ac817ba2b2156a0a5c14b01fe03e412b84a3094205ec7608ebd0f6a37520bdc0ed01b605ec37b902882f7095c2518cdb02f61bbc37a874a82f701d412b84a324f2052c07c8de100f201c4728811b00e63a8466d803d01d6036c1528e8b046e05ec27790f706a602f4826823282f7036c014801908fe030c2c3863105a61e843de8254829701e401e807d0ef21e8c3bd8257094601e403980710df2203c7288ea1023605ec768814b0a5618243ba8ee68a5701e412b84a300e2394408d86510f3a1e1c01e802900321d9423e847f0af2190c29581488ecb133427284e71bc202a4295c1d904661226218874a829701e412b84a300e2) (ReplayFast.packedGroup 6 0x4b5e0e392d722754b862b392df84a24b6a96ed25114a14b6e1be837702721c1496cd2b30b194b5e2fb8870a5ab096c1358036a5a719e462352d18aca1c22967d2a315d54b3624d8670a4ef1ce493b52cb8d5a13e2964c5710c524162963c57123154b162f189e0a5871cb486b52c1896a4afe3fa8784976b119c2328bb4a57b17843a9509b80ba426a95dc6ff0b914ae629a8602a56f050468952b587e246ea959c4590c6d4ac63568484a55f19ec53552ad84a24aae1bb87050c694a9e29c85fca54709441bb52a188ca24ea94fc14109614a760e3921e9b1715941c486490272362a94dc0f10ab13e062568f80a53315c438f5293835a359236cc32d0db14a3e0b0827707114a2e29a8531177d4a2692d928780b607b2942c3551cf521c61f6887107d14a0e0a08378a50305041be527f86220f9a93dd225152949e629a8f0ca4ef0ef47bd527187724552937c141138149962309260a4b707b408380c2a4af158c2be51c7880a471a92ac01f006a11f2929cbf508c22f3a927c46f0c911f0e396875087ff1f0c1ff524d8cfe1d8a8fcc097013a036407391f8804702640119216a48b47641f35243822a3de291cc62504ba1922915c09f09b9489e29a853915554896396874ea43f475c10083e8a42f0fa41f5809b23b147de04c809b07d547d606c80e3046147c629984dca3b30dbc1b880369c5338a42d551d783da041c11851d18a6a1b528e6c6811861471e39c88349f5f3ebc1bb51b78e0a0dda8d4c6fd0ea1469e30b8634906f027c41b519f87e248f226cc535014a13628ccc5350db545ee35b86d6a2e71ae48adc32d0dad454616d837ca29f178c92c513f835a3b1a88ac4591a4943ae0c485aaa1af178c3a950d5963e2e5c1fb8c32a1a72a147698b22a1a312c459150cd817211d427c50ad8e4a42663569140a1131c6c1f3507b86d2259283bc13d2049417e05281dea0b31cd438f504d86d2103c1f350258b6227ca80ec56920330184809c05d0b19403e0d6914ea01b0fdc2104d318d5e34c2805c41b07cd3f4e19384269f8b11942be4fc380c2120275cc2911d713ef638083769f5f0d541f34fa38aca3e0a7c6c34511713e0e233857c9eaf041c05f4997827e265a723c1d11c8e0faa78bc73307760e9278ac3f11ee93c061a7843a9df71cdc1d44ef98baa1c7a77bc0ef04513bd61288d2a9dc70d3c3774edb80b2031a769c25122f13b2e12892169d93071c3a5870f0bb13b1e1b4840507d13ae639b88349d67029426d4eb180b20302749c3571cf53a3e747837a9d230d14179442587da0f9c0d683f103be109404f832705e93a3e38385809cb7051472d4e7b849a0dda73cc5110a3a1bea72fc577039a176272dc4670b05395629884d69c9f14c43014e4984d20bca694c4471a51391e0e890cc9c8b0da420883e69c871cac6214e4187da38f61f3820703a138ee05d82f49c73024404791329c6f14442af4e3381e2106a718c24d0c7138be23a913e9c570edc1d14e2981e20622713c31b1c47081c20c4e13835a3fba708c033004205ba706c35706f5382e3908e078eb21d2a702c571006d37ee1a282f89bef1cb41fb8750841f083c07a4df58e6a19c26f9c1af1fdd37ae0a28ff09bd30fc43a84db3874e36be102812d03a1363e08a855e9b1b15946a24d8b88b21602693c3411a4d3626398871e9b0f471c68c4d85953e0fdc547497d828a05044be4d83806e0dc46c0c5730e3d35fe2b288be9af715cc0c2915e9ae71c448544d6b82064032242c721090935962b291f69ac71d7c1a482a90875358638883e89abf0d1c17c485b8e42216a6acc0ef0461355e1fa8b629aa30d0417c4d4980c213e26a3c145096135160a2857e9a8711dc13a86489a7f290c0a28c1c9a7b1ae47c14d3783fa03d2698c3490ddd34b60a2837892e705040a289729a5705141be4d2984d21922693c26905f1348e0a2858291eb006447a4d218a72180a68fc12702e134760fe822e9a2f0d0c17c4d158d021d8a689c57f1a231c1c1bc4d0f82024222686c26b21311fee0f987fa9a1707cc7c64d098202490a683c08f244d3416231892c9a03040c8bd4cff80d6476267ec1f91ead33ee281900e81d71aa40754cf98226417a091c11d02451616022858498ab07d491249658e4a47d24acc03f23ad254e07e90ac92a30c548e8494581fa43aa48ec5051ff117b60fd85ec923701b47e1491780763f12245c2090915161e1048586921b0c848d44909841a419a480c20321ad23fe1e1915a903303e440c48eb86c60f9a473c6a522a1174610485d091cb055c76d483186323c52415c6a310621a944a8882b0d5221cc128808f01260b8443948db8cf2127244fc64f0ecd225e0e385da9113071c440c5d90e3a0fb243fc09101263fba436c52310770c7407a4831905620ec418912b10fd20c6415883b0b5a21b444086a5012a023c41888e6910345cc41d486d811e024c35486a510da20f448e487f811e024c35486a510de20f449e484182720df241dc6a510761a9c484483b90821aa441d48418126023c41ec25105c120ee353886a906b0da41d2482b90560254047887f0d462224418c53309b120ae3538880905346dc34d482781fe1d9e4198766904b148c411c20d0bf1208611d921e901f01740b847bd95622eec0a28a1c8a5f00ec29745d1826a17423dac2370616))) (q (ReplayFast.packedGroup 6 0x3be41f653738c4e4dca12ac2db002a001c3e087870ee2161412a861b08ba18ca879c3b121e52ea62a784f096731b0c88b4aff97522ce41fe8afe913f143444f543181f20202a17c5e325761d3aa16c95710ee0944447542ba61205a2a14c11f036d509e8f182d0a84b081c1f19106a84717040e85421889611faa0fd1e31ed10cc68018330a83b0c2c408541b807601faa0cc0dd01e2156aa0bc0a51305504600e9410a82b08240e75413812602446db40d78606035a3e6c23905aa1f32a08c03308fd503e01a803306e641b27c8c09305fa0b547c8540d8c9608dc141540b8d52382aa04c10d03fe08c2a03c1ff23ad50160868230a807003ca00c0151f294f2635293c8a7ff10ec9fec74705e54fee91b82b2a7f31abc17953f7879a3c029fac4c30bb9497607f925d01014fce27e8542a7e3018413c53efa66600dc0a68386a7db05947b953eb8a36132a9f4c6a710b528d615a90a4943328d450c53e7868203aa9f2c26d27c528de26485d6946b4f9c51b8a390cf628d435c884927c94f9e3418a3890c30fc443053e5947219ec1e7875b146a10ec1f88d3d0d0628da1d7c3af1ee54f8e1d790f2a7c3040c2808f90a7bf01849a9455d89c615729eec6af2281209e17f88269f6b07f404c81151f694f6e87b8228a7b307f40e753d7820640ba7d2c2011f494f560f481d0a013019c80453d38cc23c923edc8070fb54f460fc87baa79f026c18c80f4a79b1414221848c84930b4412486988b0f04b42c353cb83f20602995c60526554f26310869aa78f03fc04053c58c4e44c29e1c4ad0d314f061ac83d8a77f1c6c38983a8a323464404048e180322382475c2c911d54ef635981210c914eee89882c9211144c635491309a1313fc6844d01860634029b9c6a326e5443605e910c9a871ad46a151578d62455a2c2c0fb0b0937163538dc4a4bf01ac92f50fd83e643f27e3c64f23ba3f1c14253b9894a010403f53b78f8a1dfc03e80050505253e048894ea2a345442134347868e0ce407a53b580a2022a9d9c367070d4ec608a8fe0a75f15949d6c13f0afd4eae18b91ca9abf02c46af53a98d3620c433853a7812e027427b53a5813202742ee53a392c643d427853a1830a0ea29cfc3a7052e0eb29cec5070b8a34e29cdd32d26714e6638e915c8e2b1c5438b81368047026404d80e301ca433c011539787ea2a5a9cac29b07594e4e38d8713074d4e46145824a8cd719ac38f538f8aca16029c6c20d08314e2e2eb85dd2226082407a5341a3b24d02990c47926414e26100914282b347bc0ac91f4a6833c3c9a080369ab3037c6ac538783fa105a9c2c05f02dd4e0e1b68416a6934d245d65381806e070c90b537f8ae2115a94cc73925313c6613b8f18a6fb0804438537b8d8e1a6a9bcc5ef06954dde16a8420a6eb11c42b5858ca6e71b0c34d4d818e6a36029b8c201267608c29b7c09901360fb29a9c09d26a54db62fc848b26d708341f45369838605440f64a4d87ee0fd45265367a65a47b29b2c5e106954d8e0ab823092d707144b551ed8ade47b29b0d0490bb54d7e18883170d354d7618882d0a537037494d535b98424d6649d8c3292a7011c4a9535786c60e1a9aac205025a06229a9c447006d4d461a482f8a69f114c26546e58c421b9298ac7531eda4c529a6c3f122b91f8618383d50fc14d2e0de81ff026d4d265b783f3165d4d1e1fa8422a68b0d848f65343897e13c20e0c1c10bb14d060a981c3026e066c90f4f199e324ccc9a053278e6e4cb438f5313a6264c9a9a0c151070d2bb61fa8aeca67f00f403f533d888a4cca99dc0df01ba106299cc7391b014cde34f86c705a14cd60a88036a6670d941b38036a64311c4990532d86d64cb2998c3930e3d4cbe2cf85930e3d1b96372869aa65b0db401b532b8a2a1562001c06b00054c860b29320a653080c8eb532796760ff45805325838a1772991c3f50ea54c86471838906ca00da98fc53109b94c760b2838aa6371ce42b9836d0e3d3dee39c8f7aa633060c1d1531782ae0e2a98ac72b16512cce59983fd15f14c4e1fb83f515e94c462e291dea61f061c8af530d87ea0f5a985cb970bc62e725fecbdd0a622ff2984c12902561c7a983c0e101e208c2107c217041d4c161008418914f477c77746e58c421aa434f851d04d20bcc37288a6a44b1d0c76b4d0b8476342a694c3f51a791b6e29986da92d715dc2ec48a785e619dc79848818c421aa4164869b114e25ac0e3888107d60c8c10690ce92d725ac6944abd957a14c455a496b8d520b2405e826905ed229e31086a905921a6c34f809d0d6e242c72c9305038e22041f5885b0bc23d244b59225114d4c16694872325ea0b2431086a90d3e1a6c28e8e59017a426417b86470abe13e2694c2c90c421aa434f869b0a3a34a426550c7880e431a981c1bf07d54bd63548f289cb302c41a382f49caf00ac97a44e189c21d2a699ce591a66128c72b5301838e1772297c2db0a5d4bfe06f80dd08354bf618f82b2a5f72a241288ae4920f15342aa8906a5f34b541c252f78ae2115422b4baf88ce2eba97ac01b02de47ba979c5ef22754bc6545825115d14bbe14c83a8a5db0fdc8dd4baf88ca2eda2a8c46708ca2eba2a4c5510a9203d23f0c11d0fc14bae39a871f0df318a437c52e9838e0fa2973c46d0b194b960d68f7ca5c70edc780c75f1e01) (q (ReplayFast.packedGroup 6 0x4641e983e31b26171462a87b70ffa12e2878d0f118a9542e281830f1f953f8618b8fe0a09f066c7e04fd99f2e20823c8d5110f22413c6d38fd91b4603c42528da11e4a196ca858daa8f23413c6d387910a0236a47ec95178b2a368a3c8d04f1b4e5464a8b93491b2e07bc6ab81fd040233dc6c98d9f01220c2c3c8551982025442a8bd5110c963f646d181ef01e2546424e8963088a36946d080952a2d54669a48d9706165462a8bc04120113f667ec9516aa3b127c85e4fd9a09e369c27f93491b2e355c0fe820119ee364c6cf81011fb1546e1c787b4a09f413ca8855198402367aa8bc1ff1b21413e07880dd2a16413c6d546eb8dd6157aa8ac9631b49544e07f9510872b0e546cf55119aae33daa87c7e50fdd542ea7e81ff03fa08046c88d931b3e4d246ce8d97055a542c7ec550d8b3a368aa85c0ff1b350a6e14d8d9caa130404804550789fa541622084b4aa070a746cd55019b3653a61568d9c8d8336ac36985030206192c17d859d1b2201a40fb82871b2e0c646cc91e110161b043a69434850f07dc034838f23723f2c3b78fd700220a1a8dcc00b001a46e27afc6d302060bec18f831b1b2e36641538d951dfe3d7ca7454ff812608ec91f501785f60c4c18a8d971b3e08ec1c782870f52405a6b5c6d31ad553f6286850f1b4650d62ca8da8a0eb06246c842bb85fa0b54a1a907505754ce618f8c71006204cca7e871f26721cd414954fd80620c7c3328395052553ee3698332a1c7438c6ce54f99b3a0a5c6ca54f78fde1fc47aa8f9702fa004414154f5894618146d3518da0da463282ac23705fe040c291851d1b52369404a84ff00da53ac9e687f11f923e5c7e5828103f207d41c68d9120aa364aa79d4eb1b36040c01f80810ef21fa4a6c8dab0a3a4f346d254f1821a46cc67b94eb007e53b2a77cba30c9e1fc47cb923aa9db040404054eb8946127c67b90631b4153a616a833287370e6c6ce4395872a3672923c093248d0a9ea7282a6a9cf005401354e582060c34251889ea9c70b5440b54e189be3682153ccf7054e3672a6fcd910b4a36a20d9c001001a06ca2c3c4cd29be367c0f981f71b2636442c3821f0915537e06580d103de31c485a848908321b4434a83d30a86366487c8800a9bb06646ce54db852e3672a6ccd9b0606040c251889f29af365c9a4c29f1b39468e0cf8d9ca0230c8ca6541999f3e06640968d9303e6367c21592ff103d40060138da29aaf0ac46ce4ba38c9e10fc286849496d3169446d8da90abe143c3a681fb20212d9630485aa966f405c80091a296571abc1a29488964f355c5d04aff95fe2da41f98b2a95fb2c9c5d183f316c92bc65788afd07fa2cda578c3f707ea2bc2579caff07ee0fd45794a578b36164438f4a4d949a294c1f98a56a6274c4c9a454d59716286c0a28aa8a9a7351c59754d192fa2762a67c5a90e3d5336996915ca8c7016c391872528c54fce26793f3100252ae3fb84b482e3017c0b85463888e518a9f9c4cf27e55156a5582f6945318442df4a0f80b65152504c4470901265e1f6820707cd25de4bb8a29028228224bec97d132e283aa65c71b0d261942a64c345298f093407554c58bf24d8407a54c38266073aa60c11127692bb61fb8aec96ab2c645aa83f3171952fe00f94bd806a1202a5dc56720b152e60b291eea96f055c8f754b5813a026c85754b3814a05140f154b18d6211cc9d34d278d66349aa57c09b26de1c6c9b991faa193025c04d90c8a957006c01694aa9b6b0394071841d1b6952b604b809b208952ae1a28278a6c3039c071809d01324d826ffc2d905ae37faa54c6a910cd0ade8b882b6a463027404d9230a3fb025c04d91fca94f430434e4e15831a3852a4fc6b123f1432e04d8099219536d66da949ea3f7039c072809d013647eaa52c58b0901528e22194a18a0a1252a4fc097013647dc050834122521d1c17a4db5813602641db83eb1b6945c604d809922e1409e48d902718a952764b190f509e9526e01a803306e54b662b1870325b152661329316a92f1abc242412188e604848ab5495806615d4a0ac5dd282a175aa49c2e5062a0fb410380f4a92300dc0e69216897712ec2f885d6a91f188401982c906e244c485883ed0a3a0734265548d81360274858548b859203ac17b81090181522613282f2a90f0d7409d8378a90b0c8c34d50978a3a425aa41c9eb0a6a2732a40cff7103151eea3d8acaa8ff128c657547d8ce21a12a3dc467157d51e60ec8dd6a8ef040407f8cce82ff046c0bf5475838e3b1aa39c083205740ac9e6547189c6042c288855aa8df0944476546d8592242a51dc29d0875286650c8a3aa8d70c3417f8cd0a8d308dca33c2ff050551961548c60a8c7139c241546189d6446a6ebc0fd279a13446eb545f8f0e02a2a2ec2930565516e0fb87baa77304049dc545989a2343a9bdc70d0e924deaa2bca39028a3042a2ac7230e4a41c2a29c3b7074951464ca825113e5513e5168141141951364fb814115c9035e08180d687ff0c2c1c783ff05090eb639b83aca8971cb41fe8750a8931aa4a23c6270d3551160fe87eca8870f3c894544181620be20b9c5dd02e6175aa1fc2c507d9427e00f909ea87b03fc7df543b821a08aa9cdd39b006d4eae29193aaa873130c44b536b84124daaa1bc56f269d50d61988fbea8670ff41af83d69df3) (ReplayFast.packedGroup 6 0xc346d180d50c9e14342d0865f1b36544c331838f0cd2367a32fc5a1061a368c9a48d970c9e04c46c88311202e36622d0c30d1b464d246cb864f0262364408c802500561e4432f85a101ee5464a8985a501ea369c6cd838f0a2a14446cf8d9d1b5236942149091204d16861868da30a1a4d246cb864f026236440f8809100d203543cc879b1f2e1fcc2d04663861a368c28681311b2207c406a80912692365c3278fb08cbf0c346d1850d2692365c32781311b2207c404880d5071a3ec42d2c30d1b4604c46c88119004a00ac3c880f72a3203d46d385150a2236a467e8da486a304c46c8809103e2046406a876e861b169433381311b2200cc638830d03f207c46d48d930a3e0d42186c0d50cc6169432581311b220c341c78d9f0cd2169432f8657061a0e34019801d004a00ac018879118e219be6c1841c8cd30c5418d8d9b1b32544c92346638b4a0c341c681311b2200cc00e8025005600c43c88c7129fa36746d5890d0cd2198c6cb838f1b3e0c8c2158d83082519ae6cf919d1b3119660988d91004a00ac3c8865881073d543bf80828cb340e408b8d9f203e0e3c6cb45a580661274186838d0262364406a8119006203cc07084fb0a3e146428982931b5236946d38d9703f20254a8c838f1b3e36747d0818b103d0c360988d9101aa046418684fb0a3e14642898da91b4a369c0fc80952a321dba186d5110b4a366c32c8da7006615cc24e81311b2204643c88c710b2a36a40fc81811eaa0c340c58d9d236618447e0855f0ab210dc862430daa26192c0988d9101aa31c49db8d97061a19b40998dab1b26143c4a746678cc2365a32cd4352a3200cc24e864b0ae604c46c880d5023231c40fc85010ede02448dc8d931b2e04cc18645a98b520202328d3c70b53001414045a58262364408c80330b4a0c4c18a83111b2e367c6cc849d0c96483c2d3c7a910411696012802b0f220fbe08980f486a304cc09a8f5285e3147c28c8da90b8a369216ac7b11fae08ec0ccc38f050104c60cc81311b560c846cb8351063a366418b8d9b0646367c7c98d9d071a04b46c983d52a2604bc1f782a91b2a0bc416a8a4d0f990d460cc81311b560c846cb812d1b260c8c6cf831d1b320f5411d80d50b4904c60cc81311b360c441898d991b2e0d443e085a70c963bfa2d3c3510f8206640988d9b0626365c1888d99047640040cc80f3006612721a8c12d1b2606640988d9b062a367c1888d9907aa0c4c6cb823b01aa43e2098d50d0262365c6ab8cf700ce04b46c98199063e367c18c8d9907aa544c06f81190f2214343fd81d906a2107c8738d9c86a3544c3e694f88263544c2cc8da90a1e0d44035812d1b26024406a8fcb1f921e647cb81311b46193c2d0c5a7004d04c60cc80f3026204bc0198c711ea50d46096829b9b2607d425c4199aa1a0d446d5802b004a1e440cc80f50536365c06a85a08b4f005424a45a181ee355c8d9848fa9d6227c67b43518f2216846cf812d026204bc63883510e3e0614a654351833216a436786d118e21e44096812f026216846cf848f1b4a00ac01280f501ee364c06a81190742107420d83d3083e0d446cd83350faa1ebc62a85a71b5116a66388791025a04bc09885a11b3e123c6d2864b220a16a46d1448f8d221a54247871e8b5300ac0128791033203d407b85a11b3e0a6c6cb812d1b26035408c8505097201ac04881f51f621e5c1c687b321e1123e1d08650833306646ab8cf701fe54020ccc5a11b3e123c6ce83970331123e27d829b1b2e01ac0968d930122035400e87991f961e6c7cb8fc90ffa16a46d5848f0a3214446d18da70c9e539c070881b19ee0674045448f825a364c04880d509f60a6c6cb806b0f361ff42d4848e897316646d4448f9b4a36ac27d809101aa01ac3cd87fd1f963f243cc880b11ce12e42e28da90a3e14546d18da70c9e110c35e848f0a6612d225cc4fb0066007425c84b70882133423f8da08b5313ec29085230a3a368c6d48da50b8a3fe22d2d0f90f8116862d085a90bda04b46c9829b1b2e04bc09885a500d631c42d3871f0d26199a2d4c5a10bda04b46c9809101aa07cc14d8d9700d604bc09885a50f361ff432c87b3023231c46d4866b1b4a171462a83d51b321a4c38f84b9088616a46d1466b9b2601ac34a86679a1636622d2cc710b4a36a428585071b46369434894ce8b4b31c42d28da30cce14146d246678d22169c38f46598b4217b40968d9303e60a6c6cb806b012204c409780d500661e5c32c8da90cce13fc2d28da28ccf16840968d9303e6024406a829b1b2e01ac2f68797005600943c884fb0ccb46cc07a465998e2142c6d19105246517b6012802b0f2203dca8c80f50a2e369a2d0c12d1b260a6c6cb802500561e446d585a101ee546407a8da70a2614542888da31b5236942e291dd2a1e17b22d0cdab025a364c0f9829b1b2e01ac04880d50b423f2c7e4859d1b46193ca0084948b4304bc096850f0a1a36a42d08da285370e6c14d4395853a5362186c6670cde1c7a14dc131025e00c41498c710e6a196438f40d585f60c346d5803101aa0a6c32e82928537035414d8d9b06020e52186c0d50606540a182c6650cd503566cb830b1b3e0bfc6cd802b01aa00944a840d59b2e0bfc6cd830b1b3e0bec7d2830d1b5614746d285211b46110c2918da9060a36641858d9f01aa))))) (q (q (q (ReplayFast.packedGroup 6 0x365c17f8d5719ee544c03380250f223e547d88005071a0e3c7c583211b2112566cf81f703f6537a247c2851b46258c3258dab091e367c1428da305365404a8993491b2e0bfc1438d910b4611342898d5719ee31c47a98495276e1f945b44495804a1e440c5818907263672247c2851b46144c14d80752a024d246cb95130f2246746cc89630c9653fc214c59d054f16546c881f91b510a6e27d82851b4601d43c894fd1b560a6c6d485010a0e369c6d28fb712c61b24814429baa2e0a1624780250f220a141c6829b1b22066c0c4429b854e0a142148d9f1aae33dca8093491b2e0bfc14d8da706a2544c3b3879103f236a46ce94f50356499a0bcc38d004a1e440c5817920e90a1614d8da71aae33dca8095132692365c17f8351061a36ac3b384a11b420a143e487e31f8e369428890e107dd0d463278350891f14142858da51b520a6c6d385151aae33dc24784a129ea53842ac448f8536369ca8093491b2e0bfc6ab8cf72a26227c1a8c30d1b550a9ea8093491b2e0bfca8982a71b5614341a842a785360c346d3429b890e54049a48d9705fe355c67b95130f22539415384a309fe36ac3b3864b0536366404d831d01ea01c46c8848f092a02542d0448f83ee169c6cf429ba692365c6ab8cf72a020bfc27f951309461d9c32594e51b56121c153848f1b3e0c8c2c385a71b2243bc04c829a8b4f31c40fc8da9034e42d22c3d3491b2e024c27f8d5719ee128ca8082ff2a2612560338794891f4d246cb823b012613fc6ab8cf70946540417f951300ce1e5427f8d5719ee128ca8093491b2e0bfc21482810f923ea43bc93c7000e43ea214c1f71b220e34a6e4403860618447e0841f066a1b442ab84cd09690fbe26f855a872b128ca76432183160622153cda31b2e0a9c6ca83951b565394a8842a785fe01b4a8c84fb054e36ac28e85231b4a36a404a844329d63e9c012879103f236446ab8cf7279a1fc43f98f970f0602142d4818b06410e56193905529e633da190c38d03110c66310864884fb196c792863b0d0a114413e4317833e06242c9859f26610c3608a86e30a2e40a2182c4450c750b5622184948263105c6c940d5822e3f82012c30d1b460b546c980250a16141427f8da91b4a369c2e98f20804b0094015879107de36a418b83191b56148c07a91b3062e0c646d5865f07de36a420183051b2e0c346d181311b2201a406a80250056355c9d594eb19ee366c3ca83210fe21fcc7cb87830ca205e40424321861a368c1828d9729d600ac01283191b560fbc6d493ab1b36355c67b88270c9604c46c880d500d20c5c201865f0f2a07dc6cf90b50dba1e4429180f505aa364c01993cd091a369400a85d30b0e132a18cc31707de36a401282d51b260c646cd903f1b4e0c346d183051b2e100c06a8d57091d0c661868da3060a365c1f78da9062e00940158d57206e33dca728da6862f0c146cb830d1b4604c46c880d506320c5c1908dab0c9e0a1c6cf83150636366c6cc8f5f1dfe369c3e487f323ba2e8c6d28f1d1b410c5e07983051b2e0fbc6d4830d1b4604c46c8811901965464a898da71b36196418b8311030236ac6cc87ab0c9e3f62190c3051b2e04c46c880d502320c8c18e8d9f1b3207dc1c7902c86330c146cb83ef1b520b546c981311b22035408c85d31b4a025418c83211b560c8c6cf81f720290c8616a8d9307de36a42e98da50b820c146cb830d1b46193c8ef431981e60fbc6d481311b22046406595192a26369c6cd865903021e943fb82d51b260c346d185c10ba624746d243059aae33dc18283131b36544c0988d91063e367c0fb83191b32024c1908dab01be0fbc6d482d51b260c346d180d502323e840c5904b29b207147908da6860b0fbc6d482d51b2604d409981311b22035408c803118e2100c1ca8dab060a197c149838d0ede07dc99c8d9e872b10a41508cf7061a0e546d145a58bf61502214c3ef1b52009401590371b4d100e012802b0f2203dca8c80f50a2a369a1f7d4d70cc6366c1868da30bda36ac3278429026236443c8840307de16941c6838f21c6367a214c1311b22046418883151b32367c1c785a72795100e2f68dab0cc6366c16a8d930262364408c83d3038610a418a8d9f071e100c3ef93ca8853198c6cd8113061a368c2f68dab0c9e04c46c881f905aa364c06a80250f220fbca8c85a51b4e0e3c7da8d9f1b3a3694214891b0452062ca7b45ed8cc6366c0988d9103f20b546c980d502321e4418b85ed0cbe3e843b7818b071a0e3c6cf842d0226104c0e1822886a3193c1a84663aa260fbe0988d9103f20c346d180d506a2193c6d583ef0cbf024c04a8d990b431a546d243ef8262364406a81f91b3a0b546c9813302323e843b7818b071a0e3c3a18d9f085625041e84351a242500c24a42d585aa16846d5802500561e4418b85ed07de16846d581311b2207c4048830d1b4601a406a84fb0a3a145c3cd8da51b4e1fcc22194eb09190b560988d9118e21e440d687150b4236ac6cd82d506a20e349a48d97071e367c01580250066007401890110cdd0d466cd82d5061a368c012802b0f22197c6cd951306a1197e27d84ff0cc90b56a8985a11b564d246cb81311b2207c41868da301aa04643c88323063a367c6cc838f07aa0b541a881bb0a1613fc2e08da91b4e18147ef45a1a692365c0988d9103e2) (ReplayFast.packedGroup 6 0x3bf485746e9976a2efc2318be28dbf1ba436f874a944b044c9ed429b8c420aec35883191b8a0164173829a941701d499e4a0580be38442404991803e00c40b5497781be3bda4afc383235925064bb8941027e05144c8494193a604f4563491d820e031248dc05b216d24361f983fd16f5227e28884ca904f141c8d74821872a13fc934481b80ba01640f6480d81b2038c11747fd85163dea3f8c12b1c091f961de828f08164c623f1c2c9291e220472047df8d52216a3e9c6af225d1f3689e827307351f2e09381d08f8f049c0fe81d08f8b041c3dbc05701810ed61da8f728f6b1d748c047ab8e4e4ccc38f47a98d3e0bdc28e922e8f371a8c35483528f2f1a9c9394795806a0b4418e82ee8f2318bc15d478b9ab63b042528ebc8edf0694a60476787924c5a38ac6a905920bda364c6ad22b1198e0b086628d831abc1338dfa8d7f1b0c9e2466f8d8e42ea335d333071119a623a858c8ccf4f8c02e83ae87670d841d98f7a8ccb1ad417c466384e2459a32fc033004205a232cc659027e05045054659945604f456446518ca2289409e8ac08ca304fc0a08a048bdb2a2c542853514e517ae04e851b239116a6521813d15d1169e3a3843a8b47394470e818d1add16869cc915e8b0f07f4a1d452b8412105a25cc369270512de8ae836906da4e1a259c1fb27c112561a4843a8927189c310868489231d6c51d8f16891f07f4115442b8d5e1ad42ad44298d46239ca10869888070d9c0a8916887371acc32443518ebe47ca190c6b727910bc622c8e30857f1aa4164869e8577130c87242a784e2059c1c4429b817e042c2b04297806e3c3c97340db81b6490c08a93df09e90a163a3823b89e213dc0ddc10b017d06ce05c847509ed06ae28081fb1021066619191ce82f3049c9ea40cd8a0203f426885c5036e1edc3d987fd0f1612cc00380a8804b016c9a940158d9e147434f4011812e02e49c0400d897a002e3539116800b535c6ce800505fe0ab46cd4005800a002c0068da323661404a1a400d800a13fc8d9400ba9ae002c6ce842b1aae33dc3c880251b2a08dc00280f701be002c06687791f520a041c6800d0f9653a46cd82bb1b320a0c00a8d910022257c92f81f11b2500360128d95046e03343bc8fa905023674005800501ee355c67b806702f22044215800c819b00946ca82371aae33dc01f800b002a364400280f701c231c46ce91b3022604c41ca8d9b1b42368c21484451e4a16443258f53247e463c8dc402585523672006c093012200346cc8d930a560a02008c0151b22001407b8d5719ee024c04880cd1b32364c29587c68017001407b8d5719ee019c00a8d911b3e07dc0058fcb1fae3ecc0128d97071e0664008920e804b00546c88d9f03ee355c67b8067000a03dc00588110ef206cc6d08d9d052e06ac6ca400b9b3e00546c8800501b600940498095001a36646d2800b1b2a08f49ef8da103661de47d4819929b6365a0d9c0051aae33dc09891b28017002c00a8d911b3e4d246cb838f0f6a1f147aa920e8357001407094f127a6368a00ac005022654346cd81b31b2e0bfc0dd87790fd23ea40d5823b06a20a0c00a8490847706ec3bc87e90356366c0d98d9705fe3ea40128da709fe123400a8281071a3e7c6ce41ab83761de40d98d971aae33dc2518da706a216640d58da8837700943c881bb234606220ddcd9b0366365c1c684b905fe355c67b80050a1646cca7583950ca2001c87d87c8836700943c891a3073606220d5c50b0fd200146ab8cf70926128c8d940d78c96124a002c005050a368c15382852a1900160028da705360a146d195012692365c17f8d5719ee544c06b8da10082129480481b3012a192ca8a40d781ae366404d80051b4e0a6c1428da300ea54049a48d9705fe355c67b951300ce1e4422281ab1f9602546d28519233a03d46cf831d0d820a146d180951b4a06c628c8f248357035c6cc809b000a369c1428da300ea54043c881ab093a467407a8d9f063a1b020d5cfd71aae33dc03395012a260a6c9a48d9705fe0a146d185191b4a02547fd87af0a3e36a48ed87d3000a369c2908dab0da60cd420f80f301ae36643c881ab1b3e106c8a1838d07a60f8c1408d9300220bc40dd41abaa024d246cb82ff2a26355c67b806705360a146d185191b4a02543cd880d0a3e36a48ed87d3000a369c2908dab0da60cd420f874d0bd636742fd81ab260d035e0028da705360a146d195012692365c17f8d5719ee544c0338791012608ec92391e11f96192c3e8880b0efa04c46d08445246612746d580f30da6035c15f86bf083e0fd48498d9e8263010425294ec800b0c341428da30a2601d46ab8cf72a024d246cb95130f22001424a919d1b3204c43258f271b4201040d887f90efa3f5c03e81791f2506c61428da30a2604c4325849d087a123c6d2829b18e212d4266855b21561bb47964131891e36946d582851b46144c3c88075000a12548ce8d992692365c11d829b2a020bfc0128eff0f821f247e887f70fc60afc35e83d30da2156c26684b70b8206c40984005891e369404a82851b46144c14d80752a024d246cb82ff2a261e441909247000a19aa190d5012692365c17f9513091e369404a8d5719ee019c14d879b0ffa36ac88f87d3050a368c28987910c963c9c24e8da1087a01047c5818b0805001614d95012692)) (q (ReplayFast.packedGroup 6 0x649a0535380324d4a9b3c01926cd3c6600c8f18a18f0064863533380324cca990c0192641152600c8548920f0064483532d80324cb296ac01925a9476600c91d8a42f006490b4e658032399280dc0192035472e00c91ca92a300644a8433b80320cea88ec019223944e600c91389a1b00646864f4980323d2281fc019207d3c6e00c8f1a81eb006407a4037803200da787c0191e1d536e15286faa9b34cd42be54d78cf626f2a68c4671369533e1b183c9110d532e8bc94c1849a52f67e98664a9773bf489854a597b62de4a4cd1bb14dd52563939180a20f441c2ed5487803202f4925910d1f6a07b2a30c6b510b54ea631393a8a89f1ad405e82f6a86b16dc4dd54318216156aa12c6210e461e5c370907ca6931c6c1b489090d352ea600c93f50396453426186a3175215842a993490cde0b3434e508980324fd40e6914d09861a8c1f18a3b0d3a3d242a980af815e13d2513c2c921120afa44cc479144e1632063c0c71132016418c542182120d4aa0dc3c91ea142d685a83e327e9504e2919048a16b1a9c26182bb0d3a189c85a5409a29a50e438c84c3057650942ed533597822ebc5ea4a3780324a0c51b8036912f225c764868f11114be638f8efd80323bf28a5c14d11f3006497c48f58162497a190c2b50641238615a82de91bf1aa43a54177803222248a582c5250501d60fe81e5045101c600c81612669006647a85b3003223d40bb85e111c201d403887310b5615bc46f85e311f13aae2508eaaa80710fc23554018c2208aa9edc27305f14f5e12688eca7ab1ab489753c782ca4f1c89b45378a6e1dca9e9c6a90d350d463568350a79f05942c653cb8b82132a9e3c71d0b194dde359912e9d1317bc7444f0b87e64ddc7854665817a19929dbc0cb00fd4e6e0b2858d0e3a0e1a9ccc7970e3245329c8c2cf07d94a1e02f9286a7170b248a983eb0e360da4106906722614e0e2b48f10a6db1c7c1f29426a6a30a64a3e4b4b8d321a7c18e9426967b2d2c59e853516852d2e298853916954d262a5855329894d1626888189a6f026469b4dd5a68a37840818dd4a68b03ec07e8ec0a67b30ac2f18c369b7f023c04a8dbe8b9f173c28d934e897312e41f38416a673038c8b88418a66f3c3c2c65331a5324e6a941c5770aea00da93ec5030da6151a939c113085a0d4a407c80f02e21922934c2bf0a3a44c2933c62123b515562aa86faa4c71aa431782c70d35385670a8d66a4bf0b248224255831a095209bc577026d21b604d886ca0d302448345247840e0f84a61523f81ba03c42af522f84a23f6a902cd3d1511264e263920492f319644bc8145132535ae2818d6a9bff37fc002520f882a476443852058be2176a8f3c20b031147860ff8188a3bf024c17e8fcaa04334e481093cca3bb1c742b5856d25aa44da03cc4f500f213c28edc2690735473e28e922ca3930b1c3179390a373130c00551b38c5e092a8d7c72b21ad468e3408c2283ab119449641d383aa074c6d78135006603c424e85aaa33b08240e9518f83060ef48ae4fbb8b0a3eec7d6518395da2d1a890d32d006e18bc4b2511f8a3a132a517c1af1fc925f64be94d1145e04f4566510f856a5122882c2c30d3943f60c28136a1f71b3488b498d81ca4cb44c650f980c2191c8384fab84b2099c01b498d8e723eaca6646518ca2273c0a2898c827f43e4a27813f027a2b2a87cc9d712f605144ca45a98b5227e2878c3f32139344609e8d11275943be1ac9282a1db1a5c38f50e7a8221632871cabf027a288a183c30b060e3a5257ec599221e0d2a578caf115f943861fa93c0a18b0ff47b650bb829e057401b440183f61002857c7252975424e25f9494a123080c87650758a064f5a69cc5051a714156267950684a7045c129504f8ebe1f4a825c4ff2a3940e635a91f2a06f06949da502d83fe413a814c3c929312ea63568ba8a04f03e4a0d501f807650c280bc19728113e9618a8fa48abb14442ae407380e64f3a011c02f0045405635793508f8b07ac3e247c783ca1f1a59cc6a316714046047941283af08140eb500182165182037c49f00dd3fe603690fc9fc3146c9b64fd98ade4e2a7e3c6a3266d008e00d80229f631c9c9a2444f888a113c2c64fa78a26364a2c7c58f0f7520ee34c869f0a4220ea7c9c10722351aae08386aa9f1716447a94f7180ba3dc27afc05b088e139c23f43ef8a220fba200c30f08013c5e103919c885f10bc3a54eff9e5e4de48554ef781f6460c05348a391463b7a194c3290d761b5a724c32723cd39062328e3b8afa1c0c3194e318d6a0f9471d91d89c571c8c9024e058ebe44ba6fdc1af0b9136ae35a912e9b530a447154da78e46498a6d2c72522b11dc635983411c9112563af84948dd70184a5e827884ab023c03380f924f9094e28b86ea808b08dc03582db008a023c3e082550f0e1dc43b49041290e094a6d1c3ab0311368675884c303a5367e9c584c701ea07062fb81c09b3b071c92d4d9b8d3e1a646ccc31d0d9d365e35c86d49b2b162c5024d938c2240ea6c8c05f2949356e08982309aaf3f2485e4d0b859e092a67ec05f0b163d9c0b74cf78b5e299218fc2b3063e0a4a638c73d0e95315630c9206976b10141b4915486331a9418c4ba387fa29525b4d2a514a12b262b7914c958f185c37e8f6b0d352b0615d871927e929362b492da9477) (q (ReplayFast.packedGroup 6 0xe141c3805d1e7554de32395370709563e02f8d91006605aaaa7cf5b1b1d5156996896482bb52c4239954e829f1adc8ad4121a96204848ab814f02ba44f2927c3fd1a7914de126812088bb117429b42b98136025c17b427384e61ad41c482b90e36493a15cc27305720e24335871b1a855106357809b012e515417a50c9a1920ceca2080f4a3b744f48ed541b84da506a907d381241e00daac6c0d901ca0d4a153c2b904e60a9c8b4937508f24cca3e5c3ed132e1f2a146c28d070d4d0e358846f2685562e30f90aeaaab4e6ca5c84711e31554e0b181532279483e0e18201241d54369259353140d392633b82690d66238a4eace490cc925e618093e08cb325e432c89d495372a6c56f53fb8a722fba9e7c3450d5e238a784cf0905654ef64bb911c8c4742749e7439b8d6609a41cd93bd2472188c0b1952884c709b413148e385e60be478493fa8f9b455ca58955302410a9e47187cd07361c6c153428d8e3a0a328a5c36322953d8e8b88f62a64345c4a86439f8e2e0e7a0bbd21102ed15563ae8554a4fb040c93e4263a64252e413145898b125552a21c54f259549ce18a9272a5cf1d6ca215091822a42426dfc0911b7d1ea62b592e689231ea434d43bb877612429f9c4fd27e5036e05980daa323019c8c8427d8a4209f26b5c3031ad5524e04b94929cab118472a4d9f8ade367a410c4a310410a1e1858286819b07d40665491a3ee5242a45c6a929150ffe0fb83fe8dcb1aa437247cd85721f32922d1f724893c6678c956e88b7116c30d8632ab1314cc7865321a9724c82ac3c6af1b49561635a80b51a2d560679684f8a017265c80544838e6a1c6cac093328507017c24140e981d20a0aac1c46508c627125a4c46508c62d2299cc0e52671560624c8670aaff0d8439b83b105220ea43938185258e4b52abec26b00be0e2aab1d1712ac555eea9592d507150a361b2952b0cd24cca13bc3c9266609da125c28d049509de9f7803111f1098e0b293c70b1a09dc131514b8792452c9ab43c584d60f12125c2c5049555e609c916eaaef081c8335575837e0b3407a45df8396177aab9c1cb15fe176c38e936a95ff072c2ee4af395e62bfaaa7c7192a9e44f2ab8d56f04d6096cab541c1838215bc4b590eaaadf0e141c58161266555b60388388aad701c49998386a9bb0d94a6e554baa960bcaab4c10705e9098e1318f0eaacf11c401b476784da1d9aa9bc47106ca54aaa7ac72529e9530e2b385d70bba54dc2fb94c2aacb05b4002556387921c9c1b18f5126ae096c135814d0df24162ab0d30902d5557e05a84f4aabb00dc89e9298aab709b487955598d663ca2aabc26f04ba00daaaac12b27094f6e35993daaaa7188c312952aaaa311bca90554f82a61632aa6c7230c424c6a54dca9b07ea2a9283fc20720fd552e75882f4aa93154c2a580f4aa8f0384078822eaa8b0d140755543a0f2235aaa0d1e305e5177e94185deaa7f0d1416488b8aa7b1014971553b8ace16aa0e0c56f03810926124869caa7315a40b955378e4a15a438f553580a21632a99c7251e1e4c9aa98c05705f154be207841101e90e7e38e839f0b5554ae0b3952a923713c448d84f4aa5b153407a4db386d210146d98ec6aa57055401b552982a600daa93c1530031549620283b71d71548e18081aaaa434cb49984ff3865a3fcaa8fcafd0b5528262a78665140e492c0308a08aa3b3b4c5364f6387864d5c1b18f6304b609ac393862720b31fc482c55198ae24baaa8bc12702d5545626482beaa2702dc23f5511a18e4912a87c627215d54361b1866322a6070ca5d52d786c64b5aa80c3fd25853e161008f85045547762648698a13b52e48ee4b3196622c2c5ef8b452a1a2f1c7b6c3fd1eda1784a80909caa1b2d141fe872d0b5a540e86b8bccaa0306b43b254d986824fec6a853658786028a598cb3117be2c2c5a283fd0e5a460e7f281ad26ca1d4a598cbdf17822c2c5a28bc70e5a0d7c1fe85650e12185c3a883d70d6e0ad434d86a729b12bde313919a95db1b2c36680f4921b2bb457b8aed121a2cc2576d18307e62bb45864f53a1fe3d4aa7fc56925bd53f67698a6aa9f33f6c5a254f78e4a4602a7ac56725d553ce19b834301e93cd606f8f34a9e303840788228868f06fc1a350218b8a4082a75cefd0d41539ea7394e9a9d213442678ddaa9d33b5426a8ddea9cf378477284d31dad53969c381eca9c3189c83d54df82ca4d5a724ce492495503ea07847e8417082c2d55407a6aa501a2a8c551178953764c88388a0670d3481953378212031200cc019266d21b600c886c9a6f006469b528380324a0a998c0192661448600c91209ee300647b851dd803247727d5c0191f5542ee00c90ba931b00644c6520f8032483a41dc0191075367e00c8d9e9e2f006478b4e31803238c251dc019147519ae00c866a8f9b00643e645eb803217aa3f8c0190fe11be600c86f8a5d7006497547ab80321eaa337c0190cdd004600c80109f6f00647db4025803200928c6c01923194f7e00c93de81ab006406a41998032066214bc019052d533600c94cca9270064a49532780324c9aa48c019292144f600c913ca98b0064a624d838032360a819c0192065491600c9244868f00641a353b180324ec27dac0191f694fbe00c93eea75700649d5538180324e02107c019041d3f6600c8fd8a683) (ReplayFast.packedGroup 6 0x9f212fd56f04be09c4ab5431f81420f0cab88265068200d498e831e84fb09f4340827d11fe02841e1827d2aaa055c2df427da92a02841e1827d070e05840a883852b5e1c9c25f87311a1a15c43d3c62d0e3d12fe39386852a3255c213ec0a10432272c1b2836306ce1c6c38b871d04fa56bc05083c30e4e55c4010831f070216fc3ad843b042208749d9941f2b4a1d6c21d871b0f4e12fc2268f68897f008438d87170e3a4dfc2d5848b0bf212fc92d431f863e16fa4e5c27d078656bc050939b2b760d8c2d7836513964c7438d871726a21a143668e5c84fb0a9413e44979c2a392a13ec34f078602841c295af263a4c5c7a8956f0b7e0d949ae871b0cf60cf413e8497089a107636786a084fb0f0c05083850e2e56bc7a8838b069a0cf41b2935d0e361c74108819301ea16ac28d85230d41059e0c98b64814302849f1873907860d840b392ef044a0d842d68f3a8143059c5178225042a089c13e80a10e4e41bc351866f1dc50ece3b08215083a10ea13ec27d04ca09f40b383c32b5e089410a93b307660e1c38e871706ce2d942d9826d25aa126434243b382ce28bcad7827d00ba0f0c1128215276616cc136825b0fe21a1439a83b2945f0a9413ec167078628bc1a0827c945f0adc1c287170e3a0e2c3b0900303260ece1d98b6484fb0cf41e1838b1ea20e141b2935d02ce089c15b871b0e2e1c740c9821516ca03d424d8963092e48cc350416784fa1d6c0b3872720f9219e26090b08c53219cad9427d84fa0d8433383af27c6059c1e186290ebe4f5479e95b68c5318a413e955b0d09195e35391f91df918a633c827d02ce4f949f1824d2afe025c04e80d901ce157c27984590c72255a1e2ca3f18562d8c5178b24814345c48fe80a087671c9c1a8805d0702096c32b95b086a31984159427d82ce0d4413e82b70766059c2df83c504ee479c1e18d4f0d090ece13e816707860ecc12d826b0c520e1c38d93331ec6099476dc7950f9b130487246298e4e0e047bf43b387863cfc1c5427d84fa059c1a885670b620f0c39382b72b2a166c13f81550c520ecc7b8838121fd18a624c92ea84fb059c1a8827d23ce0ece3e6868484fb059c1e182b72b2a159c97586290982115a0b3c3c302ce4f8c1b0873904fa16dc2d78f3b25dd09f60b394950786556c342836105220ecc77d950f1e75059e0b3827d1db61d6c1e187310b6e1c9c33d82a508763d6c24e90ff06c63e1276dc3c30b5e16dc1c590c300423d6c8da4bb19ca23b441c78ea084fb09f412683c302ce1cc43ad85af0b6e52542ab87270d0219ec152826504d611ec21d8edb1f0a0d8c9ab956102d6049c1f686971146539c5d8427d8786059ca4a85af0b6e0e2c861802100360e1438d871d29ba3d4433d831f067a0d341a082d104f920a609285aa84fb1cc42db8f5b01ea3cc441485f72a3d059e7f1827d02ce0d0419e82b7292a0f0c39382a50d0a3d441c583851e361c5c1b38365284e16fc0ad95a6832b06542d54fe384fa059ca4a83c3056e0a94342838b2a6e0c6213ec167292a0f0c7f182b709324bac152829d04fa0e2c1c2848302b616fa975c629215e0d9c1b2957a9fc752547f18f630aae0f0c33b847b1a693f8e0b382a507863d8ca4a85570716162c33b8d3482cf52540b38fe31e7e23fc34251e784da1a127f1c2b702ce52542ab83c31ec63cfc1c5838711fe09ac23d8b31266612644514f7f8fe24bac0a685be82cf52541e1816711fe1a141c5826b056e096c9b28299070e0d9c38d871726ae0e2c2b385b10e4e34949ef94c31efe169c5a54f7fa6660d9c8f38fe282cf16c4a4a83c31efe0d941c082b302ce354c1494167a92a3dfc1b183c302ce0adc99985570cee1264598858b11453dfe0aa8167056e3dfca7a8684ab7b1cd437c8670ab7755f4505441d883a0c8c35186faa92b1d7ca4a55b980822082adbc73925dd4ece0c993b3031156d6393815102c20dfc89e871e9ddf195c52b4ee989ce1a5c17a4d779dd235dc25084a51ddd3ba67758d7509463ba2ad9c6272b633604a8c8036ab47258c91988e6aa5748b46cd54b9806612027f1c71709061264412953a851b52e40b2828c9af32f6c5db8535179926d64df89b50a6a26e26bbcd77093e35e272ed1c30d3e3f8c2d349cbaafa0274223952a8cbb197415949c7939627a429989c69a67568c6a547ad9a6639743d647db8fb61512ad7d171014134d64518b308f5b1eb469a552ba66654aa4e5c5310a72272aad6c09d098209da7b4d0c71ed2066435055ab8d523542ad4d509201203e46f04bb1976623b45d8431f8eb619ec18f55a786324d4c85855a588f64d4c87254eb8ab6145c7db80e729d5568e74e84a31d41005600a869aab430c74168559fab3a3cc400a862d1e9d567634d869d013a3bf2acdc1a10715566602f9560ab2f017c240506f8dda3cb4837526b88f6228a8bbc2e707d9400e1c28365063d3aa673f8dc705b23a5219ac0ff066a400c03e4d4d9d523532756c033004205aa755d0c30715354e06f80ef0455353e358846f22ed35366a98d4d093e353a754ceab094a128c7544eab9d563ab2920c03d0076001272ec4a50942397218fc31f0875228e451926b248235baacac58b051b11b41465593846e0114a3346298e3618a4315952baa560e1aac8c53117f549ae935849f1ad11e9e07987a69e77)))) (q (q (ReplayFast.packedGroup 6 0x47ca343c087013a1304ab84157a6c653920a6c1570d06055c340814d02bf16bc23d414d82ae19ec0a6815f010d177e06f80e10d9d057e393815f070a0e1c12d826b02a215fc8fd8b032ae115fe77e86930d0e039446e415f8e3a1c6c2ef415782ae1c9c0d34157810e055c98b87670afe057a2efc45723f655c22bfc5b108f50a163168f6282af028404391f52ae2055c132931d0b7d055e39381a702ae021c2df82630d09055e0508033029a021c2df87350aae098c0b2939b263a42745989289280e16ac29182091a1a1704325841505564c4c24b89c7114e3bc20a6c087013a1474ab88033004205348148157050a1a0c33d86cf01de132420b925a850b0284043814d0ece0274ab884470a3a10545989313035240ec6bb4173891616aa0afc55716620aac451414d829a1a5459582650a3a057c79886a911c5057e33d814d0d2a2cac455414d8e4e1a44043809d2ae20534223939b0b7e111c581414d829a021c04e9571088e4e6c28e85bf04fa19ec36780ef09923f7a0a6c717010e0274ab884472736114c01980350d2216ac0c480ef0d1216fc13e867b11dd021e043814d299e25242bf91712296057c222872702e60a1483e415f810e16d44a4814d22e2021c8a580a102e61e9c389937f08b21cc49ab80350fe200cc1b1859702be175c0e8415f814205348b88087229600d44a493570272057c0b985df0b06221a587c7510e9e435498585e31bee2c8a443cc11110e301c2f18c20929315fc04381732b591e9e8b89357006a1fc41b187270f4d15fe4a48683161d1546316857f0b0647a42b1845709921542587c14d22e2021c8a583631292506c0af93571ea21c9c1558b0f0b3643fa587c47b027242a458788a317aa2ebc2c14b0f88f6228c5e04949810e16dc4a44b038e624bda579cbbd177e2f0c5b992a516052526043814d28361a1404395630299221e5c58c2124a22c5a1a8cd7d1dda1294779414d810e16dc04385b5029a021c5798949165609941a28173110e0d9405195ad05862ce414981a5056506560ca8351182d2bce0a682650d5225241a28b2b05f219e4577c7a11e1125260a688ab8d5202843b191f2901b1c9c3da427796aa2ccc1fa83f715dd053604385b5029905ce13591d482b724345788b0f15e505360a685b7010d05360ad814d04d6096c04382772b5a3d8c38c871b0c5a0e1c9f7817311562524461896f2a0224da13bc0a126263ccc0ad814d04d609b412d824d082a021c13b826d08f619e4598825b0e4e3d8c4b190a9055635da0adc0871e660534126825b04da09ac5988f3b04ee155c23d815a84ef185c316863512ae4fba0adc0a1262610540438727101a0534050931304d61054043871d06ce056c15582769e7709ac12d95ad0d4e3c1431691f927dd3c1635390e52b421a62406c38714ae06946bb427784d6096c0508d771e5e2034aa38f3504ee0b4433384990d9d0d46230846517ed0656231846517c9056ea0a809d099209da0a6c3850e361c5c38e80870716056c80180871e6602841c583850e3a1c5c38d8365029a19fc5989313034a105423d815b1ec619e4a5a896304ee065479d84c91eb90536043838b070a0d9438d87170e3a056c0a6872720de0d426bccf051af10d460438f330716056c1c2871d0e2e1c6c0509313082a2cc4801838b034a0e141b2815b014211ec2ab8d770d0a12641a8958d27dd41be18c86a526a62d2a801c7272b5a1a9c5a54fc79fbe4d42799c5b1010d3aae30991f29c2b1a9c27c4b49941617e47ae80f31c29282e07780dd1c291076a5a866f2b39021e20e8051010e400c1558eaa883b3f1c2d9841d06c63d44135826d04b645c47e387272b661ed4342497796f22c2c1fb8bde883b107405080e301b208a220ed00301423f1c393841d04ca028c861805712ee184c138874b06861e6a20ec0a11f8e2d241c5838704b609b41358367006e16cc78d86090e3a0d9c9ec85d90e4e184c38d87170c2225dca788b3116ca282c20e4f1b83fe4eca20ed07d2386460420a93131aee3cbc20e4b4996920284a7890031f8e3ccc1368f1b070a430c38b80210cee3f8e24e81669e673f1c309872720fa3f1c80187270c2618448c0847b01422cc4a78841512ee1c9c79993131fc635dc1c08f538b22166c7a94b498b663f1a587c6190c6634142328b49161e0fcc5be50038b5a3f1a7f1cb3105661a1433088a29f8f02841164f858542120a4e5c36326661e544e54f7fa25e3da637086989ec71a8c7e386989e7718b422b8d77098a156272ec0ef01ba0d4a0e8c1d110e1392e9aa908307d138561a9945c9a1b06242fc953a883b126420e4a2f8b5e1a124e5c71b0f9a4cca47fd09326c200da477c2d1002923a66198c21275e2912105c7170e3a083410548e5a3f64cc246ec62d2b3a3d3c36748d98a361a72333c62d0d410f160f584f68787119c60e431f878a312a15bc535188101468e0808b00a20e2a050c3c3014109c635482f881430284155959b01430284110827084fb1a0c2df427184fa1a0c050827111ca0f0c9f685be84fb09c49f282710e7202841e193ed11ca0d8433393e30e4e42dc13e802f012e027406c80e70abe13cc2df867b056e228c46c88ef11d2315446e42b78e720a6484783a884fb09c41b080a107861c9cab8862d253109c60508221056e09f40509029063e) (q (ReplayFast.packedGroup 6 0x3d9c61093f526b1098e02883cb00c619dc132826305be456c02883cb00c619dc132826306cb2da454442df8d720b7a131c0a100a20f2c1e480630cee1e9c136862106c6094ca4686a5174e1cac35c836525ae098c5cb8d8b17150d968b3805f06c61d441f883e9024e559ca8b4353974e2c049278b3a86a33c2c47642df96524bb4544426586c6028413282c901d60cdc80542539a160b3c144900a83a3029416f4173a2721d8a031c0510796018c342416792c6421c34c40e98d525222031c0510562114c0e880e904ca014403182ad0cca05862d6847a81d3018c22981d100a20aa40749167071216b423d836706ca1c6c8f78f05098605ca074c72706fe05940b081512b2e00bca8c4063814201441e5806304ca094c8b38b31082a074416986230c960dd4156829f0cca4c4c0ca8d751d1a3a9c7618959046e0bfc074415b822e440493f835280c7094c31381d10c46114c02883c90796028415682a9053e0e2438b815b00c61b2c289867080c70e248f780631396410a031c063017250c20add1ef0c4e056c6fa86cd0d9644e20add167082a0e248f781670cb6120c03180b90b3a4c4c0ca835102b63bac6ba8e53070a06344fc43858da63b0c2528d5c84a7094c308845284a70744028837f070602841e58727053e094c59884151dde4c4c6bb425382c2189c39391711a1641620e8c1d10b5a114a0e8c4530c22028402883cb0792114c154829f03a20e2438d916716624c4c20a82531bea35dc35b847b22ea4c4c1c383850afd0e1e4f98c1718564ebc51f425380a202841e5845305520a7c0e883890cb6094a18fc0bb006d094e24c836706ca1c6c1aa871d22ce2cc43939231006e094c37a847a84a7459c39a864b0e4e018c12986a91d55094e989825322ea466c18f82b51c820e1a1c2c66711d1094e9898415018a065406f8ea7284e094a0e8c051053e0aa4156845301420f2c1e485ad06fe1c9cac781d1082a2cc49898eef1aee183c79693130e6a0dfc393862720fa1aa438f8df50ade1adc1c241d186fe1c9c777837f1c9645c41e987351322563c32587270c4e03acad9871f1b0237d402b856f0d6e07442a89419097e35343d68385071e0ffc596915b14a10e160ca838526b6199e3a88e410e5a2c5a2bfc9fd0f8626822a8c6a72b0112fe4bb842316f105ce0b9805b29c9114e02883cb01421d9c02883cb079216fc2298051079622aa229c051055202841e583c9045a114c0b293c7251205948b39137035a0d5421183d91675114e0b2916726250e2e4db94d11375021e317808684a73a3475a825329c64cdc761427795e2119413b438787ae2d4a129c253102e3ad21c2cbf7188e2a1cac48ba0850b38dc27b40879dfa15fc04d959c80a31c9c02887b5010d028e90892830bb1021e0438f5101460144136815f8b661a12043c0510b66021c0af838702a20e14135825b0146014414295711e9e47ec38c87131fc50a16043815f070a09ac1c38151005e09b425f42539d6a3a3416c8de4838327dc35c89fc82bf021c051871b23f655c401087170e3a01440af81c1262e021c028871d0e2e057c2d980a30e3647ecab883670e4e1a1418c86a51a9e11143a5952b0c0e38a20e0c38104ca05ce1b394e51396496c06180dd082d059e4bb94a48147021c39380a322e20d8c7a893572ae209ac0a895188147021c051838702a20e1413586770e6a01442d685b3097e026c017809d01b2038c07280e70902059c32d923082cf16cc59882ab02ce1c649a890c10d4e53ac451415fa74a442c2f79571089a16d40e040a380a216d4051808702be48c4ab8415f814601442d986770b5a1c6c38e8735005e008424c8f8526a20e2c17785b3166211ec4518605283220a2051c0510cb616d438e87351e362d92028c05106c6021ca6f88cf04fa028a0a6c1c70aea13242ee40a380a2021c1b191712ae218b4393814d0145055e0798e32829b15c46c440a380a23d44136917106c6021c12d826b2ae218b434287272b61014604380a10d1201440a680a1010e055c0108033006a0bbc35182852b3a132405141578cf2221a051c2d101be03bc061815680a301440a682ee80a3021c0a6805104a60284051415b9c4a346c2528e20814711440108033005e00d434c86670d520b4406f80ef0186055c2ca8a3680a300840198035029a021c050862d00a2239c34c86670d520b4406f80ef0186055c2ba845702be053431680510d321aa4333883111ce1a140108033005e56f2028c8a70aae19ec22387a7010e4e6c2648453014200cc20a873b00a205cc051813902b635dc2a88af280a3021c155931700a203747ae90ea82e7229c2db8727114e1cec22a867b010e13242298021014223741c0925b280e05ca46ec033006a282c5a490ea914f021c22387a7029a1a14223862d273619dc39a9351262e16fa0a6c08701420534344d571296e47d20a6c087029a094c01a84510d122ce47b1888784ca40a49e74689829a1a2429080a10932177c36780ef0b6e08c2344c14d088a1a243d3c26d06311a260a686878cb61a12129c09d089a55c20a6c14d04a61ab4344428d8b06398c2be42538d0e053404387a70d02221cabe828d090200d4019844b1e0a0994a8682530cc9221e35393a7221a55c43f8c62d1db51e9e050814d0ecf1c9c3b1907c8d0f1a1c0a646898dc2) (ReplayFast.packedGroup 6 0x16327fbc627069a40cc7f1caed25993f7e1b5828b1e9a478c8d944578c4e126426084569f0b1a9c13193f5038a021a22bc46d08ad3d9e7179340914f362c4534f6386d244b20ddc05903753d465ff8467184135e66bc8c3f2b222f6a7a7c25923913cee353914d098609ca799c5391b2d3bee1488efa9e37017413c47fd86d61ff24dbc369136d3c56576919a9e13567434f851d03311bc637884f49e0b0b1c51b4ef38ae643f2778c09b012e0bd2777c0b712b13bb600d802f09024e9a775c7cd08da130417384f689670c2c25944bba74a12ec07a4edb8e3a4cc2761c6a7219a35dc75ac6a708da13042784ead8c5e466a755c0550901352605c8d489d4f0b1ca2740b38d4e13d434c90e5016621b2746c1c307d909ce13986989d13130401b4e659fee407a731c1c32b39394e92f82a50e29389671487191c49392e35393a7221a130412f4a3792d628da724c439295938de85f86349c671a9c25e851709e1386e2748f2884c71a9c1314b659c2e383c70e8e1b1c3e38cc3698b649c67040c07f8d6e9c63087410886b5017a0d046a888b9058603d425e910d140e4ec41778fc2868f0d1c92f4e2989864c02712c4c30f2e50e40e395732825388672c90c6804b427ca0880249aef35dc9c04df5a6aa06241b883e89bcb06bc6b24dd986aa09346854dad85921f349dd912d07d61b7c5994d8b89864d84353856f158a411c8a682091b1613d405a94c50cde44126c5c6a70dce4414aa44d83817612026bec2c9201535de16792449aeb4d846ae48a78d6a130c83e870f0e1a175c2ee879704121b1c33795492abd2216442854f114e34c26aec4c3057e289c38c8b489a9f0b2489692692312431a6a6c2c9278a1b3480548a7842a229a68dc8851a62125436282270331343684f93f08c570dbc315458188ce1602685d12d1e2a03aa5fac627264d2c1ea7e8b0697e70fc486b4bcfa45656aa5d7c5351e8d274630c86b90ca927264e489d108c226ea1c5d583071518ae3178d0a849718ac12547cd8c5a1f325b4c05121152d9622093f284970dbc1254b5587be4d2251bd211146d2d2684490b5281119460ec8650966702647184b2b8212524a593c6a901d61c546af8097016e0d1c86392690e363bf40e19152870b0b24a458767070a0074010916f161e1c6c71e9152961f0afc93484ca960712547ad81071cc919ae39292f482a300cc0a8866a868f0b2451383eb277614741a34afd8d520b24898899715da0052579c6b924292bc63af94f6955f119c2318bc294771d7c8c0482f905e15a49934a0ba42a40d44e5c6b72785271ea4683190c4211e42389454936f0a2c68549b58e722bf4744499186d2463a4bbc7192aa616324acc01d02c653924a4d309101d23e6ad880370e3a12642d548e98d4a1c8c79448e58682086472448dd859e4d02467c10f05f122ae2999227155d229e113866e910f1acc17c4829979e14cc5fa481789861e5c15f8d9b0a4603c4883449185921242406d48121b51eb67678ed10946359a3d3c0e101811d9ea45805b0e291ca639a8d828deb130c3cb8d9b0bbe145c03c4689895a1adc473466797ca029453b458f83f2163a311d3c911ce0b44079922c8c1f1aa4314457f92c648cc34e45518d5e432225fc2b5095a42c2241c7190d310ec60528bec80c730442338bf280a301441d8836100c60a4439a83a501424ce403183610e4e0ec41488efb258e061447c445380b61632201c54909e90ffe16487ca87af036404543cb8a664fea0e0c1c113f10f260ca933487872c9c62543a987862fea1cac7190c5a11fc2c643898ace439a1c3ca7717ca02945164385a916015c38a4351938e26d2135c03f0729096e6ec8dc71b5a1934681406386a20144031838504d6096c1b080a10e4e1ce447283a9074a18b40c2933925a90e1614c835086ff19bc34d43679dfa3b6c01b426584ca52d21b2c037099228ea1a9d59d01363bf48ee803686a343cc02842df84f60a9e30c865484e7148c6cd42658e324e92095c43f2b71018e1d8805180c619fc028880d00c5014602883cb014204ac9898051079604ac031826516560ad4050842316022eb4a198b3a84cb01441e580a102564c4c02883cb014204ac031867904ca2d845918b9d186e30ec1a88a8484cb108c5808bad16761cb486b9183172d04ae09580a100a20f241b1917100c60f2c39386a325ae4564132913702ca188c90f825b04d6483c225906d088e070c14b87290d321adc5878bdf1882393c5ff426d849a0a32132c06300a20f2c1e487270d4645642df412b814201441e480630e4e1ed41164063814201441e5812b00c62eac6288253a68e2daa074c2b52619018e050812b00a20ab41e5931300c62dbc5d68b2f06be46ec54680e9056a0f5a031c0a100a20f2c095931300c619dc3d3826d055a0f241a982530b160a9c132425386a64c4c31086a502ce5234139836527b6100c332917d016e11f44738d9b08921adc07885230312094c16f95b486cb46ec902427386a64c4c310872704ca4f6c8be88e70d6e177c88d82732b320b7e394875084cb46ec1b24263958a130c6cd4253a52a45a2095c0a100a20f2c0958bab165a22c4628412b80c61e9c136916700be0284310836304a61164a46805107960f24131812b26a600dc238844918423ab49809358825711640aa812b024e))) (q (ReplayFast.packedGroup 6 0xe9610a83b70b6a12dc82c87390b660e9435285a7053a3fdc34243a5842a0edc3b091290b6a12dc82c83a50e72101421d90330a3214749d48051076e16cc3b09129018e1a1225bc051005a0edc3b09129291a006c13c802b0b6608842d6882d02d250b470043a58e720edc2d987612252089c2029059074a1c74388871b06d62d2c35285a726ba08543508aed0d090e961db87612252416439c85b3080a0e94148883121621a12202c3b7096e10141108739221636ca202c369080a086448584b72a4a54f41dd8ab50d2625942df4ab591ce1a12202c4051d8e07f41b4953d2a4a2ad42ef927104552ad61db840515de169c25b86992726166455a4aef86d23b1c202927128892ad638c87130bae36ca25bcaef1d8e0da455a874512161a5c1db840528ea4cbc25b4aef86d20edc202915d156a1d14485869706d23b1c8f68dae956b0edc202843b053a471a536c21d01e926fe8218bc091cb4b144fe47718cee1dc4693834104d2239457748678e4655723b3c6211a861c8c6ae82c922620afc433924523b2425c8a98d4f132e35347888bf48dd32f6c2db89bf0dd2028455a876716860eec8fc8b088ecf16dc4df80a1156a47bc7f846e996ee108c3408bd317ba1ba458483f716ee028455a951d17ba1ba458483f723cd1ba61f886e9168616bc5df8767137e014495b8ab48ecf0da41e091548dd31a045e98bdd07ea2ddc0508ab50b6e26fc2d78bbf02823f3c2c18a6d28c21ba2248c6b30c422204164831909220aec3b351ef828247ba8fcd29f23df16bc5df51e787e24b9c5bb51bfa37e2f627bbc13d1eed47161df8eb89e3746ec4a6c94d05b90f5e00d83d687230e441e84ee397be2de41fa8b449c8f0b247234e29a72e2a7a712c27504c200da6c3d24100fd34d6389871b272a4e4a5d1cba314a1256e9b3818880fb490403e48db80da02542828fca8f170bfc71646c38e8e13e212dc7251c5e2fd211ecd6d1ae2171469d40398cfe08f401c895b1c4900e68fc86a30d0600e437186e10d8644bc33f847b158e0aac15480210c7638a201cc67f007247e48f786a30d0608f4563802100c2014c02e805922ca0b448e2883101be03bc07990d90dde08c415488db263234d201cc67f158e016403091f923de1a8c34181d9047a0934028867f054a19e4155829905523c6c5638021007247ec4b1849d21ea1a6427d8ee30e321634983818b23ce1e2c6ea94e71b0e066c12d80a90f121e143be87f5046635b4a828d68a3f719fc11e80511e360aa4155867923f21a0c8fd8d251c5301444518e28a3f719fc563802123f21a8c379889f0d321c348c051f98d4619fc563806100b235246e284f700b2017400e881b29ca0b347da51ef8136087c109866f0eba1a8c30894daa3cf2f041e4828d17a938a61e48bd514de2f6486e8ab69c4b206c563c23d00a209e240bc4c323fe281a059c0b31c491bd635388170de9182e8a9871b057d03a638280e9158d02ce35384c31c5250e4ab9870f0e32182c05951dd838e1d2c38883eca3ab09448ea50dd84a243728eac0511529472607d91dea00b13f4267900497730b0c17b4aaf97ae2abc5dc508fa11e07b28d9d37d07d1466e00e94b8899711542655189a60e363a86cc0df21b1460e69d8e75094639c2681cddd1a06128c6f0517183ee40228b4c1ed03fa50128b3c5170d9d458e1a082690cc92076a2889828ce32074338503d8a4640f28a5ce9d0a163a8a5b2cd8716c944f604580292a6944de8a18ff505e9441e2b8937f0b56441628d85f8a1ff520c4fc50fd8e4611bc23b863d2a411926359862504c21922779d5692a9509ce779808984d21acc1a08d27017609cca6c903505661ff489e808884e70a2c13950b58c7a4c6a139c7230c42499c6a1955082cf1acc33b87391a4e43f485a81830ffa16c4310954d24ce059c02d847d26a615c413985aa938f271c2df50fd9a4e1c8c05d90b50ffa43f285ac681216a16fa87ec6212aa2499a85ac269138d423e0fe8d5aa06b1ce481a4ef39a4e089c88d9266936b0db477946678c42423c18c40898d62022401b846f07630aac32440c78cfe1c8c11085b30e7219dc2d685b5027e05b487980c706d242d46d940c7876226d406343b1943e29045218a4515e6288a063c3b1018e00121d8c66721fa15941d88a82a1fb43f405293ad139943f69d68982a1e71c8c3588f28a1cf1164126831884c718845ef8bd90e562f6c35c874f1b2e178c6bc8263178d43563108014a193552427a4f818aca24ec2fe85c708b23e02861d16311cd42fe75a91208537389414d47f18fe200dcaab90b788ee0c6285ac62123d920ee28c883aa13b18f44bb501384f24fc48094bc597ae178c5e2508fa4aa23ba845c46f08ee4cb2844d35f2b3d0ffe316951507fd421e256869e9c0730640a28a409bff29dc0a28a009bfb12b46bf4285850a155a6fcc6b723710f5604b801b013600b404c942d10ee09e46fe8df91bfe0f542168e0286ff0da41a286af24be44b48a982c901621044837837e86870da48969153081e41bc57e834311e941be31681c31dfa3eac05b8714a0db280409e8982a0b31a8c1a782150ec2089c33786110df506be0d78ad4a08749bc55b503586da4e822d0c187040616821ddc369080a0eea814c65f0f5139e635180f50cde39e41244f4f86d63d3a801c163250e) (q (ReplayFast.packedGroup 6 0x3c9474d48f587fa512c35b9203273123be9468d388cc719ec6064271817a37142bb84c30d6a1e5c931869d0e321c6c386871305864fd4331918d04e122260f682b51c250f560e382c907a9211e9419325006d15de0e2857727e9209635482f9210a02dc7824767817211dc27b46e5831a2032350cd3f15d10eae99683aa8cc7281c81f85d68bcf179c33f872320fa458c68a45e7a91a1c8c83e80bd0d663cb43728919058644e22b8c8810ecd0ebe0d6923c867316b49264151989e0ce40a88ba7075e2d9c21188b107e215c22d3c74d0c0115569af954a86bb15b47d5415182a22904544835d183201445728e031dea310c205c58321ce34aa1aec339174e2a241ae832d189a102c0288ae502a2290497d85a706f90d7619c8427174d0a368a881e282a30ebc5b3835d06722e9c0a88c4d15120cb41468c4300a22b9497d89050842107615a83f11f5d0f569c5888886bb10741ea835d17f205446268c3b075e2d9c4b08555057e41bc3054555895a205220ec05115ca10742aa8c18883b0ce41ae81510ec636aa1eac28d1886211c5fc428d82a231341d78b6711022a2419c8ba70e460d7461d876320fa49e45fc426d904a3f8434e415187aa0544544867f188609b49708c1882a30ebc5b3896102a22b941d78b6712c255141bf824d22f22ca2136c67f18862f641d78b6708ca0144146826d2a890a3697d828c82a30b24351872706c6198c0a89321132e3bf420e86df11e90546331836303864da48bb81508aab0ce41d78b67174e108c95b94cb07e227dc4c88b2886bb0f54485875d189a0ebc5b3855507e20ce45d38c4f07ee2ca41b483e707d206b41fd83f911de30bc35085c90b9a1d342f3835d188622048ad8a889217313c2aa88ef185e242c350c5650d41242e19c8ba7075e2d9c1f883f716520da41f481ad07ce0fec1fc85c90b9a179c1ae8c430e461a943a5435d86722e9c15a8375075e2d9c4ae83c705922a2497d8905107a0ddc1be832b00861c141ad835d0ee6110431b48ef87e20ebc5b38339174e235c59483f7189d211e2318bd88fe31d1c0588d168fcb3f6c1268421214a0c9c15a93f8875f0ebc62745719ec62ca22aac33908462e9a1ebd1a90c650ebe19c9347174d0ce64b083d70ae22d9c19c83490d5e1f941d78d310fe230ec2aa854d218d1fc619c857116ce1f94203896108120f5c1d78d312a921fc45fc43af8fca0ebc5948c4f0e5a0fc47b5482d88ca49823f2c3d706721abc3af857116ce125415490150fca29040f38d610e951f9602883af0fca27dc572885316511f969fb8338881b0b0417a43398ae22d9c1eb840d067244b416493bb144e1f341f5851d1e622cca19cc33907ae15c45b3840d0d520b249dd8a270a3a177c798954a867310342b88b6707ae1f94160833907d6079c82247e5881a15c45b383d70d5244b4164871b002910362b88b6707ae101c2068c430d660b2486a440d8ae22d9c20383d70d520b2420691a700290d960e683648ae30f5c1d78b290ae230bc0288ae50fca27dc6279501187619ac94f8c188fcb313c2b88c2f075e2ca4a808225187515c62b88c19189e0ebc7b68b288ae30f5462787e506ea15c410c944c8ae30ebc594835f0ae20f5a3f2c579075e2ca41af83d71c06313c2b8c37b0ae250ca23ac13d03c50f5e3f2847514820ebc594805115ca214c1eb47e587aa11d470183af09622ca223ac4751832014457283af16524a7c10c89f68ccf178c6bf89cb0e9d11d6544805115ca0ebc59486670e4a28ec626805115ca11d45fc83af16521a943109179049a0c6422c8a0b17b111d60288a8908ea2b92333ced3188511d61d78b29043227dc94f84b11da6306409c916118850ebe333821907aa0ebc2028ff116cd0ebe6278139075e513460c8bd90fca30ec23a8c2f0bc617f4298853917f242b462644758fca11d45fc8c3b0fe3393c5ec447582720ebca268c1922de15a433390ad08ea3e123f2c139075e5134350c5ad1831199e0288ae5080a2d9c1ac8a4106f2380c2d3c13d07ad15c615a840d849a0d04842440b8cfe310a1ebc5b113ed0f560288ae4874b1cbc3958b2e869b191c23d42899426051458b42739b0a2ae2131c5d327d5091622084d3104e4afc05441678b164e120afc289048a402a063c0c70cfe523401783b702cd031e34086a50c425234391802f080a057c39c954d04c6271caab8571018e2d2a131c15f0d0200bc12e89c682bf1a9431083b7080a19fc3f287fd0cee23ba063c405291a1fc4340802f0cee258c4e393df076e00bc340867f0cee271c2ab82ab114619fc1318bcc805f0e94206802f0b66057c1a7834d20660f5c342805102be0edc1a080c682bf00bc1d2840b076e101411085ad07aa057c31086a50cee09cc00a90f32386199a1ebc73907ad057e0178739074a1034205822701ea057c1ebc62705223f8a0afc15f07ab00bc1d2840d08160edc1ea8d1b044e54b21eac02f080a0e94206840b0ec2089c73c402f8b6a0e940288405003600ac0178221291a05a47d294ad07ae1a0c42394b508fe1c642c688c3105a0f521ebc405074a0884a46801b00a216d47d2802d08160edc13c85a70d4e242c04e809b0d42006c0158169291a039c06c802f07ae11fc2ad8395105a2d92485c0e7076e1b3c1eb865c8b4f039c04e809b2182092225bd4e71225) (ReplayFast.packedGroup 6 0xaac04582af1cfe008474b82db0b0a18ec3c68ea50fb20c0ca7d40479b8e135402384590a4e014c11a8105057a027474f84f3088211ac02885790056006c0c5888302de050470442bd864e352c03384d5008e03f4047818b048a04c4687877b0f061df42fd8787100e254c40c854303b20b4c36887ed24e607bc74c950b0dad04160298d4b1b8e1f9c082423580a6352c74b8dc7148213543c487f91006206483a82d71d4a3a5434a95071d3d014e6e382350042014c73f84d5055e3a5c2c287890f1e3f2440390751d4a18ec8258e9c846b062c11a42458a06140475293ab1d4501be05580291d36167415582af1d3a48dc73f8e971b8e0b6c03742358156022a10bc05102d904ae1228e9e814f023c168869505a63a94053830f1f9904163c1901e81ef1c6c38b858b2b3102ae0958ea3020a038406e80df223a044c6e38e970bd2382411a87b101560b4c16b82171d2a39a40fa824705a2076c08e908c815708d43c480dd01be038488e8dc7021a352c01d8413022a3a8407b9109268a02ac74d8e9f099a48b211ac5e91c12037406f80e1223a371c0868d4b02563a8c35e8fc90efa409c0c68e3f0b3a3a7411a93cd057917a6209812b1d461f1c73481f5020a17a411f80dd01be038488e8dc7011e04346a5803b02263a5c08a8ea102563a8c28086bd203e56a43bd830106060bf43c38e991d4a3a541ef82d10d2a0b4c9a28e9e8bd3037406f80e1223a371c047810d1a9600ec0898e97022a3a840958ea30a021af473f901f2b520b6c3bd830305fa1e1c7528e95268a2582209c12b020a1c742e085d91016041420981d9026603740e783e51d2a024c9238e99060e04ac75181fb15ca0454750812b1d46140435e803b2a11104e08a8ea102563a8c35e80f7020e371c047810d0226352c74b80670076104c11a8e9d0bd2167471f87cf285239a410b8691014e3a64a9187848f9f29043d8469182263a5c0868d4b020a1af4923821703ca245c0c68e088bd304ac11a8e9d1d4607e42e7c59d1c7d104e08681071b8e04ac751841301a21fd44858e9d057b0af474f4413822a3a8435e812b1d4614040838dc7021a352c2f48a4110110e862238e9e842f041438d87170e3a037c65d82d305ae0e82095c10d042e3a6c08a8ea11a9616540958e9c842f045475082170a0613fc4e58ea487434db474a4217820a045475083a10b2a166474e8e3f082604346a58d091eaa18248408e69248e0f8410b821d26e1104e086818b020a037406f8d4b031a3824094805f0b1605ac0b7821d06c60d8420943a19d32036407080df23963a5c18081071b8e04346a5803b011e1af407b859922e238fa135cfc92095041608681071b8e09ac74e81051a960e8408a8ea109fe178435e80f7203e1e0c40385ff0a810e860838d4b1b8e1af452084cd020a041c6e381151d42134474f84d51d36111c1318e690b9e036407080df04d63a748e58e9709fe01b465d85970b321c7c71f869103e2341c752426b8b2a04160708cbb020a08d47a98e9c846b037406f80e1022a3a84751911d1b8e04346a5803b02263a5c35e83a11d3e1f3c29a82351d4a0c0c92e8ea109aa3a6c74b82d305b60b5c73f8e9500c209aa3e7c3a11d3e037406f80e1022a3a8488e8dc7011e04346a5806702263a5c28086bd0f9e0b5c74a86951d4a0c0c3698d6b19f6179484a88048f9f037406f80e1223a371c0868d4b0d7a399440c43a1822a3a8406e80df01c244746e3810d1a96140422181151d42134435e84b514821fe2082cea3020a3a740838dc7021a0af44858e9e857b04346a5803b0742045475085010d7a343c11ac1131d2e04346a5808f00da045475085010d7a03dc07080dd01b232ec26684d50d2a1a4474d8e95088e48b417e82350f9e3f443e8877d1ff6488c813810f03ea38fc0c580611cd204b44ad423585ae0bf403682bd230e08d473f93df148247240fa81f91cd204b471f43a19d4a2c24047806d022a3a8428086bd01ee038406e8cbb060649f440188010ffe1df43c38811035641a4086810f03f23a647348d4b121638fc01d90271d3e04b44ae818b099a13540c48e9b074250dc7a693de84d7191c563410f9a9609ac73f41059d462a240828e9f021e371c0848a06821f3a8c54481051d3e271c6a5810f140f3a5c18182fd140e3a924e3c1151d42140458486bd138e200c520c77d203d041608a8ea10a022904401877d16121af418181051b8e407c5724105820a352c75281151d420c140988e9a94831af408a8ea101ee150426884cf1b8e3a6c0848e9706062902544c7f51015271e35e81151d4203dc2a3927d0da2271c75247f5822a3a8475185010d7a03dc047859d1c7e01a40fc87f494830c14752490b9a9600ec08a8ea10a021af4a2c47f590224aa43ff85c10a8213342688f2f1d3d1af654481151d42038435e83050cb63a6c4858963021e041474f94e91d2e371c52087850fea415235eca8901c22ad45778e9b1e4a192c2ce8e3f0d7a2c260898e968d7b1af4405c1071b8d1af608a8ea11d4a1b4c1818ea30a0603dc047922310161af2577c1151d421294572c10d1a952ad62ca8a89822a04346994a418b0a0aac73f4a078d2a3a524fbc7f50969272e1828e9c938f196c2ef49618d2a3a7a4aec0ab01520b5c0ec91d31d29244e2cc8e3e9217352c7508d33094a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ec94d9099247d011e0ec80091d4218440c58cbb01ee079473481051d3642a40238dc701ae352c01d80f900123a840558f370abe3a8c288812a820b0144308858b1b2a33f479f827d0d62216c8c440f780123a8430880d71a9632ec704818d1c7e40b407b903b2132363a07bc0d71a9638240c68e3f03fe011c0048ea103161454288911103da04b420b91c726a9035e0048ea1031632ec78f876f01a3184413f86110d0646242ab875b20f9032e308822b247e01d6341827e808f0024750804700ea02e40658f411a95032e0048ea100ea138c74f84ed099a011c0f38e6903d6382408e81d91976063471f902d01ee166424490f71d463a6474b85070b8a0c0407f876a80eb01d40048ea1018732ec053d0a90aad01d600480538c223a82023c0091d42062c0559401008e352c03380091d42400474d818b03de07f4101820103fe39a47518e991c7e02440c68e0905d61f1474b84cd09c603fc1808e9f0882141c3c98826808f062c91b400980a6011c74e84ff0012149c0c580ab197601d42fd81050452030c0538d330196035c0c580ab00a601d40828229014e032c0688761083e32ec00480c3008e3a741698f2b21460bb474b8331021d0416004818b246e07fc71f80530012062c6a5818d0c2638243e28f89207216b40b640a780ea17ec02980471d3a13fc0048527031602ac65d82150186352c6998101014e035e48e8f57099a016c2a08e9b1aae200a053ccbb0156062c004805300ea08540618d4b02021d8420f80471d3a13fc03690a31e5639fc17482ed014d030e3d090530f7d01d602980471d3a01b4004818b015608ac11681ef03fa080c100841f1cd23a8c74c809100ea1efc86f82d312f23a5a03ac0471d3a02ac0c58053045607fc71f81fd1cd202441008e9903de3d6c1168d5309fe01b400485271a9634cc080818d1c121f147c49103099a125474b8d6b06023a947e586cf1f92035a029c0471d3a13fc03680090a4e062c05581eb03ce382473480531a9634cc0c6803d1c7e07fc03a823101ee030c74d843f007a208207bc1f5019b166475140c3883e352c08080911976030c24490f71d323a5c18095088187016c055906b09de39fc8f2893105d2029e74b8f911d2901d600480531a9604040f38e69008e3a7427f806d015632ec30486131d461d2c0fa80751d36016c83584ef1262030c0878e9705d21df48ef8e9480eb00240f38e6903d638240298d4b0c123a8c0fa85fb031a38fc0ff803d008e149c699811d01223a7421f810109fe02048048d0f23221e0c17d84cf1066201c88e8e9f0a8e147435d8ea480a7062c91b8008808f00240c592370012149c0c58cbb1a96011c0298e090f8a07ac02b8f890d6a01d44b187350e96184c1168627014250aa03acf8920a21f12029c0531a95011e00480ab19760414222818b0f8a07ac2778f2b01e203dc7c54009831632ec0238e9b001238fc03a80e301e203346a5818d1c12017c2c580a7088a565c7ac849d0b22187c3d5930902cd029e0238e9b001203346a58e3f031a38242c5807503fa39a41008e9904063a8c11a80e3048a371c07e85271d3a34cc0538e9f06963fe474a86951d4a1d345e48bc30b8615f2066c0471d36062c0558028814f13448104075808e3a6c11a8009014e38fc0348dc701fa062c0558cbb0052352c0c68e0902323a6409282291ab601d40ec86090c2639a43a58ea3023e0332092c0ab0316011c74d80091c7e00a46a5818d1c12162c0928221042d049611a8439001238fc65d80ab0316011c74d80a70052352c0c68e0902323a640fb80691b8e03f411581d903ca1d2c734811f024a3a8c066c501019a1fec74f868f1d29049607e808f0156165474e84ff0ff63a54188886d0bd63a9474f830f1f9a46c208cc315085a106a053c3a3031602ac2168d5b19760c54309879b0e9500262ce8dc703fe062c00481251c12010c9aa8e6903b608d40c4802b048a007407e852701563a7403680a71d3e375c0458d32814f07fc0c581251c12010c9aa8e6903b6062408c8033003a00c41688e9903e61fec74a8311242e029a168c1ff031200ac216815712a100266e380471d3608d400482d103b2382402180fd011e149c0c580ab197600a46a580670b3a164c2cc8e9d1a663a8c8a58dd71d3e02742238361057a3a641d581fb060e01844088ea923550af60ff8cf9216616b431e82bd099a11ea1b0c1d91b8e3824021873919760c448f181ed06c210b41f1930486c33a6441a81fb014d0b467049035071a07fc0c580ab197608a420f842d238e3a646d193d906d639a40ed87e11d2a4d743548a24801340d40ff8235008e3a6c6e3818b015632ec02f802905ae0b4404c809b013a39a474a8e9f001207641148169085a0d846d140099a9600ec07e8527236200243c48ea51f920c1474e8d3327990b5e6a5803b00be149c224844b088e11147d88e9f1d3a34cca3c8f6085a3017c81a873903fe00dc1d58315085a014403a858923c6433a11ac0471d36062c0558029008e3a6c159864700c2352c11a80511b8e062c0558d951c12063471f81ff0b3a3a7427f82bd099a13441d0847e857b00eca76877b0f0e03f40548d0f03b217ec11542358a4e062c05580291a9634cc15990f90b1604167048053831a173a023cdc701fa062c05584d5008e127c2528e9d1a96) (ReplayFast.packedGroup 6 0x3a8c012c0ab197614540a54013804a371c009851109c6364a009cea100263a6c00480cb0ef24ee46a581a90095032e0098e9b0fd21e8c8258e9d0b2a030c751404b804a48dc6e3402580263a6c0038e09009606a40128e9d01963a8402a80fd09aa412c27f849f03b2076c7e48e69100616942c340cb8352144430880751b1d009601280fd01f63a82012c04b015606a42ce8e3f0b2a3a8c28c8013000e382401281d903b6032c734817d1d41012e04f808f000e382400480ab1a9603e402581db1cd2034c28c844d0b2a167469b8ea31c7e0bec08d81f91f42143c31d8ea481a7352c0098e9b000e38240048e9d095e361c3bc87e90f4642f4069914b0f76244a025cd4b01f2001c70480131d36012c00480550c220094257816b01ed009602a80071c12004c74d804b1f4e16542668ea3021e02a2009c0250026371a05fc01d06e2454c05f417d8a02046207dc17d0a3207f47da8fa70c22138c6c78dc701f203ec6a58e9703520cfc7e0417d81563bfc2718dc701f203ec0b8cd4b055e3a5a0b0d02b00fd05266a581491cfe002405586d10dee153c3718e971d4a03fc181943d0f021f647d683331b8e0b4c8f241498c8e058465d84e91e5904ae07c926c80ab3a8407e80071c12010c004812b1a96015474f90732361015600980548257418c02acea11d3600244a28d4b0256015474e412b92a609ac3c4405581fa001c7048043001216542ce8ea31c7e030c08d87a50f0e1e744a980a902923a6c266857900aa4282087c7891f66030e0038e090012167406140479a9639fc004852f1d2d0096273805b088e002449f917d004a16c433f9471021d004e0038e090012004c02385950b3a3a8c71f81f90f763d543bf90270245004e0098ea10a22137c6c940138026048e8318d4a802703f40958e9d09fe001c7048043088e0024684807f0f3e1ecc3bc877b0f061fa43c38807091a004c0b88e3f0b323a8c0be8e6903ea076c09192290152245c0da85790b82133416983d324aa11ec8e7862282fb111c74e812b01fa00240038e09008601fc3c1880709fe1de43f4848d002605c471f82050b323a8c2c9806d011e0274055819b26aa05f428e80f503320bec0d58e9882fb3a7427f8009000e382402180fd00fe1de4036808f1d4a05f474c830f035505f600480071c12010c07e807f0f06201c3be80ab19760af474b927d1a0e17944e14171801234247aa84ff013a001c70480ab2102516c3ba8e691d323a8c2f582631e920c542668ea5205e3a5a095c52720c634ca023c59512c6111c0558ea30256011c02a808b0b6238d2095c51912c602ac0958f2f0b8205c475083ef0ab219cc0b04171800e382400480ab0a02167471f858f0a7604646e381e7223504ae28c84df09ce3a846e380fd0a02173c08cc08f000e382400480ab023607e47d082fb1a6d011e6a58595000e382401e80091cd2046426684df09ce3a840958dc701fa38fc0ed8047015104664b180ab1e5e4de43b290ab08f63a8433a86731af1030e9e88e3e80a74ee48039004807701440b44007800e00ec2da85ad042d00ee01d81eb1b8d00ee0618d4b0076014c74d805f03b2001c00481e51cd2046471f81930c223a8416b812b01ee133449f412b8b3a34ca08cc00903e204643068ea321021e943d794290b82171478e8e9e8233047c0f8800920b63a846a5803b01f21e148d880a91d3e1334223893e8187014c74d80ab0185041675283031d2d014e00381d9001202ac81b8d4b128a014a07bd02701f243a206bc52301e9011e88c9080800f002405580071d3640dc6a581a3008e3a849dc87790fd21e8c8258e9d0b3a38fc8408e6903ca123a023c0f7008e068c0038e9b015640dc6a580411976046474e81050ef21fa485e93cd09f6452c74f855901ae1382082c00902090466289827d0abd03de05590370256001c74d8cbb01ee04647508757214d05ae05584cd09a64a6c86c8fb71d3d04ae0238f3e824b2adc6a28a1e8233001c74d80ab01ee12bc7918ea0800f068c02380ab0186001c23d80090b7e19f42ab810f86a23a82061c1a50051001e0878e9d1a96001c7508d4b001213ac6e384df1d3e141422184cd21b627dc3bc40078012043c74e8d091eaa040425184ff0232017c02381a3000e05ac3f981eb0f06409c6e34007899a04640878e9d00be011c00480ab279a123474f843d000e45f427293532b2e01fc6e386250ef6030c3c38e69015242040ec8f3d1c7d0466023919b1e7e32ec398863d2611043e02f8047197641c408781190252049430f8d80824b1114ad1411980a205c2087c04700be111423e9071021e00b4015949f0ce648d2087c10f008e017c838863d1976166c984410f808e017c83884451e32068c0b740c3824e079468e80a1101d011e0238ea1021e16bc2d880c2821f16c40238ea10b163a6c07b8579001202ac4dc93b51a9601049dc87790ef61e8c3dc940308d63a7400985951386167475185e502fa38fa07bc0ab094a40dc6a540c38b163a6c00484d51b8e48dc6a584a51381011e0618047099a15e4004876f0b16352c74d80410b6203dc74e84af28061f9c3c18105a04e01fc6e380ff05d63a5a07bc51327aa363a023c1a30b16011a06bd0910ebe3ce2023c7471976011c8548d8e808f14441e28f5a801302ac0c580091d421844023822b045a)) (q (ReplayFast.packedGroup 6 0x2b720cbc7250ace115c5fa4193876e0a4435494d880df01bc248417f8c2246220becb610d022d845ae8b3f0cf62d7c2d781d5001105ee23d922482e3260c525814114ed05ae64681a682c3079c9de414ba98e0dda039c07314a1052609e8a38824715a48a692b9139904664ca85af130e048c08c898e82471a044ca41199c82262a087cdc50ad245bc02993f4820b014455b40fb85122a5207bcd032306076c70c40d3939a505c4bd407994aa2a341fa8a60804f01e4013875d26c215bc5d440cb8596413203cc0270eba4d8403c82cf0196016c9418b4929221b8417740cb804e1d749b086ad098601e4ab984f501870b34aa440278166009c35691f30186130c03c9425158e009480e80ca81a312c459240cb8d5a032c7e184f081971ab47e181bb09ed009e0138078815f431c1f340798d5a130c1328ac10f221a741b281cb0d8e19bcaa480ae80e74754592402789861ab43a5809b0d5a1704266870f15fe175c03c84f509ee152c2a9954900e6406c43682fb0da219e479380cb195233446668cb9199608dc47780268197032c6608c79197e329c69c92bf0b09032e06580d11f763202068c23701a21f043ea80271f5a321a068c7f70f0e34e42c28c82819732dc6588caf0a1a247a03cc70f0bba0f8c9808aff00f2153c2a9822f27ee08aa03cc70f2602030c356810700f1030e35680cb098655cc0618e2b207251041a280d105f20bcc05a82c110da552437d40d189861ab4061874b1c5640e4a2093d52ae6032c95880d105820b9c86440d1868a1c44a2085e10d5a0bd41f380b507e23d2437d854b2a5e19e407d40c3898655cc3a2875d26c2030c05d80d1039a034c562833b1f7203dc71290a9268503de069874509861d749b080c3016a55cc0658ac5298a413419d8fb9017603440e680f71f5503f62d8902881f74c546258c211c822f7a07bc75f0e8a1ab437090a9053213c4192846d232e165c8de40d389861d749b08745018655cc05a82c1222603d2068c5dd0e3a50fc94140cd85f24ff405d82c5006d032e9088d5c818755cc35684f50de21034aa440ab95da4f12053c13f2ac9020e2ea8f1080ff09a424840758e465562037c621057e098413a948f099200da02ac1ad233d014e02b812703d205a2025c24d0059012688684c11c960e0c7538070805b02f4444944e805300b404d801b013a09e4354869e804b00d40108278802702dc17a40099822004c5c186830cf61a040048c0a802730443318c1100a22b0c20f8029181e004c012404786420b72014c683182100963408c0a80272e0c955824d04a229d40098b13004a2d3c1b48d0a804b34a46094013a55609441268013169e0fcc211401394ea342c075871b064e45ec8984009981a304c607801314ea0024608401380a251bc5614009981a1ae43958de925cd001e0148d4b004a004c74f8095000e382400480ab008e3a6c0248ea30a0e012c2528ea10b3a144c3088e3f0abe046c0fc80cb0dee3e8407f8e968097012475180071c1200a46a5803d004a002404180c2809316540124047800e38240148d4b007a009400480471d4204042ca8ea31f36030a023c029004a02ac2898047215605242ad4047804a13342e78cbb015600940238dc70a26004c74f83051d4a142402580291a9603e40038e09007a00240fc81190f7639a43d281db28bd011e275805b01a500a60148013000e382400480ab0352418c91b8dc729ce13cc0288055131207640ed81451cd227140fe9383227900a601280070c2206a4831807520c900960038cbb004a00a402381971e3e0342023c0290092076401281ff000e382465d8d4b007a014c257819b0c223f04186841f1d4a01bc03f8dc7008e133427480a90b3207b424487851d464d5474c87dd071a1002023ccbb009200a46a58053095e184403f8dc703b2155c37686f70de644bc1a6804680ff184427580a680df03fc07c8e971b8e1bdc275855680a7001c704803d00263a7c74e800928e500a6014804903b201546e381e71a661ddc7a140299d4200a4080810302e100a60098e9f1d3a4f343f987831d4200940038e09001202ac99f8d4b032e014c26780291d35014e01280131d3e3a749e6804903b201546e387eb0fee079c734939d019901260128e9d00263a7c0038e090012014c75080491e8a352c699803d02020582024c0531d4200942fd8049032e01ba024c0531d42004c74f8e9d0a0a352c699804880a7184401281ff0156066c115404980263a7c0038e09001200f4080805300fe3a6c3c188070a8213342688f931b8d009607b80131d3e3a74221850501fa004c74f8e9d1c7e03dc2218505004a001c704811b00da0254004817f2102516c1c68e691d320aac73f8049096a1fe43b682391fd63a52012ce3f1d3a004c74f80071c1200246a5803d004a03ec9e64025800e382407b8e3f0236004c74f8e9d088614140048d33004a3a8c3ba80fda9561e9207dc7ef0fe63d543c193b70f7503de71f80f71d42133465d8611014d03de26680131d3e02ac26884cf1b8e3a6c02d8f9323ca1aac0ec8e6901ee040409140f783e2001c704811b1d3a004c74f80f70f4a3ecc3d788db036e0bec2e28ea3040644742918ea506060c2474b82e51d2903de0f880071c1200243dd40d38a26034c0bd90aa81a713b4215917e81971bdc37181048097) (q (ReplayFast.packedGroup 6 0x1a7c04d803726fe12642d781a724ce1a120d3c0530e361aa47bf41378d5203dc34f809b006e16c432f846d221903de04e8e88808716bc01480570d8200a402e80570b5a1aa4392874b2b561d8a014c02904ce00a42b384530085035e34d911f0d3d010e014805306d2006c2d885ad2b5608b200dc01b0d5244bc05b8959203a1fc414c8d9e805316b4029836d06d60da438d86a90ace00a415c80371a4a4d4c22286990d3e16c416180f7008644bc3f88fd929ca0b9409b81a701ae10dc1cf82b2834f4ca498791d6826f0db41b4852b261e105a021c5b10b5a08b4029836b06da1aa401482b9006e34942d8871b26a61a7c34c87a90b5a010a07bd237119e022a021c1932b560edc88d8b030bbd00a6029871b00a2010ca4680288087159c2c686a900a61c6c1b5836d26a6010c2d681370d32148c1019048808704dc029836d06d60da438d86a90ace1d94021858d29ca4d4c173869e8087069c029836b06da00dc13a85ad026e1d942d883690e3601443548725039e0e741c985af1a4a4d4c22286990d3e0b8c17388df00861d7c11640438d6e0b4ca1d855704da35e43d68d0301ee386436a8ec10602010c77b41cf80a60dac1b680370e72159c22785aa834f014c1b5836d006e159c0d3413780a60db41b58567013200dc09b8209034f4c3c222858c826f014c1b5836d0b5a0da438d86a90e4a073c20b912f146e16bc1a985d30d3e21b410e81a70ec5014e35487390ace2594a87862f0c5a014c2d684130856074c9b782c91ec615fc11a8037030a04dc6bd423580c216320e9c42b0b5e16c420980530b5a259431686210c5e543c02886a90e72159c392858d11be01841158441046a074c4da80372882195a11ac5670b1a16b405e91f5052e4d2c7e08d5b046a13d2215c5af0b62104c02985ad12ca18b4310950f0d521ce42b38725057210ac97c89b51a4a11fc46f84390882074c332934b1ab511066c58762887355143b1442b80a625942b3858d0d5216bc02d842b05f1104ea8789650c4216bc3548e050d09014e4b2862d0c5e014439c8053082616bc215c3450925104e2b38725295a42ec97c8163082509b65e382c5156e2d147bb8a1e80a716b439c805112ca18bc31680530e4a16bc220843904da2594316950f0d5235ec215857e8873061439c8fe688571ce402889650c5e18b402986a908560b0ca8787251af616bc24e80f10872110651d84928873061439c84191a6a4e7c17c442b82a6103400e89650c5a543c354842b1af612749d187a68857054c2d6873900a22594317862d00a61a5ca9c8f5d02a610342d689650d2e1aa439287b709e242a479b426d841a18b431786a90832450c89b933b1fea03940798057243a208c01b8ac102a6552a029c6a90ace1c949b79153059242ec09380531ee20bda09bc6a90ace1c9409b936f22a60b2413681c7039a35d48b792f900c20e1209bc20d0d5210648a1913726763fd407280f306464214411869d1f5604dc0e28da088271aa4a56865f1ee254c40b4440d8066364439190b488031c8c845864126610fbe09f837887a34cbc8ae43c5991a1d2a1dcd06d1495035e10180d68757431c1f443a381be3ffa1d0c06b28390e56313865b1e5e1a621b2c8610ea10d860d0810d0cd2022a19fc05115d10cc607386f920790c9631093d321aa177c2aa430f83861f3477e86a7248a55dc34d416182c2079ca78430d861a269c4d485af058a39044d2430d8d0226a217dc6a903750b2e02883d0858b0b2c16286e885972704340872105f61d6c46f897f0142046416581b4861351bc183c68103690bee4d582fb138619ec95289bc85f70bec4bf80510232076c165c25105950bee4cc89ab00a2270c17589a307ea1aa408c82ed88423f6c193824d146a0bca175d0791ec50b5e2f1875485a31a0c37442cb91da535a162c68313810af6126855080df5234037416183fa0582057d36f015d0a663548bb884ff08042d042758d6a3baa135c62f136d099608a932a84c70ef43fe425987722ed2125c25904950036365800c84c314a422e42458e6a23e211ac6b51dd108c604d88dc845718841ca42178bce28220e9d19d03a507fe392882e810f189c04341f7827a07720f9c2b51e0d03a61fa80e883b7076c0f981b483eb2de41968a6e83e707cc34086772a9a5234202862106d21c8c94c95570cfe12443748bdf16f229bc8df915a83e71a040f9867f0b5a2d145ef8bc106b21ba41ba8379208619dc0a88d29044a2de20f9c67f018e1d8c3748b791dc6369ca4c41f1a68e2de20edc1b50d022c2a0eac25705921c449bd8d7c836b2f5434181b516ea028455881d5160a2f541dd8b4106b20de40da8b7501422ac45ea81db17760504a1a41db8b5e2f520eacbd50b5e06d45ba80a115622eec5ea85b7253e26ea0dac1d5179606d45ea8bd7160a076c02881f1143a49442f0913b178907c655881d9096216bc3de41b583b61ba40da8369124644b453441db96824d1c5eb41b587e22f5c3748d3d036a2f420eac5b317a906d633d8bd4834b2b740d287df036906ee74084630c2e282a0dbd52f1ec506d656e81b50cf62b620dacadd15be2a943418adb254a34f454981a507e23d8c54d41a5836e2a940d28adb036a2b64524917315bd06de0d28adb036a2b6456e93e9157622ac6cb8ade836b19ec56e41a58d06) (ReplayFast.packedGroup 6 0x24c261827109ea373c18e867b22cd0716a4b81770122023c049839505ce07146db93891b76097c895839c84bf25a41fa88bc838b097c0e242e78122024c1b6894a84bf174c0bb872111be025404787411bbd071635481c50b5e05dc046911109920b9c6cf82c30b6e097a173d11109921c8446f81c5011a3eac3f8425f85ee0bd484791ad0706097a0bbd49702ed0b9649c9123125109d61a9894a82ef02f4048809302ee09d417382e506a60db446642e786d6252a172c1e7016202dc04691530d520b2438d83711e120faa13ac091012a250c4b49149126505de0f380bd07260e6c17288d1121e25a4374853102ee0fc41fb83f5114a48f445e4177873602c405b8091012a024c73e8e6d1cee0c6c13a81770a360834a6242e5817a024404983d5072a0ba41cf8e6d1cee0b9c172831b271a20921cfc091012614d448a916d11650ba605e82e90a6a0e7648a83f511650ba63908091012639b4174874b0e7e39d21cdc55d208d0e560488093115e3fbc028887c87270f544a588cd0122024c1b6d16d02f90dae895891486cb0244049916c86a702440498353119224e48b688b686a7024404a8093229217348a288c4810f021c15f434f83ae3cbc3908731252e16ac26580f10955035e05880b7017a0f540df81c3059203ac05580d7010e422213ac091012644ac468896922da22f2085c05104e9042608485b3021509d64158e0a8217042c08482b904ea217c08487610122023c89991f311190d2e93483498d520b2471042b98b5a249213ac22102130ae40848275066324d40488095229225b2171c82b0e950ae60848947052f24ac2d791470011042613a810882170144415410980a20a5c42f8947057202cc488882b021244ac4b34109838e02340488095011e024c3af91411d921c446508ca518ea146c1d586950212042c37742b980a2223443f88c0852f0a5c14cc05111190a5e048808f053221d4899892503c20a5cabc42999c7224944a38095011e413c4b39127122202440498d751fde230214bc459012a023c049883d12aa3acc239891084eb0144415885a844f1c642b685690ad6035c5878eef006d05ae35384f109f202e407b40c5831603143418af10b7d031611a8f010812101c34180c51ae6241a062c18b044e088433f85fb069e1d7c20f86d102d61ab435786dd018a16b46ea816d027e11ec7078e1d1c3e001470b8d010a0613543ed416b9b4a1bec0b6813f02d508d61a78235005e0ecc11a854d0a9e364a11ac6830ebe062c8c0822b8e4a16fa104c6b906c9076e04d809d01ca039ca5341cf83b62ada0d0c01b031f16b42d8822c826f43440d2401b8052159c2d8801b031e16b42c681ed017a068439a81cf280e4ca42d58299088a04da0e7c01b031e07b405e8029039e1dc400d818f0142068439a81ed017a159c801858d00521c9409b8f5f08960afca0741cf8142068439a801b031e07b405880bd0ace163480185b100521c9440f84370cee44bca0782e907d5068600d818f03da02f42b390030b1a16b42d787250d52237c11581a105321d8c7af8f6883431aa439288df0b6200a487b843711c6063c00d81ed017a1c9446f84370d52159c2c69003045600a4173869f0ee23d7a0c7c16502a6159c00d90030b6200a40d081cf0cfe413ca20818f0c5a0afc1649153271611341f59083252d073e0d085ad02a616bc2b3801b20061c9435488df010e0afc16492690ec602741f5821d218d068601481a1039e10520d0c58b0036159c801816502a616bc0148209209e06820e7d04f0036162c2b3900302ca054c2d7802903431c9435488df010e392415c8b3103420a5c0e741a18b5a162c10e904f0d5209d439288df1c92068421a8234857305940a985af0ace006c80180290e4a192401b83732592073a14bc0290ace1c9439a90af06e608fcaa04275817a0a1492542358d5216b42d7801b0aae228c2ca81cf06960e52104c58b0b5a16c40d085af00521c9416588df0ec619fc59893131d9a359c25286f31da1073e1cd86848037079411a8af10ace163400d844b088a11c43d48021006608d405085ad0b6200a49aa8725039e09d439a953b041242bca0783e1038e0f942fc833106820a7c9ff42758036159c2c68471145d073e2b3858d0036112c22284710f52008411a80a10b5e16b401486850b624d5439287352a760824a0781c71f8d006e11a85670b1a073c1a0801b08fe09a40f38886803709d400d41cf846a0d0411a85671c5e02f435a85af013200a445c8665039e3fac01b81331ac6179ca87868484eb08d404c85670e4a070c13a86b51c5e02f414b90f7039d09d64408274853316bc2d6924d26ed08d62d785670b1a16b439288df0ec619fc11a82750042111c370842884eb159c2c6847f026e006c80c8714846b16bc2d6872511be1d8c33f86a90b6200a41658441017a423c8b48d5903fa3f0492f841b232613d49898b312a1e258c3d641d38d5e0d2477941af835e2a720e7cffd05f1035e01a86a90c5e0b1c06b41a7964a30dc6158c4b2a022d8a0c7c03723b250fa09bd5130b19014e20681688087480418640298e72159c02880530e360dac1b680290272010c09b81a7013a4d4c01b85ad0992113426285b1034240ec0c785ab0406441a0c7c1750726228c0c782c4834f00a42c5804300a60dac1b686a90e36)))) (q (q (ReplayFast.packedGroup 6 0x4b844f940939b5a0fc404941bd92f6014408c81bd13e63bd44c181c59a5a376469541bd80a204640a2840a820f041c4fe41799a5a1c1c6a24177827200b2083c051023205dc4f9810713f205e44bd892313064d1c4d488431aba273472d89d70ad24b6c126838482f34d1c4d492f3083e041c3b193471352071c0bb805102320f5444b881d10824ca20bbd3471352041c42181770ae24d1c4d4806f02ef041c4fc89231305042e8738582820f19fc9a389a9004e27340288119083e27cc083898307aa25ec72d89d7021315a4a6492da820f27cc9a389a900a2046420f884304a20ddc1be917906aa04e44d08109038e4ba494e9165020e264ca97410980a204641288a4d027d033e33b8150819319fc4f9409585921092049c4231365024655f8a0d014a292a047c6a7097a38cc34c408d8e3a0d541bc81390f5219a48ec407180de1f8a027c2c90ae20c92000d1250001003e77a81b480030424000884d009e2114007916b0d062172027c071009e003c14b940b001d01c6027800101220254892886322922152027d125009e0004431404fa24a01c4000808d012a023c0278d5d10a2024c893885c812700040468d5d10a201bc42c86bf078e341442740718d52003c390810900e2381c46640718d52003c000808d00e235740378e0b120624f442b8091012a023c26d81e108b2119c09c916f001101c6354800f00020d94425817d0eb247cc43d8091011e44cc2dc88b4809f000408480910126212c8b6884c801f0004892885e8003000400788750212234c0478093226a259c33f8955107a0a62007c04f02120f54000800f1269013e000804f1181003e00780010122025489182b8801f00044a383310002003c454804f11820424aa188d2809f0004028887f1119003e00082990002251c0078875000221fc460810907aa0cc2007c1090002234c04780931da644d44aa867f12cd0006084810b00020714067800f113624e433d8683078e4a94499400f819e01c404780930d06003c43791351285003e0478093117606f443c40018e4203241b4800f03d21a5c00083e3077e0f42007c095011e0ba40f38001812202540bb817903da07f439080c906d21ccc22a81c503d20b3c0468037009e02e4797889f077e003c00080911a7639c44108e7483fb05e406481c3136905e606481c503fa0efc0488095011e39cc6ef81bf02f107f606481e9059e0da43998721011a024404784550d2e4c2401b8057077e36e41f183d083d303241df836907da023c04981e71b95075e0a08008838b014406481d7077e07120ebc0c900e202cc067882b090a075c4a5886f12864bb445041d7905612140eb886b225621ca0ebc82b090a023c049913512d222c445240cf8192233406788c90166231c028882b090a44ac46840cf819e23320e2c3690122025404792e9038e10442078e731b72131c88e40cf812202548a488d48193033c0648095011e07141df81e71bbd0716048809502ef0efc73940cf819201c404a808f012610540bb80cf10ca231444983f71d6e379c8c288bd065a3b141889420819f05dc04880cf06ca05de04888af11aa3f9444a40c9838a01c4028817701924d1c4324177915e21fc43e40c9838a03242f0868302ee248c45e41c580e2235443c808f01261a0c0ded13512d1033e87888ac8193024c0de80c9019e023c0f38dd082ef4c8c3958176819305dc06781e7019e06f40e2864b011e024c0648dcd082a081c17a84ab1b9610cc4b1915e819307a406481d683d30fdc1fe88ae83af22541fa88928193023c04980c8838b023c04981d703fa07a46e680c9038907a60478093019210520ebc8c50122024c0f481d707b507f646288d5011e024c6e9907f1b9a0fcc06488ac83af235446283f3115a0ed412f41c58e9a235446283f31159033e06781bd8d1e1c8463840cf819e1c8402882e282ef19ec1e340cf8122024c3a08e6a81930efc6e54071837a05dc0388dbf011e02540498dcf05ce03246f3933b1e2d032604a8071011e05dc0648df1038a0b9c1018def0e9a09d2064c1bd038a0b9c0bb80711b7e075c1018095011e41fc6f38731019216ac2b99386819302540478dbf03ae36c40498dcf0192525c6cc40c98192033c04a808f0c9619b41438dc8837b0714173817700e236fc10180f1082e06f42f3910d0b5e466a0dec08f012a024c6e780f31b7e03c420b813523261c847118de7037a1a4c6c441bd812a023c6f78df10e9a252c48a8e4f11f501c610182e7038a01c407980f10a3a10640fe84bd069d01c610182e7038a05dc0389011011a09dca2788b929e606f41384277869e4042138c4c11f5501c639882e7038a1a543908071228607f48c984ab21d907f610181c502ee024404a808f1b82370c6dd874d0b5e0b92038c20305ce1a540bb808d0122023c931827705de4e240fe8dc11b8607b46dd874d00e209c213bc20305ce0714390934f1e5e48b4265834f04060b9c0bb8091011e1a046de8091011e16bc105930f1b7609dc4864203840607141738177220a1cc43908dbf2326174438f85f9011e0254291851f0c4e0f1c6f68dc9053e377a17ac08f01260f046e542e9877e377a173c17705ce0234164926920de4042173c08d24be0b2480881bf29e507161ea81c484e3231412fc87f112107160e281770d6a525c0468095011e) (q (ReplayFast.packedGroup 6 0x1bc5bc875f23ba074a037c04b00de06d420f83d5143e07140848bc08097009c5a2867f1662014455b835900522f047f88d2d1fb604e40258a1e873f45d4453439d90a6351c021839b8b622f0204dc09b013a43921cac81b04f10e4e1b79390870702c46cf436d8ae201c20a4c14903490dae5b1825115390d9635283b084e308dc138435386a6456c33b81510d722f7a1a9c35306bb456c35c80ce86a70cb41a986db17fd0d4e18c84590c42455c610915b0d6e1e5c9ac422f9e6a551c69b822f236610441f4434f8b4e1b52198c3cf01890bd65c582f50cf62e1a192c1030a0209d217acb8d05ea2dca188c72b0d721864476878b0ca90bd61888b890d720bd42d98b8a85eb0c4417a8b88862f0c445c48af916e60c5c5c38b8b0e420c945c283310eb22e3435c921516fa3c4c52d80511da62a82198cb7306222e240048317170e3ccc5c643258d022e2a18bc67b17150c463418b8a85ef2c7c8bc8ad485eb483400442e98e462522173c1e712010b96386872328f9000600083a084c3000413041ab800206aa171c0011f390b860008d6a857300049f0429b80024692001c00100050a660009222852f000467f40178002005a13bc0010ed109d6000879884e300047ca425f80023e3a12dc55708f635e41e48ed684972dec510813d06f23fc41aa8d0b168d091e9138abc844f3a4c09142078d720816a23815084071a044ed41ed8d0230a20e0c67b15a106f6113858c832f34b46034193979230cc2db8c3313c616bc3408c2d00a22b5c4168c0881a7257c1c1909a819308140968316812712c4596407f88b24e3a023c4591275010e0288043032e27ac02380c913e60c6422c8193012627e403f8473058a273406991f080ff064c028811900fe0c340d9c35907dd011e02389b3032625ec03f830d00a204643358deb13ad065e06489f3063211640c9897b00a20464310809313f2048c4e691571a46275a0c9c0c913e6188404989f9008e26cc47489eb032627344fe819713ae0b14799853902a21b5435b81b28087046403f80428327024c4fc8047136603244f988e913d6014408c807f061a0d6473d81238a6a0c6422c88150d121b5203fc0c913e61a9402389b30e463ca44f581bd12f603244f98123139a024c4fc807f0326260c069824d09b212fc17041bd8126048c87f89eb13f203244f989cd00a204644408193049a09bc1be81391b3a23942fe41938d4a188418c845914160b12091c047136603244f990f313d60144091829b08b211cc05989d7027e160a091c09313f227f406489f311ca496406740c993fa000404989f900a2046441f80c912f6048c0c9837d037a050c09d874f0ea207ec162845b0daa18d436b853d0a5a1874180877283270144318881d049a011c4d9834101d60c34091809303da512c0c989a0824703244bd8123139a1a9c049863100a2046435b81c12372189c4f0869b056a080c40e82c91be60c32101c05102320df409c813f222a18e2064c123139a024c318804713660144421819713ae07b43138e31103a06f406486b7036608844f541bd80a23ef408c40c9824627343188843032e011c4d980511c62260c0de81190e9e17848a688e513d600bc06441ed800227e40288119008e20fc0a881c11a7a18643958d970caa4964a3784b30dad06f62b18123139a065c4eb8fc5138106ce35391b90d3237f44f041978ace024c4fc804713661a9c3928f2913d6210c028810f11ca49640a8862713c238bc0cb86b705de1a6412d84ad1342172c86292c3035a26a41f89216832f024c4fc925902a2210c3a7872d032e2682087c6a70986043c2bb8569036611b432b8f3b29ea211c12382ba824707b40288119037a1aa4318881d099a024c4f590ff0246275c23381fda36e18da091c09313f217f42f0812311c907b60288119037a1aa4318881d008e26cc0179179134107a6164862701560d2c98141bd812627e40dd82c481933b4c4d040938192011c4d9875f01261c9446f898300a2046433c946f02a1024e2df80930cfe27cc33c81068127024c33f804713660144442881c812719fc4f989cd0cf2054468282c4808f07a40de8685008e27340de89f9012626a403f89832b120b120f4c1ed008e06f44fc8051023218c44e692ab058a0bec40e41bd8cf20544023867f139a27cc68289c081274d1c4fe404793fa011c9a3830c808f014408c804713f219fc4f9809305922074955409380a2024c02389f91f1a27cc40e9373020f23b40a8404781261a9c08389e1008e275c0de81e913063f4c45c41e9a3760fc41f583e7035a1c6c8439122837b024c0288843056a0b244c1832d05ba46ec126881d07e20c6485b846f1aed011e3688843037a011c4f941bd8d4e44bc368841f0ec606f44c180510c62207439280930d4e04644219179134207a416792df1e5a433478741e986d2024c35388431c8a41341f685490386433485f41bd81260b24a2787cd049a014408c884306ba4b6a049c0510232210c0de89d7012627e40f4815103fa27cc49188ed130609340468d0a83fb024c4fc81bd13ae210c023c6210ae2455c4c1824d065a011c8ad41ed8cee27ca0f4c627012627e402881bd13ae40a40838119083e210c491898305920afc046824b07da265c3e58d4d010619a4a994093837a275c39280510232107c04989830cfe) (ReplayFast.packedGroup 6 0x3184082ccdb0187128c66b406ba626334a007c1b9001d00b61fa82ec801f003c035802d023a2ef495b85b7058901ae0078051005a19ec559402d824a01ac0618b7b021200b41b48d0b020a4f5c0da402d80d6030c0288ab9020a06d447e8125168e0d64476892d06f2093422c8139024200b40de8aae8243014455c800f1442092c69682c50b7a2f0a084c06b161a01ac0288ab906ae1cbc08281b5125a484c25884590af6158c09c858d1785013e0ed8881009d01ae03580c302121ba435c872b024a014454f92a50ea22a3c1f88f631c5101ae08481210dd21ae4395812505a623b46cb87510e9e093c0fd82a70dae01ac1858147064a22c47cb82808187003c061885a824b04140da8143024a51bc5384125836a0714434813b001e22c434186e9024a1ae436b8d3d06520cbc18883fb1f2e09d20e2c1b528de050e09d80511572291c007868322e61ba209dc00f02761d6c050814315721cac1e7868304121ba20dcc5af001d050e00785b70276003c05082c506620c1c374814310d229c40a3c6b90e561d4436a874f03f60a9c36b830b0571050e184800e8277296408281b500a251bc54f41258c321ae439586530a164962061c00f05a201440a180c30e8e003c390907c818704940618a9f02760cb43548a4682771aa40928a4701862a7c0dc92b5024a291c555813b028e0da400787330e420f9c1f482b5059a1a340d6936d0ac6074450188d70b922ab20dcc0c3024a2a7c0dc874d22b506e609280c323762a7a0a3c0c3024a2a7c3548a4704e646ea0a1c125157104ee35480c3024a014454f8a97148e2ae41fa810923761ba2092c1210d5204949568a70824b030c092813b0d4e2dc209dc00f05a20494354813b0d4e298a09dd15b024a1ae4353800f0cf62eca092c00f05a21aa4092800f0cf64ab45358c55001e299c2dc8a64824b14d4354800f0daa1ae495692ae81871aa400780a102121ba406193e91556049495c81a4824b16cc00740c38186003c33d8105036a2c1c08281b5001e4fa4a378a63125a119c67b4121820a06d208ec67b001d0426341800e820b1a0400740c3805e1a8c37486a5036a003c35493e901864ab453192b914cd030e050800f0d461ba49f481a525722aaa058c0b1016e3d8c1b4952f22a649a40e18efc8097091c0d2401787d20f9c76181bf0185003e0828017001e2de447b804b143e2f7c08486a911622c2c1a181248213005c00786e9023a06d453781f504a2042208ec00f16f204743598121024b2d1477182ec8243012c50f8881023b29bc00780170dd207d4084824d06a62de2084c0170dd2003c5bc8fdb23760b7420e8b448167455c239826f04ba549caab404b80962f7c00781f080972d1405981b5009629bc1ce8b0b06d2003c5bc88f7038a3d3c6858bc1049a099c78792da81670e741ba8631039d012e0078b79002e248c374400f81422adc0258a1f016629bc0848bc1001e18c40a284b1023a2c2a084c0170dd2028455b804b143e04240da811d1616214c8bc8043049a04842dd8bb7044e2f3208ec0a1071a073a084c0a1156e02cc9568a6e8167012c50f80a1156e02cc5e0814502123fc45a2410981422adc20284b1161502ce0258a1f01422adc0148b0b012b12c4037c13d0b62010a025c06f036a012c5a280a1156e23dc2028b0b012a3b4c537409585922c9c3548e59049a07a4083406f80962d1400b86e904422f340508ab7018e1a943108b0b06ae089c5db80b3178e2f7c39683790cce0422025c0a1156e0884037804b002e1ba45e680c71616089c5db8bdf2a0223d45e3404b809629ba037c0a1156e0d6400b86e904422f3447b834106f23f6c09c824d005a56ac8428bb71af2027c05b82c70246137422c80190791005e037811d2a7a025433f81b500a22adc00b8a6f04a216b45e0837d0b6a410a00bc0950cfe06d400b8bc72b0e2f042b28125068a085c7c18bb6824b005c5e380952b0e2f042b280510249025608e8b7900de0da40a38a1f02761abc04a413b94de2de45e68147143e005c5e3811d00a22adc1c688f317be178c0e78251084618041be837707f60fe40a1813b0e0a1c041ad84270c6e1d3c13082e0828f005c5e38bcd023a014455b806f06d2051c5378bdf0cfe178c0da825106ee1c1c38085c9029b403c86b4147823a01bc47b837e823b041408e8b0b17be1cb400b8bc706ae051c9688bc0823b047433f81b500de186435f8150828f051c3af87d30239051e5858bdf16f20fdc3968017178e540c08e81d500dd0476585867f036a29bc0288ed3156d01be0288ab700de29bc3578b45002e2f7c08e814d143e051c7f8875f043244bc4df414d979a01445a28bc703b237941cd826c823b04740a3cee316f22d140288ab700de1f94537411d80a201bc5378017178e08943358bc1208647a2037c05103a62ada025d22f0369005e082804b14de170447b837500de076433f81b504a20e0c1e98027038e4bcc0a68393072a005c2b4900315e24d0200bc1b511e62f041e4847b0c6e3a3c733861d0c3604740a381b90f66005a1c1c04b14de074e33f81b504a253e2084d179027214dc5e0406f8cfe287c0258a6f036a3bd4a7f8bc080970414037804b143e2d141ac8d2d17be2f049a3904f16f101be357804b168a23dc7ed824d068a421417c82c30705012e02586af0592))) (q (ReplayFast.packedGroup 6 0xc01f84a5094233bc44e8cd6807f003c39280010102019439081151992339430280ff0dc616fc675859903160c0c2868c9b129e328c0328cc901021b8c67583030316133400086d1008200fc65683351f76107c1738c7e8083019466480810dc633ac181818b01fe000436887250e4e010463f805900ce0b4c05e83331a3e1f5c647877d0465019e02c922080831d2404f848b09ed000e266800100ca1c8c39087250e4e000c66580410c0a13ac2df8c810316203416982db0dd632ba020c0410e4a33bc7a580c280831824000400380021824392800f0946000439085bf0b32000c64f800f0946019404087450e921bec39187251dda0004032947703161c4409d8cc324ee1934671890904463d22001c0010a2a02043888003004e4dac2fc400380023c8427580f909be1c8439285bf03161c8c8cd84cd0e1e1704a0a81d9000649d4641400381f2062c69c87f90efa068c03e40018006227400040038002000c390819b0c2208aa001c0010006019c020808119ba019439087251932331c0fc86e319be0c0c2878105031628a2082c065198e03fc17140678a7e000c03287230e8a1c943a48c99198e3354507844508f63f0c63e9597099a32ac1e282db0dc9000e000889d18c100060338c6100ce000c62b859d18ce31ac0008c65010b127c007400180ce000c62b819f18d631b428080d301021b4439187210e4a16fc23d919b0bf613347ee85451026318c3ff8c5b03f60002033c003010201943a287490df61b4439187210e4a019ca3b81250242021400784a3094a04c423d919b060a13340828cf1199616fc7ee85010bf6338408e8544810b1674677800f19ea142c66d8065199e51dc39187250942339c8cd88131fba3e7c6618ce3071a0a5c7eb878b0109048603280810e8a1d2437d8003024a16740cf81208263167408a4125993e14fc0078305094a326a08ec7ff060206aa08acce519ce128c63240038e4a1d2403280810cf205d429f89630e8a1bec18284f10e461c841e4800282130bfc08e8c5a8007019404087450e921bec0ba853f0c760084019830519ce31946648ce90a0207e40848003197a0a7c66a41098e4a1c9c0c5818d02de323a069c06528ee040c62f4085855232ca040c00f0102042408a87230e4202146358c5b01a631940928c590d0a08dc32594672b261f2462987f3141e518c6338c6909fe0b52092c08528c9034e0429465022a0214635849f18ce1c8c39086850cb631bc281864b0102040c0848c5b00ca1c941598c590b3a0a6c62b81f918da18247a540858102042408a80650e461c84392872728ee021466180d319ce128467786850c96336c154859d1966327ca3495931f5232143bc8fbf031606340a18c9281a7045404280d30552336a069c7230e420454342864b01a633bc0848cc3010232cca3495930f9232143f99463294633ca069c7230e4a11ec08a8109198602043a48445141e3f0ca4e8c851966192cac94085810204243918725094a128c0428cbd197e11ec50790f9060a133463c8ca7198a0c0c3698fba810b128c25280850552335439290f919ad021604082ff094a042408a80650e461c8439282b30d0a02140928cad088a283c18285950b3a565c63b8cb7196a3254644850303f20952042c64b05fe128c252806528ee51a43e08fd71f523e5c3c387791f7e0214948865b0b3a33ac2ca8c9b0a060a64674408583161c8c392872708f6466c50284cd0b0a02146488c81031a518c64e8ced0b323f7427e8cf1052e3382042c18b0e4a1c9c3918a05141e00142ce818d18e50206084811500ca1c8c3908725199e317c65c947701021de47d4800f094a128c6648ccb21f20c143428ca928d65032040c0650e461c9439381311992056c781901f010202146548c7b007a062c6458cc701a638440b680bd0505056e032813119921c8c39284a3199611145079597191601f42ce818d192d050e0f5816c82770a7c66d41098212047408a8661053e0482092d47f19650486082800e822b1c843928611022a066c2df411d853e318208ac1151e7218442af85130a7d045e39087250b7e181429f40f980ca03fc07c8c7a82131c8c3908684807f00fc632804d18b10406250800e81ab1c8c390868680d733542758c7c807f010401f8cac80cb01ac385871100ca0354a29842d00d5035603282910239019614e82af00d60cf408e800f00ca039c078849b01aa0ab4084406580d61c4403281212065019608e800f055e050c035806503160f342da923f0202336a032c06b042a0192035c11d0cf20494388872102760ab40d8811702b644040354101854a192c6308007195604042518fbf19ae1de432d8fa92476337a0d8c11d001e0abc14e82ad027604943258cdb18c2001c08084a30362335c669865b0b3a337c64c8503050d06c672e9194827704ec0928201066e106a09dc2ad023a04943908cd30e22353498941258276061c08e8711024904ee385871102760c541898fec827704ec0a1c679023904ee08e87110e4a1c9c089829124ee003c09d82291cae03d424d82ad055e042209dc7230e4a1d2408b80d501ce3bb42ad40d58e1a1c2c06a8670824b0ab477d411d8e421c8c08e868482434dbc6da411d855e0ab439187250e92318437b8cdb001e12942518cd519ae11ec0d88a0f09e9030e061800e8213) (q (ReplayFast.packedGroup 6 0x14456a801117da03546158a8304a203fe1bb87050c6e03d6231800e81ab19fc6188193002202045f640179b2e0542008c001002230c43569141002e2d6c0c99347172d005e0088c3100da19fc615953f1506014456a8251002e301c1bb87071f8a003a00bc00100da004461886ad22b2426449b867f185654fc541805115aa094417b8369002e1044207954901733ad48669341006242fa057cb1f22f202e2024c3692a5e0f9caba83e880230004007806d002230ac2f38a830d62064c0248f2906ba2e5a024cd21184d00460c9893700da004406a86b513aa492c12685270daa036c16194870272012471b8ad4802300445ad80ff00222d6c03682f100a2041456a401f8c2e18ca008c06d003e004405780bd1506116447880b980a22b52057c011017203e403686d1126e042448c80af059a03d41088172815f064c07c874700da004405c891902121c5454186310da224dc06d915b172e084405780f50e361a14366869a821303e4368806d043a087c3b140b98326149c78e86d51b2e1adc0058150802303e43a3806d032627545418109059e0b3405c86b70d720bbc0a8800d001600442938f0d172e08449218fb6802303e43a3893700da1b0c7bc80112a5e2c7c0288ed315a902e607c8747126e01b436a915b0a4e2e5c3618f7909e202e426084bd218e35da084c0f90e8e064c49b806d0f9a036c36a915b0a4e2e5c3618f7909e202e425e951081b71adc103401f81f21d1c03681930212007c00e8d490172206c030852701b606fc27b86d51f6e1adc35c82cd0409042607c874700da18c40c9893702122a0c56387cd1aee47641f883ed1a7a070c0a8959d0d6e1d448ad872d172e549458f410981f21d1c49b806d017a0b2492f87cd064e476436b91530d6e398a082c1771fe103e6000907c80df14cc007406d80de16d4036406f80de010c101806f00da010c2dc806f139e25c402881191a46034e232800e812b2c6c33e8b1c80ab01540ee406f81a601bc0288ad503160254028865100de344c60340d38b5a01b204aca3300df16cc036c06d0d0603e2036c06d172e03e433f8c2b020a2d6c069806f1506014456a8a330052025458f406f820a2d6c069805115aa28cc128806f06f9034e0288ad51466301c0698ef51505034e519805115aa0bac06940f981f204245ac806d020a2e52084c10900da2e5c03680f900a2042459a8a1715460d6469685af05e9042608481930846003c29c834e821301b407c817d171e04169a3819281f30414088810901f201b4028811502062a8a08ac06d06ae040c69685af062d044607c8051152201b457d8b1d0846248c1f88a4f225a109c1aa83270295042607c806d172e064c4588b1e820b03e4508806d142e040e458819281f30004082819300da0da407c8103172e232c52e810907e2103c20891531c8e3c4400e803317ea34f45c94103820a03e41b481110206432c1b6410986d20fa46d787330211040e5418631020504460c982eb150629f4399842307e20efc8e2883514fe09ec39589d082130efc1d340f980da014407c8923154503e60368109255a248c07c410992462e5a082c05115a6041454091cd255a30a2082c06d05d62e52081c68114f903e63408b9080fb0004789406d80da03e403e805115aa28cc0818b5b06b200a40cb410381f251b403e40ff950601449178ad481f32a0c0288ad500fa03e40638c2a81f309444768fdb02a254945ad407d80da01f458f8a3300a2025456a40d580a22b549568a8280fb01b4028807d15a9034e6a38b1e81873ccc0c94081801e2bcc067407d94662c7c6a38c0680db16cc2db800f00a216bc03681a5146200246918465234501b62d7800f00a201b403e8d2106622b4a03ec051001e01f41988d2103d901f6028800f1a420cc44168c0480db064c2d7800f0cf609f44ee8f3313bd01ae3418c2880cb16cc61140038c5e00c4167836f07260aec71e40018006000403282ab056206741508cdf000e1674036864f19ad019603e8003000201943a2874900d61bec0d4811680d7000c000870b0e4201aa03ec59500fa0004007852700ee14fc24384a880fb000c00080650e461d1439087490df61a1415882a10556192c00180651956337c64c8cdd19b6331c00383030a1e07e4081827080db000403292371956331c003959318f901ae15082e480cf00244b981a48007000c1588000807f044428b920a8007003c0338cdb007e000439187210d0a196c0018cd680cf145c0008111007e019466387230e42156c15580d50d0a32ac66b82a10c96001cac9946918fa01ac3e49471087e1fcca508cd8807f1b8c000803f19ae18ec020c0211e8500fe000800f19b6000e24f906319a900060018c61000600fc633800f0002319424f889d18d50006391872508f6000c01f8c6700da019462f80810e8a1d2402084eb00b6518c37d8c6b0902034ca32810918d213f40328c5f0e1a1d24033869f0002148c3888795063a4dac88e40678002020436880650e920b4cac282f304be07bc436404180061c8c392847b099a019462f80810da2314c0208c6f06063eeca328c588083314c391872508f613340328c5f01021b443a486e309ea111c7e18c591f760bf434a8c5c807f165400040038002165400787230e421c940018195001e1c8c392847b0002099408a4003801e) (ReplayFast.packedGroup 6 0x10c04681dc816302345b18deb182d02960468b6303ea0d6405285b11896004461b808d16c601545d08c171bca086451f40a5848a28fc2d88254811b023402880d0811b014457080a500860154125805115c2029402180551742312c4ab8c37267a08545788c4724b20544a87800f011a0f2c2fe40a580a2029402a8219174102960088a3f0b62305c2b28c171a8a2b8202ac1f5014a004402a8c170aca02c46a28a3e80ab015454380b1147e41dc1464055849e02940588a3f189605ac99e9251164a00a460b814500a905ae05280110162080c51f40b1849e312c20f80b102d6006c1198c17045602f403e861504361b0c021845924c105ae1278c4b016204246238a87065a107c21088b107e22c941b483e902d6088a0eeca3f027a0822068c245014a2e8451f8ae101a2010c09e84b1164a44fc0ee40d1848a28fc57080a51742085c60b814504b2034210bc18b2049029612780a51895015602a8422814b108c1fb8b2506d20fc40288ae1014a305c95b918f13e5029621183f7164a01445708245083e28fc0148a87042e311c0138bf7014a11d481242559a5a305a127cb63268e312a122c10f1742312c12283c3084509160878ba125e602c2087c10f083e093a087c0510432010c61b8215048a42b461b8245008608544ab810e849f08845d0424b84962c9494f8226849700bc5d0424597ee08ee727800e840b3c2c7ed40b1816230dc1028245150e1d4c8dd92d31c8502c611d824512ae02c47ba925e84772c94028872d048a30dc86b8245083e0044928856f0bc208ec2ec4245883e0f0c61b82050bfd08ee61b8ba115c206b411d8011038e43845b1423b8bc64aec86b416b81f22e84368876300a246ec5708c4b038e06fc0e1895707e20fdc59284b9059a0b3c2a48ec302d6305c22c92610b6a27ca119c22325e6004400d8c170d6a02f45d081bf038606b44ab805115c2532c2118b2507e2448c25c84ad0582100a111c2230e8e07140848c471742248c543422b844608ac0848c468457312c5d0822b11622c92115cba10e8e0da41f483f1237607145434223a5e6004409d8c4b174208ac11183f107ee0fa41b48b24845704ec6258173188e2e845fb92f30022255c0d681c3037e16b460b85650b92448c2568229150e46ec19683f107ee1d3459286d9097213444704229a0de0afa113c5ad182d088e0b98c4702762e848dd8a870b824e2c164860b22a60fac797836906e2082c2da8189252d085e4918ba0842b305c02892b715c108267f88b62840b17ec2f0913b2679080e2d68d8d182d07d60288ae083e3534c61041eda56e2baa0f4c6b5027505de76c8ed50b8a39ba064cfdb1fe209340bb4001800203220eac00109c1074e0008fde83a300046d641cf8002386a0e4c00117e9071600088de8383000412241bd800228ea0dcc0010c1d06de0008728836b000497c41b18002246a0d5c0010c5106a6000932e8347000412b419f80024cc20cec001085d066e00086c8832f000436f41958002295a0c9c0011df105ee000941e82eb00049ee4173800245620b7c0012635056e00092988297000498441438002426209dc0011e5104c6000918a824b0004854412180023d3208ec0010e95045e000871e8207040c1be411595d60d645b7411180024172081c4b100e5035600087191db502ce35490cb1ec60b240db8f4911b102be81484730d62003c154826f04d219dc11d93a3097a228c2d68d8e814719dc047c473296225dc04786b1016613046cd4095800240645b4406d80024bd2032c5f30392028a008c011012a0194036409581aa02542668011001e16bc0888531015e155c081863108c605ea081c0110b5e0254007810308c21a046004103815e00442d78095099a0f3c081411181aa00442d78111012a028400781a524ca0022088c0110b6e044400885af139d044606a8095099a0044007857908c204441e7827d02071a0423d8102822316dc008410381aa0254266800f0aae3b5c29885331849025604a93e90021030e451800e812b030c008800f17c2390404a40c38b5e004204ac68117d101b63418b95022a2e4c00785b301862e3a035c47108f24cb2032c05100ca01ac0888ace80d70144032801103261a0c569806b0d720702035c065002207040c9872b05be01940818a9100221a0c56983bf032634f4008873300ca0fc41fa88351531019600885b700d64ab40c988b100ca01ac0088923012901ae03580d5022e01b400d8111032622c4090811d00120504930837d08ce0934a5e8be68243019458d411d822e01b400d8193002202bc08e8c050cf6003c7998c02823b4adc035411781aa29ec008800f1a421a0c540406b8022080c03592ad130104161fa87e480d7064c03688b1133a20e400886a90d060d0c016830c80cb0044340801100d617ec032406b8022045c035800f00da045c08280110cfa2a042f3811d1c9e2faa08ecc250cfe308a08bc1110326041453e8117268e2d5a08bc06d125e1b441a141059246041208ac67b002104463408010820b02bc0f6801081ab16cc00840af8d060046057800f022203546158c3100222fb417d81048223093408286af068a0be404f801117da0354615846302124c7c613410980021ed2057c0af00a22b547ed8b5b020a24dc036834300a22b547ed8b5b020a01b449b837e820b))))) (q (q (q (ReplayFast.packedGroup 6 0x2942c1430b8b5a077c2d9804306162c4458b830d814a4982185c22509610c262588b2e860f034c02a430584e20de2181d46f1519061e0c389c8844b088402885ad044a16cc09f430180aa0bf606988f085f72bac0a28a4485ef2ba40378abe85e7031402142f19bc23b0416d8e8a827b04f47698a1285db3b9c2e28e7485d71cd42b385150a2616c487542e797462a32137ca4b20da09ba171cabf255a29ca14fc739044d029e07c85ad0122089448e80a683bf1a9c09d419b809e066c0488a0d15d6077c21181ad07e20fd41fb829f1539066e0cd8ae905bf013c4918a4a8337066c0d282df05c62bac7f4821485cb07ec0b542e3941a013c525905f157d0b7e0d682df05c307ec00842df834a3fa4575400f894e003a16ec4a3001d0ae6252800e80f701ec00742b18a72003a008c5d900210a9e2ee8010854b130c008429b898e00420e5c1cb00210a662648010851717c400842438bea0042111c5f70021080e2f78010839b073400841c7838e00420ffc575002107ee2b7801080a7017c029415f8486057a055d4a9015507d6865822283d310b48d041c18c420d92062c051018906ee358876683731be40e0415f8516057a0d7d1f7068d061e318838a80cb52342b8404f809e2ba403286b7030e009c9dd418795d6013c5748175155204ce9a38a9c80cb013c574806503460692032c0650022013c574817515522bac16b83f107ee0fd4a178a95075e2a72032c065009e2ba40ba8aa903ea2baa032c04f15d22bac44786ff0e5a2a541cf8029001e2afc90c8aca809f2bac027813300aa223c354818700ca189c00781bb157e06e46ae84c321261b5454e85272896158427a8203152a016c0ff41878266061c0dc8816830f1aa40278055157e06ec0074133830e069457586a90266036c1648a9d00da4d1c5544133830e06940d78aa903d204cc55f41af95d606bc14d8d3d053205420d7c1af00c907d614d8750835f061c0d286cb0d9a16b431386a9030e06940088aeb159615941588a9d03f628340d79123095a1a7c15a916d03e907ee0c381a5111e44e20fac06d1551061e0088aeb111e178c92c815103f61adc16b874f07e20a6c37f872d15520a9454a81f5030e36a20fdc6a915d6445c9e284ad153a35fca808acb00522a520fac21d15d906e657586b70d7246e40a84133a42a003a032caeb009e0154169888b02a21cac30c86b91b2e195469e92590dae0c2c0fd829b0571013e33f8ae90cee019435986d1009d01d68be91da80cb2a7457580650cfe01d40998ae880cb07d40dc8065157e0a9c33f8ae8854f2b2c0d282a70bc24822153d111095a395400741f583722a7457580291eda2a520dcc67f15d22bac00882a7034a2a740368133955234a406740658cfe18846a185e715d6223c574857100ca06941538011098607d437a88ff208e04cc0dc40658bce223c2b88a9d0c42350c5068aeb00ea01945548011035e0fd42d68acb224612b41ed82b521c9019635384c30dea424c87d806485ab17842f1821485a34a9c00742c58bc63e02160cae9034a003c29c8aeb0582004479986d51bf20542160c1a515d62ba400785391e8d0afe33b805485770d6454690e107b229841f892e285631aa416480db056212b42e681ad22a60fac1b483f10f862a52158c2bf144e189c1f88d3d02a10a9650685e31bf60a9454e42a785622a541528029054e2b2a158c2a52a022a72153c565054e179c55f921b001d0a9e54e85e31bf62832152c2a51552178c16486a9080a036c93d42a58bc6482455f86b50592036c14d82d6853f48f454a429b87e20fd46fb8a9d1ec62a5214cc67700aa003c14c829b242a2afa14dc1e9241a069214cd3c5153a2aa41fa9215157e46e400882d7034a16b4565846507ad0a5e8cc81a4850f4b7c02a41f384a2456c35b81f3288d0a0e88b815080cb07d40328036805b00b450a4281804e23aa13dcc21162e0ff45a9427581a624b2139cabf28de29ca138c35906ae2bd2137ca4b09622942136cabf04a229ca132c61902a1009e0138175034102fe75883848033000c04e80bb09ce00dc00c8127017d009e16486af004e3a42031c531001d009e02880270592068c1f8867f26e6054402a8619049a018c7a8863680c70154a20937302a21cac30c824d0c6e1d4c3a880630bc21adc8d79131002218b472f8faa84c70dc474641e187e20da41f68421035a286ca6a81e0804f009c130c67f00a9009e0078027002205d41f8863100aa4a8421182f484bf0ddc575425da4d6003a12cc72b019d095e33f8255a55a0152127d2611322010a125cd3d019d09164298225008508d60ce910084670f8c71341d392d600420dac1d3036a0da41b3422b8ad20042113c369022d088e1bf83428137189c04d80df01de0b3478a4193822e49a415f934f057e0b240c942178c4e026c06f80ef05863c5210acac9002108262ed8010826304c40e44019a74e0062101c6b509ea360c27841f5858e1e420eec7cd1f55019600e86b509864a0c0328403016a12ea0d3c4ad02d7175c008410f84c6067a068c6a91b3502c6720800e814b1184007408d8dfa18da02ac08d044e023402a80a51742043c00881f50b6a398402140a5947e07d405885ad011b02940218c37011a01545d08c4b01a2043c99e800f034e17f41db8539046a311a068c1f5014a) (ReplayFast.packedGroup 6 0xd8c14d8281019d0a6e2b2829b054f2afc13683768537119c2c0883709b50a2e256809d035a0a2c89180ce8517014409d81ad095a042404e803900aa17342b18280850700dc167959d0d3e14749e5415f82be18aa140d2df04572ba455482f71e19089e57481d1a2e605420ccc1990c2604720ccc3ed0d1e1a2c346860907d20fb418d936f032a18442929138813b071c06c809d26de0fa41f6831b0d1e0ca41459138813b071c1c981d101b20424009871d06c60dc400882a7072a0a2c04e868f006e0fac3bb8221043644e4939819883ff119c2d680ce82e301445544039802600e40288a4b0b6a16b40b881f59a2629da040c08100a9035e9e594a681370c5c01cc01303ea2a3406b809b14ee00e40ff8a8483eb004c04d80d70d4e29cc35280551f4629da06bc01301b21a9402a809b14ee1a9c5398467007206f42f681c703f60a9c25684d68173071c115900303e9026e009803901362bc42f68877151a035c05c81f5838e07441c9952924b5035e06b81c70456400a06bc01300722a3404d8af10bda02e67a38a848137004c01c8af115162a1443b86a701b22a348a78151013600340fa4039802621dc01c87470ec619fc02a82270a4e035c0288a4b04be02e40098227150a018c539425f819e07b41094229a19a3ad49a08231061e0e4a113c01300722a1454687471e8e036206bc01301332a341138a608073004c5468a61150a03e411480d90bc64b7400980f900721adc06b80f9045244bc067867f00aa084c0784039802603e45398a8500c60da407c822901b244bc0678565002629cc5468a6110ee097c256869d11ce1a641678055013218b410980392ada292a12fc8bf150908a60098a7314c21a8c35285ed0133004c5468099044f22c4528409980262a345428a8b083e0da41138099229e543c0a8422780262a3402a8a8b14ee119c6cb81510e6e189c92b82268427004c06c856505fa3e0c539420f8c2e1bf433340a986d203640ec83e907ce06b415a820f00aa09440fe89051ede119c234845f0656448c41e8507258202a2107c0d9041e19fc1b483e9035a036489184ad0386038c1278459014a48e45fd81bb10cd083e1b4832d23760fc41f483e7035a0ad48918905095a01540a788e6819f004c53b80511596084c60e820f02a208a409d82f5065a033c02a825122f22c5c1b4894d002646ec53b40cf819e083e0098a7704263074610872b0d72083c09d915b05e9084e0098a7700a22b2c61080d902e619fc00480550bc6084c97292a28453189c61080d90012178c11484ad0d321adc3a78755285e1cb41f881ad247a2c5a114c0d9184200242f185c72292158c37f81ad21ae0a7c58b80e507ee0bd2107c00901b230842f1924883db07b40728013023a03c43b1867f00aa083c009811d0ec619fc02a81ed01e203641098229058a2a32114c11d0ec619fc18042138026036453b8c2125460d543808bf307d107b608e80f1002603640d681ed0ec619fc02a820f042629dc61092a30bc63df2109c013023a1d8c33f805501b20bf46b28a8c841f2a1417e800883db03c420281ed1646002494f821083db01441078c2103da084610c8042841f050c0d680d9045203642f18405035a083c58b872d0e9e452435b86b9095a0a0a107d29301b103c602880d915d62b2c0d280f1023a1d8c0ffd29301c903660e380d881e301440d28acb15d603c40d68d65038d03c633f805500a22b2c06c856501e22afc0288f83159503c602881a515d6178c7c08aca81cf1d4462840e581ca047407380f11d8e10c410c83e91bea1c7438b871b063a408c34c40e781e23b1c28c851b086208641f48df5252d039610781f501c752bc0ed40d983fe027406c80e301ca039c0118329027653120ffc11d03fe0844109871d07d20fb418d91388427181c008421185160b820ffc20f03fe0a6c19482a70a46120a107c2cd07da0fac38d948483ff07d404c820f0b7d07d61088a6c83a307fc14c82a6835f2984a378aa883472a14a3781a481af2a2c2f686d4813305640e3822b054e0e4c80182992681025e04b809d096d004e009806d013206fc0e180d7046607d43548023232a419c0d740d781ae44b20cecc2105ea22c458b40d780260d8c0278355013201b40d18e7b0d52008c06b87148133026412f419987224bf204cc09906d2454a04cc01300da087c04c802310e2055c38d83df03324f4a04cc2130027004c0e382c90c1607141f5809d0536009c1a487628027074400980990592454c1f5871b07e2009c8988c3f0d6e0b5a04cc1d10da2004c35482c922a6076c1f580db0e360da41f8834b05ae0c92009c0990682067435482c924be004c3554099813207d419242298bc63dbc60e4099835a02640e89149095a08a2111c1fb04460042131c051009d097e16483ea83a30b240e88281004e44b49dd83eb06aa1b1436381bf057a097a0e8c19d17fe31044b78c51056e0b2413186a90daa466435b8327035f004ca5d419d85921aa405e80f903a222e43b1819d035d090e2f18c3e8447088c12194c4856f0adc62842ed85da3b92194c1c70411074603e8757004e0742192cc41173a22c4591431d81e20384073883a862f16d4017431595163f3c574431398a22eb498991ba86233fc45a6430b86fa531c182402f805e01442d985ad03be08941858abf1596)) (q (ReplayFast.packedGroup 6 0xaacaab802300a6526c0ca414d8552042209dc6470211045e0848647021216c47b285af0b5a155c6bc822d0142197ca8795a303820aa40294111882a4c4c76841098b160c62035c01f0ace1cd4ac5814b02420e041b9404995d62aa402492bd033500a67e78054803f007c340801f018e007c2d880290b5a063c8fa85670b1a01ac39c909d022d03c62d6822c8053007c33f80290d6216b408840539dae35bc0808ede8053007c2b380290c420a7a014c01f0cfe04e42d6802900a2014c07881a525722ba2078cff114aa2cec4918b6a803f01442d7801e81cb4d1c54640cf9f9e033a071ca851f9e0692065c0f500a70c4455f40318062054200fc5b1003e16b402180530052015409c856701c64b7c06581a50c060ae40c840e38272292c067cff114a9014e2d6802900aa007c09c805329c2054418a80d90345014e2b380e30002159c14f861700aa007c06785b100a618cc0148a850b62010c0008a0100aa03d453984750c06027c29392ca803f159c2d685af0b1a015422c801f01960a7c30b80e304a218da071c1a515d617fc30185e10bc6018c0b582a5157d032e071828715d617fc16a80ca81c701540d2922f02f9032e1438aeb157e018c2fe85e10bc6069c26b401f8b5e16b40148a85003e08ec539401f8b5e00a4065801f0ace38bc01c8a55149621dc39c82bb035a26d40da40cb8b5e00a42d68a4b150a21dc50080cb00c629cc3d485670cd216bc2d88043224226d40d681f6819700a42d686031509007e06585ad0052007c54280d98562180a00fc5670b1a11642d680550196014401480cf034a0ac406c801f053d036602a8a9d01522afc26e919905b618e2067c567050d032e01480550ace2a2c02881b6817348bc02a40a995d2292c57580a91fe62aa2054c1df02e5028ea19944b056a036a04ec0010d4a008a046ca15028a2d4a023c62103264a142484031925a0152011c023006204ec0f68035006204ec6bc800101b2008c06780e5035a448c7b784ad11ce1adc36a824318a100c60008621006a00c406c8023019e011c0468b010e5a199c5ce805115524a7c10d8042811b011c01a8031011a22c4596408d80020d7401c4047806a00e45d6892318a100d633f800080630da401883e907e200047638423175a092c5d54031806a0da40ad8030806b18840004031838606fc0d68023019e036407180010062418433f84050ec6448c25681bb006e032c2a4804709e100c60e181ad06d2036401180cf01c6000401c867f050610149479123095a42c447382330d6e00c48ad80a915d100c600084ad11ce1adc01180cf0cfe10145548bab17021b54267824e8047000433f80a30002008c07280d90c42070c071856711320a0c0f29374804744bc19c80018072004c02a800101720424011803101b2014401a912f0ec6023404e92e1034902760b192e125b22bac55f85e3117e17f425684cf1672099431b408d80aa09441368aeb034a178c03185fc806b014401880d9000200e402a80cf033200d4046863704a203c2046c705041e4b3a01ac031019e01440848055042651ea018c051007202e408486a30139008e05c805100461a8c084814e8047004c05c80510002008c31381090072015406c803106aa0a9c33c8763225e033c07880350332119c128808d0ccd00c608480d901c600c40d580238046093408380548047054408480b900aa01440ac86a300460364018815f019e159401a872b242606646b2835502990666000805500720bf40d240358002015412f8aea806300c401a862f0505057e0008055007202e401193410c5a06640af81a483333c3c96f415f8172036457591af20f601220acc0b9000206640af815906de06ba0afc0b926de057c0d7c013017201440a88001021200e402a81991e1e06bc0d181b711da49e413641b7a5be2ba20ccc051002601540a886190212066497883a90c6d066605c81510002042402a803928de2aa455f832d052d042600081090172000407c86a70ec6038c2b38e2f03321b9c1148eb5217e00c47b341999c5e0bbc7b382311d5905ce05082c08173000402880b9028604242b382c1050e00e205cc051080a00e402a80b901ea2c447698abe817305cc000819915e20144009888f034a2afc57480b9175e2baa0ccc219000216fa0b9c05511e200e2084c6a703d9000618b805100021a9c084814f8072027602a92ad0455012654a83f71551000601c8055002605cc09d8001175a31440288aeb03e60c0c0a8400180a201240cc80008093014402a80e302e600e404e814f019e0bf4574832d044e00348068a95043e01220a7c173013a015401c814f036e07fc7698b2c83ff456c0f981fd8d7205420dbc0e300722ba454a92a51bee054478686b7040e189c29382ef059e43340db414f80aa05cc04e803929c2089ca70815128de00e204ec13b155201549568038800305cc09d8013013a0a2c01c8055029e09449788aa9065a46ec80683f1152a089c75c82910c4e00041d6414f827605cc01c814f15d22aa41968f1a829f04ec0b980391f9e0ddc09c870503fa2fec5c08213019e4acc2c68719029e1a620fec1ff03f9066638d828b013a0f9434f409d802604ec084809d00aa066438e835506c60a0406785651f060a9a140c28100710a2e009813b0212027401c8055095a0a2c0cc871d06aa) (q (ReplayFast.packedGroup 6 0x1c6c1b8869f00b60fac729801900cb037405694230532476202dc2c9008e1c6c354869f25fe394c00cc6a9003202fa023c2c90d5235f4896899701be4654191954b24be1a7400cc4c10031003e13183750cfe013c03280710e2e011a002c09d000a002c007800100f6016c5098b1700fa050c588407da966294203dc001001e0dd4005807b01f6284c580828d14a101ee002800f0002016e1ab805b1bfe01ce951826080b712c400740298aca083c384401b82160dea002c00500162cb4000800f1a7e12c2005c005001e0dd4000800b1bfe095c350400b8002003c20281f5000a003c005867f0051002e521828d17550016039801b00160da4007837500f6003c1be801b00160da439c800f06ea0004126825104d60154a4686a50c420c64174819f08b243f402d8583070e001203dc001027e53540c183bd269a46ea039c4050017002c04c800f06ea00040398025061101ce007800b00be01cc03d8001162e3bd402a407b86ba2c02039c375000222c4a6a84b080bf291450988b11435002e005800f0002006c02f807306fa09341288055063211649c78a2d0cee054492c85e30012091458b407398422cbc9c7835708b20dec12682510632015202fc00f00160c2418b801b0016003c00bc37d04a2015412c86d104a2015402486771af2005a024c215054a1784861403b814a249a005c00f000237fc000822528ae0dd407d80250e5a002c3a785e10bc608548e8803197ca0514511400b80021adc35c81510cee015412888f10c6a0f24381800b095a22fc152402585f6308200dc001001e37fc0fa400f80a2003c33c80011596054433f827500a9003e007801b0ec2029a00dc1a501b22ba2007caa9033617845258aeb24a22a541b4800f12462ba2007c00f08460fc48c7400f8002066c2f08acb141a04fc2ff81e3034a027c048944300fe080a000c5af0002006c050804f001e093401d801fa556015200dc5b10b5a000400d822c800316b42d880010552003a000c03b006216bc02180c5003e0004116401f801e159c01d80510b5e0aac018867902a2012404a86ad00860314012801f262610546b3805f0b16167c24b405fa7463b340808ece809316bc00f8031074a00ec00780510086031402a8d0d009200041399313082a03d476640498076003c02885af00aa093400f804901fe0b8a018c051001e00ec2b39013048208fc01d85af215e1a12007c05100be01cc2d7807b003601440278031001e007c2d8804300fa16a4049407d85620524868407b8b5e003c018805100be01cc03d8a8b05622a1203dc03b00a216bc007803100be01cc12a81a505622ba2039c5bb005d017e2d881a101e216bc01d8031001e015400f80010b5a023c15892f115d23f6c5b540318b6206f401d85af015e007c2d782cb0076014400780550ace4c4c20a8e8301e2006c03986790b5a0b2c018826d260e0d846b382b905ba3b347928ece8063018c0d28ed31509003e02885b1001e017c045803080bf0494018400f8b62003c018807b0d6a1ab427485ad00be349203dc5af001e01ec07e801f012e16b469293a7027242b402f804f060a01f41a080cb0199017e09c803b0b5e007c02f4097805e00c403d800f09d6116401d85af003e354402a80e30c7101ee00780310b5e00ec00f8567003616c40008e2f00f6025c0818109039e137c6c780f30a2e0922084c1030b5a349492181eb0509040e01d85af003e13a42d68d25247e054c6c782eb0d09025e2d7803b0036007c018800f0b62159c717807b011716b48c4407b8086000436886ad0aa6022c70282cb262610547418d670dee01ec75d82b310623f5475740318b6200c202fc10302e500c6018809700be10dc07c40e384de0944067406b86820c2a02fc031012e01442d7803b00aa007c2b38e8b00be00bc035801b02861a1439a80e31da2042417340e39f0e05ec89e86a709261a6c11a865c80d701ac09c85af00a2025c017805f003e038a084c2510581038e18280cf8c060692035c0311c3a025c02885af0d4e01ac91b82af1aa20bc41dc406b8b5e010c00f806b05e6124a02fc031012e16bc028803b0ace000485690290d0a017c33486a72a1e076c8ec405f8b5e025c01d800100a2032c0b4805f00ae3852065c5af007642b434281292a1d025e2d7803b012e02be00080f0812f007c2d782cb022100c6028800f8b5a003c09c8030811f434c0d240318076025c1c485af0002007c2b3858d213e0dcc22c950f0061003e01d85af012e00042d8808f00aa007c05780e3019600c4067864b152a292c54e835f09ba17f431c82d9001e135c98883dc81972c4455f8ed314e502be01d85af012e00040658054812f16bc01d85b1011e015400f85ad012e180c07140978086438c1dc80f5027a249c506408f8b5e010c00f801b034216b404b808f21c5025e3018136811f16bc01d805501ea2f3a01dc5af007616b48b0867f1af2155c00f85670b1a16c431e8043012e0b2c04740978076159c2c68643012e10dc08e40978b5e00ec2d880430ace163431e85ad22c219fc6bc8557003e023e831806b8b4606a409791e0807719fc2d8810900d6025c155803b02aa02ba01dc5b1021201ac02e803a80d7025c35885af021201740ae802300d6023a04bc5af027616b46bc8557022e054c0b28109003e053404b863f0c8a) (ReplayFast.packedGroup 6 0x56005809d02fa2dbc15885fd1e8e17840fd816b054a4ae45a6401182fa14d45a6400f803e015412880b114ed002e005867f001e002c001817500a2015456592ad14ed003e005867f009d002e007800500be2cb40058023002a0934028801915d1003e19f8b6b183a016460e800316d6014457490ef0421002e001800b018e003a005c00300a230745fd8ae9014a498402183cd001601b412d400f8006014460e8ae9001601b461f86a905a6314459683570e5a00a40fd800f16d6026c00a824d0039003e7f2800da18a06b42f0801080170144574800516d60d64005805525e20dda005c00516d6000c0638b2d18a21cb41fe94330642039a001c03500160cfc007800d006a002c69f8ff100062daa007c035001a002c19f8d3f1fe200145b5400b8016003c02b800d0115003e02b8375001a002ca6a80351fe2000c59d400b801a015c016800b001e016a005c02d0072015c006800b1a562912005c00d005a015c7ed8039116234ac1be828900162852016c039001a015c0168005049a0dd40378deb1a46295422c831906d501be5228a151fe62802016c057001a003c354806f005a2912037c05702f200e601c80350006248c53b403996a600e4610405782e2014416f404f8162015201cd34705e900360068039175a01cc01a8c2117fe013c02b8a8c809f003c5b7805100f62baa01cc05100fa01bc01c804f00f2108a027c07f00de00e401a804f038a1d8c0408b530b6a0c340214081a68e01f203fc07d00de00e40069347169901f60378039006a0bd45308b3b00a22aa403dd0ef0086071410d876280df0b4c002806f001a2e04039817116763f6c128808080df0274039800d065a10841fa8b4d00af01bc786400d80e60034028807b00ae2aa45758ff31495015e006803500fa43bc02186a703b601fc02b8fdb049a0c6484584770c42043a03fc00d00f61a9c02a807f04a229dc5468a6101d2020e069863280ff3f6c006407d80f600340398c2105ea3fcc53b407b80a20034064804e801b0144039800d004629540118b3b153a01ec353807c80f707445b7400d80462dbc03985e700aa00340a886b911da09344248664801b008c54e8b53118601fc03d817d042e003489c407f8046530459d4073806a01cc62840238d4e008a039c035175602741294057813a0674989803500e6015c041808f012201fc5964091806a015c03993130106023c04891bb14a10246989808f11620c4c546408f97562c045d68a610e5a021c5c080718e5a01c40fe8750810f1d4435b90a5056a4f24765805481074c4c01a807300ae020c5d58b01175a1cb43a886b70d724294887815081074c4c211407f840a2a2a03ec1f3057d01ce59d8af511622dba02bc057013a014454e405780a2015a038c72d0ea21adca1982b515ed015e0278aa9152a00d457483f32376292a01ac05100fa01fc03e803500e219fc02a83592546039201ac07100ae020c01a8b5314aa15f43838072810701c4002805716a6348c50a407180ae01c4007807d01062d4a03fc07f02662baa03fc04f000901f617a805700e319fc71d805480af01440388aa9010e29840078b3b00ae01c40438a6105ea01f403f8b80810f01c40288aa9011e00d40438b3a811f01440388aa905a6022e17a8a1b1bd6001459d40878cfe02e2041c105184101fe233826080fb179c183407ba56e010c2fd837706aa1c0408a8271077a45547bd83f126760a3c86b8e23044501c6038807b18424d1c0028b5280f7003c0388c21268e2d4a038c67f060d01966108b172a02002202fc4050005016e7ed808d06f901666f58a4280af53547f8404780aa0f2471d40379af21b52019c2ed047a0b74013cee11ce2171476e401d965a00663508e0c802b4f9c007c003004e47dc00982c9277644b41b8800f002a03740ee86af068a552a00ad3bb0d8a47dc337833b008e497a007c2c9032e4212001c00324be1c54151800324be0b2400c904d0e2a0da435481db001e044c57e8295277d003e001871500320da48a98013025a099c019400380320b247b186a90026027c00e80031ee6003c05d80ad017e552c19381e0801f004c00c836922a60b248268f630d52076c0078033026a04c400a87130d5602d4a9784bd0d3a145c0b0822f0b7606c2019c36922a60b248268e450d52076c77e8087002a020c098400386d2454c164904d0d52076c09383ff00ae00dc77e8003002a1cdc0c9401d80320da48a982c9209a1aa40ed801300b2007401981cd00b6030407080d680b71aa40ed801900b20da48a981351ec60e5c16480b52a5e02cc25e869d0a42457a02cc2c90026016400187cd063d0166009836905923d8c1cc86a903263bf405682ad2a95006616486a903b6004c02d815725fe019400c83a502a2353431394490d9a02ac38e837106de491c5aa869f01da082c0dc844d01764f2c008401980ca016c97f8013001e0b2435481db00aa0064075954b049a01643e691d91a9a041a00cc06500b6055c1f8801300320b240288b2b009e1c6c9e986b700be1d440f8406580b607a492f405b8026394c010c2c907ce0dbc1b893bb144e14741f586a903b6011c02d81cb004202ec07b4021818200849e5405b85920f9c1b893bb144e14741f586a90156508c79882a52a95011e16483e706e20fac0328a2680330b2435481db008e)))) (q (q (ReplayFast.packedGroup 6 0x423a032c00f02fd018e007918880bf003c8fa405b801e397202cc00f202d015e007930680ab003c7e040038e66000a029c00f1735013e00782f48097003c5bf4049801e1062023c00f173d01160078b988087003c4d8403d801e26b201dc00f154d00e600789ae806b003c5d24031801e297a017c73d000500a63a18002803b000c2db800f000600740018681000600a400080311dae061c33d802f01860aac01a402f92c6165401784f2806b3a2c018802900023b5c0c3924b03b248dc15082af1bc2001c76082f105fe011482b8e2d11622612018c001006238748318d6f007a000c8318d6f03b200a439e868108f6133401a812b1bc100be0f3802e806b13bc08e4031800601440188ed7006a00a4340867b12c600040c386a709e100de24e80011c2100d609c80510052046401880c3246e0aac1578de105423a2c7608007008a12c43c5403182ce3654001873b0c7a052a017c2ed041100a6007800300a200bc01485a3031600042d98e11260e1cf408e80310c863652018d1b5018500be001800100521674029873d003600b607c847a8053000c2d980290542001a014c00f202e39440c5940504023b44983810d1ab234dc73a811f03de00a48e08e8a80530e3c818951a804b0ac45fe40238002000c34080091872034c001867b125a30f2010c003001e00762d9822c802f08b4007c003079e000c0008019003a005c028801f02da09f434080250cb2003c5158a3d1f9e034c4ff8e1728c211ea007c003004a0064000801f0d0209f400b802113e2305461a8603001e0ae4691402180a2000400e8019003e09f401286590046005c01084b1162900860288001003a006400f827d0042009601280b10052000c00e801f00321a040128017083e0ac450c8d1113c900a6001801d003e0064000868100a225d413e816d2a9e3872012c01900020092011c01f00060eec011868300020074028816d0052387401682b1005e2cf45b682d50bfd00be0148ff1002d00b600080290032005c68980088053000c34180010032002c00e805100ce25044be8659004f0ac46cb402380061844002801d0b6e553a010c0d30cb2160a00ec021004e00747f480230006088400080090eb603e406980a50d022fba011c22100020024010893b004d0076001801d0eb6088407c80230432014400080290012494c4f6882900223b5c67e8e1c8053036400ec003000200740148c1f00420eec58a872d0eb6088407c8be30012008c03180270bc6435c77383f10b3210ec14e8bb0804f087411080268053008400e8003044208643ad80f9043a005c01380291fd239844fd4029800201445f889e9014a00442c14027838e088c20382cd07d50086000801d005a00bc014802101b22d42010c02d005e0084110802680430004014801d00422f8c9458602805f000c0168221043200749f483510c0500b600180010442086400b875b001205f401689ed0282160c92980d320c230e2016c0030442086400e802d13d200bc35c867b13cd00be110801d043227a401083510da900b600b800121de0022014d2b7002d009e000801721de009606c80088047000c110801d27d2155a010d3e90005007e2db8002803b0864000802f04f9006e3408002803316cc001401780321a9c00180510b66005c341804a8033216c0014017800601442d980ce802b178c0fd401380061cc42f085e30b56258c0b5401183ae0692006c00d02ed003e0a08190801b08f40808026801719ec00140058d06000e0008051001e0014001800d00161b440078005153a2b2c0548046800701440068a9d00162bac00180c70d4a028c54a400f84c60036008800d00262954001800f142a023400a824d2b56027c0f1401380061014009800f002e002451c8d471645005e0078003000a10141ba800b0da20b243548017004a0a2406d872d0e9e1d4416a83f10062008429a91eb24bd005e0018005080a01aa008c2d3000a004400ac00d16a6003c6958a1480230034009800b16a6003c50a8015169a004401d4015801a2d4c009817d001e02340058b6f06ea0dac1588f471f320122009c317000500361ac800d06f2003c001822528ad003600783750366003c1ba800d004a3fc2006c5fb07a60054009827b00ca2c5c9e081fb0019004e0098a77002e000a00ac013001e000c6f58a01002a005e7ed8251018e015200ac00b001e004c6f58a010bf6284c396950107fa005c04380710061004e00183cd0682004c00a805500061ad477882d30016107c00f82b10162093436a892118423ee417c86b7028e0bbc163801d0176054406a81c8802b000c1a086b51de2003c005835906ea19dc0448151056200746cb82fb0035004e00585fb0da200541348677002605445ff86b9006d00562fd8003079a002c368825a8027048c005400f8016000c007806d002600540be88c316de00642f38d27002202dc7a385fd03f617840b581d300e900660078013002a2d4c5b7800300da05f4005805500322d3400885fd0bc2008c2f184ad05c9008e23388148033003c009801516a6000c1a08665049a08649408042802b003c0649201001e000c1a0800b00da1aa484282c31abe0ad47f781ad0432010c8778c2100122f945d78222801f000c00788e9002a002c00780030d4a031c06c8018803b002c61080a3162d006662080a31645) (q (ReplayFast.packedGroup 4 0x4061802f00590026002802f0036002400f93550b32167400c8001001e00440c4919b0186155c10a81d500190046005802f0036002400f93550b32167400c8001001e03bc06e923f018652fc1498223006601ac0e2805a801f002400c80588013006c00f8009000a008c0058019001e00e401e80270085003e0048023000222c44cf80b11335002600c8001001e004400a80088023008c00580130bfd003e007802300161cb41fb801100261d4a008c05100320004008400f80320004005804f001e014c13a8044801f0004027801900460014005803b0026005c1688035008e4ab430c8031240e003c025403b80a201bc01d82d505a100460d28011096100962ab825c804700640118005004a0364624402580320014012807100ea062c03980010042003c0318a531632034c86e40639da64a7c53c400f8002003a012c0230aae009400e400f8016006402886b5017a018c007806d09ea52fc8cd8d9520c64f7c1498067056501d603a801f13e901d600f800101622762039c07100a22b8c30c80510002020c5664071801601c4000801f13a602c44f74071801601446228ae70002306c0699260802f007c00b406f80a2155c123801c802b02c45904013802a004a036c6b509f101ae000919b088e4f7c75582b2801f003c6ac4067801e) (ReplayFast.packedGroup 3 0x7640118e871d0a003e042800f0039008e17f801f246e00241c68e2d0f821e1c8208ddd1bb60214a77801d007e378a010c01f0041004e009801588a2008c24e4013801a008c00980151a81008e00f8056802b1644004829f12c616542ce8005001a007c1c680511e4a00dc24e843d002635a46978d711a32013403481f9023606043d28277046e08e40038d5501a220c2009c04109390036002800d002643d42ab83a322ce0bba009c00d0b3a007c028801d0572004c726802f01f200141a8818d00ae00dc70b4013801a007c02b8f24801b006c0068011802200bc07c4011800a155a007c01f001209fc02a400d80ee))) (q (ReplayFast.packedGroup 2 0x400880c30026191c8cd401380a2030c1a6864700c252fca868278801f007c0048007001a00041c6805102da38448d6805d03b200ac0b781850ae6049ca66898d002a457c6978d3b041a01241e98b36800f001c0178013000a000400d80f90049001e83182a1000e0abc009802100463afc0078ebc8047) (q (ReplayFast.packedGroup 1 0x3c02f80110006164409080011ad20e3468c859d1a5e046c2ca8d7103f206043d287f712c635b482a801c800300042228061217210047e14011800e) (ReplayFast.packedGroup 0 0x52006400580070556005c002801f00ca00340048007003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36541 : (runProg 6 (evenMask 217) (s36541,get4 s36541 0) p36541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h80 h84 h94 h100 h107 h108 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s36541 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R u71 Z739 71) 80),(R Z4935 u60 60),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1578,Z5762,Z1578,Z1578⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z7085 u28 28),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z164 u20 20),Z4271,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),Z5289,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1762 u100 100),Z6074,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7502 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4526,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z5441 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z6720,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z7826,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4776,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1322,(R Z5606 u60 60),Z1322,Z1322⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6857,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3915,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z800 80),(R (R Z5001 u100 100) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5788 u60 60) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7137,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z263,Z4343,Z263,Z263⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5342,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1822,Z6246,Z1822,Z1822⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7592 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4581 u60 60),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1174 71),Z5488,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z6742,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u80 Z583 80),(R Z4811 u60 60),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1386,(R Z5641 u60 60),Z1386,Z1386⟩,⟨(R u107 Z2226 107),Z6893,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4042 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z5049 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R (R Z5852 u60 60) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z7220,Z2596,Z2596⟩⟩,⟨⟨Z295,(R Z4415 u60 60),Z295,Z295⟩,⟨Z1051,Z5374,Z1051,Z1051⟩,⟨(R u117 Z1903 117),Z6426,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2850,(R Z7692 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z456,Z4662,Z456,Z456⟩,⟨(R u84 Z1219 84),(R Z5526 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2052,(R Z6796 u28 28),Z2052,Z2052⟩,(R u108 Z3116 108)⟩,⟨⟨Z629,(R (R Z4847 u60 60) u100 100),Z629,Z629⟩,⟨Z1430,(R (R Z5670 u60 60) u100 100),Z1430,Z1430⟩,⟨Z2295,Z6929,Z2295,Z2295⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4116 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,(R Z5245 u60 60),Z897,Z897⟩,⟨Z1723,(R Z5990 u28 28),Z1723,Z1723⟩,⟨(R u116 Z2649 116),Z7308,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4486 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5406 u60 60),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1953,Z6574,Z1953,Z1953⟩,⟨(R u116 Z2909 116),(R Z7751 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z483,(R Z4704 u60 60),Z483,Z483⟩,⟨(R u121 Z1265 121),(R Z5570 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2082 u100 100),Z6832,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4881 u60 60),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1485,Z5709,Z1485,Z1485⟩,⟨Z2401,(R Z6996 u28 28),Z2401,Z2401⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3753,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z746 71),Z4947,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,(R Z5767 u127 127),Z1582,Z1582⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z7097 u28 28),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩⟩,⟨⟨(R u84 Z181 84),Z4303,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z944 84),(R Z5305 u60 60),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1768,Z6114,Z1768,Z1768⟩,⟨(R u117 Z2748 117),(R Z7525 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4531,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z5451 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z6724,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z540,Z4788,Z540,Z540⟩,⟨(R Z1339 u94 94),Z5614,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2171,Z6866,Z2171,Z2171⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3966 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z805 80),Z5016,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1637,Z5825,Z1637,Z1637⟩,⟨(R u121 Z2547 121),Z7147,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,(R Z4363 u60 60),Z269,Z269⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5350 u60 60),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),Z6358,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7605,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4587 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1191,(R Z5501 u60 60),Z1191,Z1191⟩,⟨Z2032,Z6750,Z2032,Z2032⟩,Z3018⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R Z4824 u60 60),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨Z1391,(R Z5646 u127 127),Z1391,Z1391⟩,⟨(R u107 Z2235 107),Z6898,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4064,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),Z5201,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),(R Z5861 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z7243,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z302 7),Z4439,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1058 117),Z5379,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z6502,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2858,Z7707,Z2858,Z2858⟩⟩,⟨⟨Z462,(R Z4668 u60 60),Z462,Z462⟩,⟨Z1223,Z5532,Z1223,Z1223⟩,⟨Z2058,Z6801,Z2058,Z2058⟩,(R u126 Z3204 126)⟩,⟨⟨Z638,Z4853,Z638,Z638⟩,⟨(R u84 Z1434 84),(R (R Z5686 u100 100) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6965,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4205 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),(R Z5252 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1732,Z6006,Z1732,Z1732⟩,⟨Z2656,(R Z7322 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z327 71),(R Z4492 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1112,(R Z5415 u60 60),Z1112,Z1112⟩,⟨Z1962,Z6618,Z1962,Z1962⟩,⟨Z2913,Z7769,Z2913,Z2913⟩⟩,⟨⟨Z487,(R Z4727 u127 127),Z487,Z487⟩,⟨(R u121 Z1274 121),(R Z5580 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),(R Z6840 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319⟩,⟨⟨Z683,Z4886,Z683,Z683⟩,⟨(R (R Z1496 u94 94) u125 125),Z5726,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2423 u43 43),Z7009,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z787 80),Z4958,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1591,(R Z5772 u60 60),Z1591,Z1591⟩,⟨(R u108 (R u80 Z2498 80) 108),Z7121,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4311 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z5319,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1789 u43 43),Z6142,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2757 117),Z7541,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4547 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R Z5462 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z6731,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),Z4794,(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1368,Z5626,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6884,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4002 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z809 80),Z5029,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1642 80),(R Z5835 u60 60),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2560,Z7155,Z2560,Z2560⟩⟩,⟨⟨Z287,(R Z4376 u100 100),Z287,Z287⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5357 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1876,Z6378,Z1876,Z1876⟩,⟨(R u126 Z2815 126),(R Z7645 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4631,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),(R Z5509 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2041,Z6755,Z2041,Z2041⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z615,Z4835,Z615,Z615⟩,⟨(R u84 Z1422 84),(R Z5657 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6911,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4079,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,(R Z5220 u60 60),Z882,Z882⟩,⟨(R u65 Z1701 65),(R (R Z5872 u60 60) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,(R Z7252 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z314 7),Z4459,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1070,Z5392,Z1070,Z1070⟩,⟨Z1928,Z6530,Z1928,Z1928⟩,⟨Z2878,(R Z7736 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z472,Z4683,Z472,Z472⟩,⟨Z1228,Z5548,Z1228,Z1228⟩,⟨Z2071,Z6812,Z2071,Z2071⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z647,Z4862,Z647,Z647⟩,⟨Z1443,(R Z5693 u100 100),Z1443,Z1443⟩,⟨Z2334,Z6979,Z2334,Z2334⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4235,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,(R (R Z5257 u100 100) u127 127),Z907,Z907⟩,⟨Z1746,Z6030,Z1746,Z1746⟩,⟨Z2665,(R Z7355 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),(R Z4502 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1123 u94 94),Z5425,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1971 u110 110),Z6642,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2920,Z7782,Z2920,Z2920⟩⟩,⟨⟨Z491,Z4743,Z491,Z491⟩,⟨(R u121 Z1280 121),(R Z5587 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6845 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3323⟩,⟨⟨(R u7 Z716 7),Z4891,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z5735,Z1553,Z1553⟩,⟨Z2429,Z7026,Z2429,Z2429⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z796 80),Z4984,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1603 u127 127),(R Z5781 u60 60),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2509 57),(R Z7130 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4332,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5332,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u107 Z1805 107),(R Z6194 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7588 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z387,Z4564,Z387,Z387⟩,⟨(R u71 Z1167 71),(R Z5472 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z6738 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u80 Z578 80),(R Z4801 u100 100),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1374,Z5632,Z1374,Z1374⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6889,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3388⟩⟩,⟨⟨⟨Z35,Z4020,Z35,Z35⟩,⟨(R u1 Z817 1),(R Z5040 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1652 80),(R Z5842 u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7181,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z291,Z4396,Z291,Z291⟩,⟨Z1028,(R (R Z5362 u100 100) u127 127),Z1028,Z1028⟩,⟨(R Z1897 u53 53),Z6406,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2830,Z7660,Z2830,Z2830⟩⟩,⟨⟨Z440,(R Z4647 u127 127),Z440,Z440⟩,⟨Z1210,Z5516,Z1210,Z1210⟩,⟨Z2047,Z6761,Z2047,Z2047⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z624,(R Z4842 u100 100),Z624,Z624⟩,⟨Z1426,(R (R Z5662 u100 100) u127 127),Z1426,Z1426⟩,⟨(R u108 Z2280 108),(R Z6922 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4099,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),(R Z5235 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R u116 Z2643 116),Z7267,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4472 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,Z5398,Z1082,Z1082⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6546 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7745 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z479,Z4698,Z479,Z479⟩,⟨(R u57 Z1242 57),Z5563,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2078 u100 100),Z6822,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u126 Z3302 126)⟩,⟨⟨Z652,(R Z4867 u127 127),Z652,Z652⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5700 u60 60) u100 100),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6992 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3550⟩⟩,⟨⟨⟨Z156,(R Z4251 u127 127),Z156,Z156⟩,⟨Z915,(R Z5276 u127 127),Z915,Z915⟩,⟨Z1758,Z6050,Z1758,Z1758⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7370,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4510 u100 100) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u94 94),Z5433,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1976 u110 110),Z6714,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2924,Z7809,Z2924,Z2924⟩⟩,⟨⟨Z499,Z4748,Z499,Z499⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5596 u60 60) u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,Z6851,Z2136,Z2136⟩,Z3351⟩,⟨⟨(R u7 Z723 7),(R Z4901 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1562,(R Z5745 u60 60),Z1562,Z1562⟩,⟨(R Z2451 u127 127),Z7054,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 (R u71 Z740 71) 80),(R Z4940 u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1579,Z5763,Z1579,Z1579⟩,⟨(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),Z7086,(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z165 u20 20),Z4272,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),(R Z5290 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1763,Z6078,Z1763,Z1763⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7522 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4527,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5444 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R Z6721 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z7834,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4782 u60 60),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1328,Z5610,Z1328,Z1328⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6858,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3927 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z801 80),(R Z5010 u60 60),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5817,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z7138,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z266,Z4358,Z266,Z266⟩,⟨(R u84 Z1007 84),Z5344,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1825,Z6262,Z1825,Z1825⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7594 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4582 u60 60),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),(R Z5492 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z6743,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R Z4814 u100 100),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨Z1388,(R Z5642 u127 127),Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z6894,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4044 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z5054 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R Z5855 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2598 116),Z7222,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z296,(R Z4416 u60 60),Z296,Z296⟩,⟨(R u117 Z1053 117),Z5375,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),Z6430,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2852 117),Z7697,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z457,Z4663,Z457,Z457⟩,⟨(R u84 Z1220 84),(R Z5529 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2053,Z6798,Z2053,Z2053⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨Z631,(R (R Z4848 u100 100) u127 127),Z631,Z631⟩,⟨(R u84 Z1431 84),(R (R Z5671 u100 100) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2308,Z6931,Z2308,Z2308⟩,Z3501⟩⟩,⟨⟨⟨Z87,(R Z4119 u127 127),Z87,Z87⟩,⟨Z899,(R Z5247 u100 100),Z899,Z899⟩,⟨Z1724,Z5994,Z1724,Z1724⟩,⟨Z2651,Z7309,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z324 71),(R Z4488 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R Z5407 u127 127),Z1103,Z1103⟩,⟨Z1954,Z6582,Z1954,Z1954⟩,⟨(R u116 Z2910 116),(R Z7753 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z484,(R Z4707 u127 127),Z484,Z484⟩,⟨(R u121 Z1268 121),(R Z5575 u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6833,Z2083,Z2083⟩,(R Z3315 u127 127)⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z4882 u127 127),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1487,Z5714,Z1487,Z1487⟩,⟨Z2404,(R Z7000 u28 28),Z2404,Z2404⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z4949,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1584,Z5768,Z1584,Z1584⟩,⟨Z2488,Z7100,Z2488,Z2488⟩⟩,⟨⟨(R Z189 u100 100),(R Z4305 u60 60),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z945 84),(R Z5310 u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1771,Z6126,Z1771,Z1771⟩,⟨(R u117 Z2749 117),(R Z7526 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4535,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R (R Z5452 u60 60) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z6725,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2949 121)⟩,⟨⟨Z546,Z4789,Z546,Z546⟩,⟨(R Z1340 u94 94),(R Z5615 u60 60),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 Z2177 108),Z6868,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3967 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 Z806 80),Z5018,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1638 80),(R Z5826 u60 60),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2548 121),Z7149,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,(R Z4364 u60 60),Z270,Z270⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5352 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z6362 u28 28),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨(R u126 Z2809 126),Z7607,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4623,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1196,(R Z5502 u127 127),Z1196,Z1196⟩,⟨Z2035,Z6751,Z2035,Z2035⟩,(R u57 Z3029 57)⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R Z4826 u100 100),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1392,(R Z5650 u60 60),Z1392,Z1392⟩,⟨(R u107 Z2241 107),Z6900,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4067,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,(R Z5206 u60 60),Z859,Z859⟩,⟨(R u65 Z1695 65),(R (R Z5862 u60 60) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z7248 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z4440,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1060,(R Z5380 u60 60),Z1060,Z1060⟩,⟨Z1919,Z6506,Z1919,Z1919⟩,⟨(R u117 Z2863 117),Z7713,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z464,(R Z4671 u127 127),Z464,Z464⟩,⟨Z1224,Z5539,Z1224,Z1224⟩,⟨Z2059,(R Z6808 u28 28),Z2059,Z2059⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z641,Z4856,Z641,Z641⟩,⟨(R u84 Z1435 84),(R Z5687 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6972 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4211,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R Z5253 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1734,Z6010,Z1734,Z1734⟩,⟨Z2657,(R Z7333 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z328 71),(R Z4494 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,(R (R Z5417 u60 60) u127 127),Z1114,Z1114⟩,⟨Z1963,Z6626,Z1963,Z1963⟩,⟨Z2914,Z7771,Z2914,Z2914⟩⟩,⟨⟨Z488,(R (R Z4730 u60 60) u127 127),Z488,Z488⟩,⟨(R u121 Z1276 121),(R Z5584 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R Z6841 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3320⟩,⟨⟨(R u80 Z689 80),(R Z4887 u60 60),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5729,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2426 u43 43),Z7011,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z788 80),(R Z4964 u60 60),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1600,(R Z5773 u127 127),Z1600,Z1600⟩,⟨(R u108 (R u80 Z2499 80) 108),Z7123,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4315,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,Z5320,Z969,Z969⟩,⟨(R Z1790 u43 43),Z6150,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2758 117),Z7547,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4548 u60 60),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1161 71),Z5466,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),Z6734,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u80 Z573 80),Z4796,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1370,Z5627,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6885,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 Z810 80),(R Z5034 u60 60),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u80 Z1649 80),(R (R Z5837 u60 60) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7158,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z288,Z4379,Z288,Z288⟩,⟨(R u84 Z1017 84),(R Z5358 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,Z6382,Z1893,Z1893⟩,⟨(R u126 Z2816 126),(R Z7647 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4639,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),Z5511,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2042,Z6756,Z2042,Z2042⟩,(R u121 Z3048 121)⟩,⟨⟨Z618,(R Z4836 u60 60),Z618,Z618⟩,⟨Z1423,(R Z5658 u100 100),Z1423,Z1423⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6912,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z885 u20 20),(R Z5221 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1703 65),Z5954,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7257,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4463 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,Z5394,Z1076,Z1076⟩,⟨Z1931,(R Z6534 u28 28),Z1931,Z1931⟩,⟨Z2888,(R Z7741 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z473,(R Z4686 u60 60),Z473,Z473⟩,⟨Z1232,(R Z5549 u60 60),Z1232,Z1232⟩,⟨Z2072,Z6813,Z2072,Z2072⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z649,Z4863,Z649,Z649⟩,⟨Z1447,(R Z5695 u100 100),Z1447,Z1447⟩,⟨Z2336,Z6981,Z2336,Z2336⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4243,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z908,(R Z5266 u60 60),Z908,Z908⟩,⟨Z1755,Z6034,Z1755,Z1755⟩,⟨(R u116 Z2693 116),(R Z7356 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4505 u60 60) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1124 u94 94),Z5426,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1972 u110 110),Z6654,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u116 Z2921 116),Z7790,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z492,Z4744,Z492,Z492⟩,⟨Z1282,(R Z5588 u100 100),Z1282,Z1282⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6847 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3324⟩,⟨⟨(R u7 Z719 7),(R Z4892 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,(R Z5736 u60 60),Z1554,Z1554⟩,⟨Z2431,Z7045,Z2431,Z2431⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z797 80),(R Z4989 u60 60),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1604 u127 127),(R Z5782 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2515 57),(R Z7131 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4339,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1001 84),Z5333,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u107 Z1808 107),Z6202,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7589 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4566,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5482,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z6739,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z4803,(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨Z1375,Z5633,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6890,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4022,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z5041 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1654 u94 94),(R Z5845 u60 60),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2587 116),Z7208,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z292,Z4403,Z292,Z292⟩,⟨Z1044,Z5366,Z1044,Z1044⟩,⟨Z1899,(R Z6410 u28 28),Z1899,Z1899⟩,⟨Z2832,(R Z7688 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z446,Z4650,Z446,Z446⟩,⟨Z1212,(R Z5519 u60 60),Z1212,Z1212⟩,⟨Z2048,(R Z6769 u28 28),Z2048,Z2048⟩,(R u116 (R u108 Z3105 108) 116)⟩,⟨⟨Z625,(R Z4843 u100 100),Z625,Z625⟩,⟨Z1427,(R Z5666 u100 100),Z1427,Z1427⟩,⟨(R u108 Z2281 108),Z6923,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4103,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),Z5237,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1715,Z5978,Z1715,Z1715⟩,⟨(R u116 Z2645 116),Z7272,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4474 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z5400,Z1088,Z1088⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6550 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7747 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z480,Z4699,Z480,Z480⟩,⟨(R u57 Z1244 57),(R Z5564 u60 60),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u100 100),(R Z6829 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u126 Z3303 126)⟩,⟨⟨Z657,Z4877,Z657,Z657⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5705 u60 60) u100 100),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6993 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3551⟩⟩,⟨⟨⟨Z159,Z4259,Z159,Z159⟩,⟨Z917,Z5285,Z917,Z917⟩,⟨(R Z1759 u100 100),Z6058,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7372,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4511 u100 100) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z5435,Z1129,Z1129⟩,⟨Z1977,Z6717,Z1977,Z1977⟩,⟨Z2928,Z7818,Z2928,Z2928⟩⟩,⟨⟨Z514,(R Z4749 u60 60),Z514,Z514⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5597 u100 100) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2145,Z6853,Z2145,Z2145⟩,Z3352⟩,⟨⟨(R u7 Z725 7),(R Z4902 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1563,(R Z5750 u60 60),Z1563,Z1563⟩,⟨Z2454,Z7061,Z2454,Z2454⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),Z4944,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,Z5765,Z1580,Z1580⟩,⟨(R u108 Z2485 108),Z7088,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R Z166 u20 20),Z4276,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z942 u20 20),(R Z5296 u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1764 u100 100),Z6082,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7523 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4528,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5448 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z6722,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u107 Z535 107),(R Z4783 u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1336 u94 94),Z5611,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 Z2164 108),Z6860,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z803 80),Z5013,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5820,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),Z7140,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z267,Z4359,Z267,Z267⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5345,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1831,Z6270,Z1831,Z1831⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7596 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4583 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,(R Z5497 u60 60),Z1177,Z1177⟩,⟨Z2024,Z6745,Z2024,Z2024⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u108 Z587 108),Z4816,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1389,Z5644,Z1389,Z1389⟩,⟨(R u107 Z2233 107),Z6895,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4055,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R (R Z5056 u60 60) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R Z5856 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2599 116),Z7231,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z297,(R Z4419 u127 127),Z297,Z297⟩,⟨Z1054,Z5376,Z1054,Z1054⟩,⟨(R u117 Z1909 117),Z6446,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2854 117),Z7699,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z459,(R Z4666 u60 60),Z459,Z459⟩,⟨(R u84 Z1221 84),(R (R Z5530 u60 60) u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2054,Z6799,Z2054,Z2054⟩,(R u126 Z3200 126)⟩,⟨⟨Z632,Z4849,Z632,Z632⟩,⟨Z1432,(R Z5681 u100 100),Z1432,Z1432⟩,⟨Z2310,(R Z6949 u28 28),Z2310,Z2310⟩,Z3503⟩⟩,⟨⟨⟨Z88,Z4199,Z88,Z88⟩,⟨(R u84 Z901 84),(R Z5248 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1726,Z5998,Z1726,Z1726⟩,⟨Z2652,(R Z7310 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z325 71),(R Z4490 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R Z5410 u60 60),Z1105,Z1105⟩,⟨Z1956,Z6602,Z1956,Z1956⟩,⟨(R u116 Z2911 116),(R Z7754 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z485,(R Z4722 u60 60),Z485,Z485⟩,⟨(R u121 Z1270 121),(R Z5576 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6834,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3317⟩,⟨⟨(R u80 Z679 80),Z4883,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1490,(R Z5715 u60 60),Z1490,Z1490⟩,⟨Z2411,Z7001,Z2411,Z2411⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R Z4950 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,Z5769,Z1585,Z1585⟩,⟨(R u80 Z2489 80),Z7102,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z194,(R Z4307 u60 60),Z194,Z194⟩,⟨(R u84 Z947 84),(R (R Z5312 u60 60) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1787 u43 43),(R Z6130 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2752 117),Z7531,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4542,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1148 7),(R (R Z5453 u100 100) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z6726,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2951 121)⟩,⟨⟨Z548,Z4791,Z548,Z548⟩,⟨Z1341,(R Z5616 u127 127),Z1341,Z1341⟩,⟨(R Z2187 u110 110),Z6875,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3976,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 Z807 80),(R Z5019 u60 60),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1640 80),(R Z5827 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7152,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z285,(R Z4367 u127 127),Z285,Z285⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5355 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1871,Z6370,Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z7613,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4624,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,(R Z5506 u60 60),Z1197,Z1197⟩,⟨Z2036,Z6753,Z2036,Z2036⟩,(R u57 Z3031 57)⟩,⟨⟨Z599,Z4831,Z599,Z599⟩,⟨Z1393,(R (R Z5652 u60 60) u127 127),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6907 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,Z5208,Z864,Z864⟩,⟨(R u65 Z1698 65),(R Z5866 u60 60),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,(R Z7249 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z308 7),Z4443,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1064 117),(R Z5381 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z6510,Z1924,Z1924⟩,⟨(R u117 Z2864 117),(R Z7733 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z469,Z4675,Z469,Z469⟩,⟨(R u84 Z1225 84),(R Z5540 u60 60),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2064,Z6810,Z2064,Z2064⟩,Z3231⟩,⟨⟨Z644,(R Z4857 u60 60),Z644,Z644⟩,⟨(R u84 Z1437 84),(R (R Z5691 u60 60) u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6973,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4215,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),(R Z5255 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1743,Z6018,Z1743,Z1743⟩,⟨Z2658,Z7338,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z329 71),(R Z4495 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,(R Z5419 u100 100),Z1118,Z1118⟩,⟨Z1966,Z6630,Z1966,Z1966⟩,⟨(R u116 Z2916 116),Z7775,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z489,(R (R Z4731 u60 60) u127 127),Z489,Z489⟩,⟨(R u121 Z1277 121),(R Z5585 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R Z6842 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3321⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4888 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5730 u60 60),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2427 u43 43),Z7016,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z794 80),(R Z4977 u60 60),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1601 u127 127),Z5776,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u80 Z2500 80),(R Z7128 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4319,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),(R Z5325 u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1791 u43 43),Z6178,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2761 117),(R Z7568 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4551 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1163 71),Z5470,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z6735,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u108 Z576 108),(R Z4797 u60 60),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1372,Z5629,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6887,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4010,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z5037,Z811,Z811⟩,⟨Z1650,Z5840,Z1650,Z1650⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7164,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z289,Z4383,Z289,Z289⟩,⟨Z1023,(R Z5360 u100 100),Z1023,Z1023⟩,⟨(R Z1894 u53 53),Z6390,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 Z2818 126),Z7652,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4643 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),Z5513,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2044,Z6757,Z2044,Z2044⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z620,(R Z4838 u100 100),Z620,Z620⟩,⟨Z1424,(R Z5660 u100 100),Z1424,Z1424⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6918,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4091,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z887 u20 20),(R Z5233 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),Z5958,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7258,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4467 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,(R Z5395 u60 60),Z1077,Z1077⟩,⟨Z1937,(R Z6538 u28 28),Z1937,Z1937⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7742 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z476,(R Z4687 u60 60),Z476,Z476⟩,⟨Z1235,(R Z5550 u127 127),Z1235,Z1235⟩,⟨Z2076,(R Z6819 u28 28),Z2076,Z2076⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z650,Z4865,Z650,Z650⟩,⟨Z1461,(R (R Z5696 u60 60) u100 100),Z1461,Z1461⟩,⟨Z2339,(R Z6982 u28 28),Z2339,Z2339⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4247 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z5270,Z909,Z909⟩,⟨Z1756,Z6038,Z1756,Z1756⟩,⟨(R u116 Z2694 116),(R Z7357 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4506 u60 60) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1126 u94 94),(R Z5429 u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1974 u110 110),Z6678,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u116 Z2922 116),Z7798,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z493,Z4745,Z493,Z493⟩,⟨Z1288,(R Z5592 u100 100),Z1288,Z1288⟩,⟨(R u121 Z2126 121),Z6848,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨(R u7 Z720 7),(R Z4893 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1557,(R Z5737 u127 127),Z1557,Z1557⟩,⟨(R u107 Z2438 107),Z7046,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z798 80),(R Z4996 u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1605 u127 127),(R Z5786 u60 60),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2516 57),(R Z7132 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4340,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5338 u60 60),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1814 u100 100),Z6206,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7590 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4567,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z5485,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z6740,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u108 Z581 108),Z4805,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1379,(R Z5636 u60 60),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6891 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4038,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z5044,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z5846 u127 127),Z1659,Z1659⟩,⟨(R u116 Z2589 116),Z7210,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z293,Z4411,Z293,Z293⟩,⟨(R Z1046 u53 53),Z5370,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1900 117),Z6418,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2848 u53 53),(R Z7689 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z452,Z4651,Z452,Z452⟩,⟨(R u84 Z1213 84),(R Z5521 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2049,Z6772,Z2049,Z2049⟩,(R u116 (R u108 Z3114 108) 116)⟩,⟨⟨Z626,(R Z4844 u100 100),Z626,Z626⟩,⟨(R u84 Z1428 84),(R Z5667 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 Z2284 108),Z6924,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4111,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z894 84),Z5239,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1718,Z5982,Z1718,Z1718⟩,⟨(R u116 Z2646 116),Z7273,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4476 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5401 u60 60),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6558 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2905 116),(R Z7748 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z481,(R Z4701 u60 60),Z481,Z481⟩,⟨(R u57 Z1245 57),Z5566,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2080,Z6830,Z2080,Z2080⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z4878,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5706 u100 100) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6994 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3606⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4263,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z932,Z5286,Z932,Z932⟩,⟨(R Z1760 u100 100),(R Z6062 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2703 116),Z7383,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4512 u100 100) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z5437,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z6718,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z7820,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4750 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5598,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6855,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3353⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4903 u60 60) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1566,(R Z5751 u127 127),Z1566,Z1566⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z7083,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),Z4946,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,(R Z5766 u60 60),Z1581,Z1581⟩,⟨(R u108 Z2486 108),Z7090,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u84 Z179 84),Z4295,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z943,(R Z5301 u60 60),Z943,Z943⟩,⟨Z1765,Z6098,Z1765,Z1765⟩,⟨(R u117 Z2746 117),(R Z7524 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4530,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1143 7),(R Z5449 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z6723,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u107 Z538 107),(R Z4787 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1337 u94 94),Z5612,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 Z2166 108),Z6864,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z804 80),Z5015,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5821 u60 60),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7145,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z268,(R Z4362 u60 60),Z268,Z268⟩,⟨(R u84 Z1010 84),Z5349,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z6350,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7597,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4584 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5498 u127 127),Z1182,Z1182⟩,⟨Z2030,Z6747,Z2030,Z2030⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u108 Z588 108),Z4820,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1390,(R Z5645 u60 60),Z1390,Z1390⟩,⟨(R u107 Z2234 107),Z6896,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4060,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z5196 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R Z5860 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),Z7241,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z298,Z4427,Z298,Z298⟩,⟨(R u117 Z1056 117),Z5377,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),(R Z6494 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2855 117),Z7705,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z460,(R Z4667 u60 60),Z460,Z460⟩,⟨Z1222,(R (R Z5531 u100 100) u127 127),Z1222,Z1222⟩,⟨Z2055,Z6800,Z2055,Z2055⟩,(R u126 Z3201 126)⟩,⟨⟨Z635,Z4852,Z635,Z635⟩,⟨Z1433,(R (R Z5685 u60 60) u100 100),Z1433,Z1433⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6961 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4200,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R Z5251 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1729,Z6002,Z1729,Z1729⟩,⟨Z2655,Z7312,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z326 71),(R Z4491 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R Z5411 u127 127),Z1108,Z1108⟩,⟨Z1957,Z6610,Z1957,Z1957⟩,⟨Z2912,(R Z7760 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z486,(R Z4723 u60 60),Z486,Z486⟩,⟨(R u121 Z1271 121),(R Z5579 u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6839 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3318⟩,⟨⟨(R u80 Z680 80),Z4884,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5725,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2415,Z7003,Z2415,Z2415⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z785 80),(R Z4951 u127 127),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1590,Z5771,Z1590,Z1590⟩,⟨(R u108 Z2497 108),(R Z7118 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4308 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z5315 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1788,Z6138,Z1788,Z1788⟩,⟨(R u117 Z2755 117),Z7539,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4543,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z5454,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z6728,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),Z4793,(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1358,Z5625,Z1358,Z1358⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6877,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3988,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 Z808 80),(R Z5020 u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1641,(R Z5830 u60 60),Z1641,Z1641⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7153,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z286,Z4371,Z286,Z286⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5356 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1873,Z6374,Z1873,Z1873⟩,⟨(R u126 Z2813 126),(R Z7643 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4628,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1202,(R (R Z5508 u60 60) u127 127),Z1202,Z1202⟩,⟨Z2038,(R Z6754 u28 28),Z2038,Z2038⟩,(R u57 Z3033 57)⟩,⟨⟨Z609,Z4833,Z609,Z609⟩,⟨Z1421,(R Z5655 u100 100),Z1421,Z1421⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6910,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4075 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z873,Z5214,Z873,Z873⟩,⟨(R u65 Z1700 65),(R (R Z5868 u60 60) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7250 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z310 7),Z4451,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u117 Z1067 117),Z5391,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1925,Z6514,Z1925,Z1925⟩,⟨(R Z2876 u127 127),(R Z7734 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z470,Z4682,Z470,Z470⟩,⟨(R u84 Z1226 84),Z5544,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2070,Z6811,Z2070,Z2070⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z646,Z4860,Z646,Z646⟩,⟨(R u84 Z1438 84),(R (R Z5692 u100 100) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2332,Z6976,Z2332,Z2332⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4227,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z906 84),(R (R Z5256 u60 60) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1744,Z6026,Z1744,Z1744⟩,⟨Z2659,(R Z7354 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z330 71),(R Z4496 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1121,Z5421,Z1121,Z1121⟩,⟨Z1969,Z6634,Z1969,Z1969⟩,⟨(R u116 Z2917 116),Z7777,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z490,(R (R Z4732 u60 60) u127 127),Z490,Z490⟩,⟨(R u121 Z1279 121),(R (R Z5586 u60 60) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6843 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3322⟩,⟨⟨Z705,Z4889,Z705,Z705⟩,⟨(R Z1499 u125 125),Z5732,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2428 107),Z7024,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z795 80),Z4983,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1602 u127 127),(R Z5777 u60 60),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2507,(R Z7129 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4322 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z998 84),(R Z5328 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u107 Z1802 107),Z6190,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u117 Z2764 117),(R Z7578 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4562,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R Z5471 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z6737,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u80 Z577 80),(R Z4798 u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1373,(R Z5630 u60 60),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6888,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4012,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z5039,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u80 Z1651 80),(R Z5841 u60 60),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7166,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z290,Z4391,Z290,Z290⟩,⟨Z1025,(R (R Z5361 u60 60) u100 100),Z1025,Z1025⟩,⟨(R Z1895 u53 53),Z6398,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2825,Z7654,Z2825,Z2825⟩⟩,⟨⟨Z436,(R Z4644 u60 60),Z436,Z436⟩,⟨(R u84 Z1209 84),Z5515,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2045,Z6759,Z2045,Z2045⟩,(R u121 Z3059 121)⟩,⟨⟨Z621,(R Z4839 u100 100),Z621,Z621⟩,⟨(R u84 Z1425 84),(R (R Z5661 u60 60) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6920,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4095,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z888 u20 20),(R Z5234 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1706,Z5962,Z1706,Z1706⟩,⟨(R u116 Z2642 116),Z7265,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4470 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5396 u127 127),Z1079,Z1079⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6542 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7743 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z478,(R Z4688 u60 60),Z478,Z478⟩,⟨(R u57 Z1239 57),Z5560,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u100 100),Z6821,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u126 Z3301 126)⟩,⟨⟨Z651,(R Z4866 u60 60),Z651,Z651⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5697 u100 100) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6987,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3547⟩⟩,⟨⟨⟨Z141,(R Z4248 u60 60),Z141,Z141⟩,⟨Z910,(R Z5275 u60 60),Z910,Z910⟩,⟨Z1757,Z6046,Z1757,Z1757⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7365,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z334,(R (R Z4508 u60 60) u100 100),Z334,Z334⟩,⟨(R Z1127 u94 94),(R Z5431 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1975 u110 110),Z6713,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u116 Z2923 116),Z7800,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z496,Z4746,Z496,Z496⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5595 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),Z6849,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3328⟩,⟨⟨(R u7 Z722 7),(R Z4896 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1560,(R Z5741 u60 60),Z1560,Z1560⟩,⟨(R u107 Z2440 107),Z7048,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z799 80),(R (R Z5000 u60 60) u100 100),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1606,(R Z5787 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R Z7136 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,Z4342,Z247,Z247⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5340 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1819,Z6214,Z1819,Z1819⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7591 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4578,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z5486 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z6741,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u108 Z582 108),Z4807,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1381,Z5640,Z1381,Z1381⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6892,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4041 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z5045 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5850 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2590 116),(R Z7217 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z294,Z4412,Z294,Z294⟩,⟨(R Z1049 u53 53),(R Z5371 u60 60),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1902,Z6422,Z1902,Z1902⟩,⟨(R Z2849 u53 53),(R Z7690 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z453,Z4655,Z453,Z453⟩,⟨Z1217,(R Z5525 u100 100),Z1217,Z1217⟩,⟨Z2050,Z6794,Z2050,Z2050⟩,(R u116 Z3115 116)⟩,⟨⟨Z628,(R Z4846 u100 100),Z628,Z628⟩,⟨(R u84 Z1429 84),(R Z5669 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6926,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4115 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z895,Z5244,Z895,Z895⟩,⟨Z1720,Z5986,Z1720,Z1720⟩,⟨(R u116 Z2647 116),Z7275,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4482 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5402 u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1951,(R Z6566 u28 28),Z1951,Z1951⟩,⟨Z2908,(R Z7749 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z482,(R Z4703 u60 60),Z482,Z482⟩,⟨(R u57 Z1248 57),Z5567,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u100 100),Z6831,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u126 Z3305 126)⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z4880,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1484,(R (R (R Z5707 u60 60) u100 100) u127 127),Z1484,Z1484⟩,⟨(R Z2347 u125 125),(R Z6995 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3609⟩⟩,⟨⟨⟨Z163,(R Z4267 u100 100),Z163,Z163⟩,⟨Z935,Z5287,Z935,Z935⟩,⟨(R Z1761 u100 100),Z6070,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7491 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4514,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5438,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z6719,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z7824,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4772 u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1317,Z5605,Z1317,Z1317⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6856,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3355⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4934,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1574,(R (R Z5752 u60 60) u127 127),Z1574,Z1574⟩,⟨(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),Z7084,(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36541 ok36541)
