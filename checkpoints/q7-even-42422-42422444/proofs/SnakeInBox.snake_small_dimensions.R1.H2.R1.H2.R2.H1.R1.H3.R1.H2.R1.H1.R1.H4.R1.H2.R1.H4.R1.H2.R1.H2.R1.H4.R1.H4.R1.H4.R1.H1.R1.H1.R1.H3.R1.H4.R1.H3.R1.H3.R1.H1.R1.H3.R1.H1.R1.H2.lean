import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s20414 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412580083304722071596) (lf 155653) (lf 155653)) (node (lf 1450149) (lf 1130507970409906202) (lf 1450149) (lf 1450149)) (node (lf 1728661) (lf 8191147090228696973344) (lf 1728661) (lf 1728661)) (lf 3350935)) (node (node (lf 1187979) (lf 1008906378532044854) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 1044912088490803208) (lf 3959857203) (lf 3959857203)) (node (lf 15504007331) (lf 1044946177378304068) (lf 15504007331) (lf 15504007331)) (lf 774704906874748956)) (node (node (lf 7896026202252887867526) (lf 126450951569466) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738356162593) (lf 8781587002582412951560) (lf 35738356162593) (lf 35738356162593)) (lf 132507192058063) (lf 85772107743256)) (node (node (lf 106113677910173) (lf 16643981402) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120437257) (lf 7305793440084505690132) (lf 44535120437257) (lf 44535120437257)) (lf 2105581) (lf 7896026204447548293148))) (node (node (node (lf 1597603) (lf 9150593961442522431532) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1130534359360454692) (lf 1417261) (lf 1417261)) (node (lf 15101255833) (lf 7231916400593078714404) (lf 15101255833) (lf 15101255833)) (lf 3359063)) (node (node (lf 14026940553) (lf 8486466144289054965814) (lf 14026940553) (lf 14026940553)) (node (lf 12685058213) (lf 6125012661583527231496) (lf 12685058213) (lf 12685058213)) (lf 61029808136231) (lf 1116987274648551468)) (node (node (lf 1319065) (lf 1116998268757950528) (lf 1319065) (lf 1319065)) (node (lf 9445602264933595480224) (lf 7010483400919983849484) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132507057856721) (lf 100065759117336)) (node (node (lf 2885984291) (lf 131956697071716) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 1044923084546768918) (lf 58829979607107) (lf 58829979607107)) (lf 3482023) (lf 10469457948))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 1130525563669954602) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 191321466421276) (lf 1044942876830105638) (lf 191321466421276) (lf 191321466421276)) (lf 3482023)) (node (node (lf 12013723795) (lf 1035927976967716918) (lf 12013723795) (lf 12013723795)) (node (lf 12282405017) (lf 8781388844198808289288) (lf 12282405017) (lf 12282405017)) (lf 8781695141208057757862) (lf 1035933476472012864)) (node (node (lf 2214830101) (lf 8486466154184659615816) (lf 2214830101) (lf 2214830101)) (node (lf 1613893) (lf 6493929535256949604372) (lf 1613893) (lf 1613893)) (lf 2056439) (lf 10201284632)) (node (node (lf 55528894341157) (lf 1130507969201946632) (lf 55528894341157) (lf 55528894341157)) (node (lf 129756332327052) (lf 8191246163922941165590) (lf 129756332327052) (lf 129756332327052)) (lf 3277077) (lf 8486511165991677591580))) (node (node (node (lf 7379382255801213173892) (lf 8855401024664405458996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362477613) (lf 1130534361105285182) (lf 4362477613) (lf 4362477613)) (node (lf 15101321377) (lf 7305793455477668479024) (lf 15101321377) (lf 15101321377)) (lf 774702707851493400)) (node (node (lf 12147957909) (lf 1026938369496236090) (lf 12147957909) (lf 12147957909)) (node (lf 12953559221) (lf 7305703361494888349704) (lf 12953559221) (lf 12953559221)) (lf 16175145161) (lf 1080989264223535204)) (node (node (lf 14966595743) (lf 125358687682646) (lf 14966595743) (lf 14966595743)) (node (lf 1468220762355195970) (lf 6125057704176870785044) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 7986667575) (lf 6715389547731715719196)) (node (node (lf 125906229436549) (lf 1130496974890811412) (lf 125906229436549) (lf 125906229436549)) (node (lf 15101206729) (lf 6125057710773940551712) (lf 15101206729) (lf 15101206729)) (lf 3195173) (lf 8855247897879028072492)))) (node (node (node (node (lf 1138821) (lf 8412616112101741101100) (lf 1138821) (lf 1138821)) (node (lf 1908913) (lf 1130534358689366042) (lf 1908913) (lf 1908913)) (node (lf 52232641372183) (lf 7305793446681575456800) (lf 52232641372183) (lf 52232641372183)) (lf 3522881)) (node (node (lf 1302667) (lf 7896071254737473241142) (lf 1302667) (lf 1302667)) (node (lf 12148170915) (lf 6493920521460625080328) (lf 12148170915) (lf 12148170915)) (node (lf 195719848542276) (lf 1044957172494745668) (lf 195719848542276) (lf 195719848542276)) (lf 85771235835932)) (node (node (lf 13745439023113) (lf 16107044922) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575613) (lf 6124985642184786214924) (lf 12953575613) (lf 12953575613)) (lf 1974385) (lf 774702705905336344)) (node (node (lf 106113677893777) (lf 125359358771296) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912455614661) (lf 8191246162823429537812) (lf 114912455614661) (lf 114912455614661)) (lf 17249018097) (lf 8486322014807327686684))) (node (node (node (lf 1409359877) (lf 125355869110316) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1130511269750145062) (lf 26941055082509) (lf 26941055082509)) (node (lf 2040009) (lf 7674737337554715590692) (lf 2040009) (lf 2040009)) (lf 3342687)) (node (node (lf 1204243) (lf 1026920777310224438) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 6493974564656153624584) (lf 1499191) (lf 1499191)) (lf 128108608643271) (lf 1008905281906409524)) (node (node (lf 1270064574820999186) (lf 1008911876761583680) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 5033746499) (lf 7305658327697637818380) (lf 5033746499) (lf 5033746499)) (lf 141303419117745) (lf 10201022488)) (node (node (lf 12013838499) (lf 16107044970) (lf 12013838499) (lf 12013838499)) (node (lf 15906513099) (lf 7231916392896497319958) (lf 15906513099) (lf 15906513099)) (lf 3178761) (lf 8486367050803601473564))) (node (node (node (lf 13221798021) (lf 1026919677798334516) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 1130512369932877872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123160269340878) (lf 8781541983078813581350) (lf 123160269340878) (lf 123160269340878)) (lf 3375481)) (node (node (lf 7748434236364146507923) (lf 12214681654) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039991) (lf 7231871349203642138632) (lf 2039991) (lf 2039991)) (lf 132506789404901) (lf 1117002667811340360)) (node (node (lf 103914386186389) (lf 1026930673317609544) (lf 103914386186389) (lf 103914386186389)) (node (lf 1614019) (lf 8191029990041315360788) (lf 1614019) (lf 1614019)) (lf 2056419) (lf 123155503644696)) (node (node (lf 12148056227) (lf 1130517864806744072) (lf 12148056227) (lf 12148056227)) (node (lf 16040730831) (lf 6051252716781923729434) (lf 16040730831) (lf 16040730831)) (lf 3277079) (lf 8486529180390187106332))) (node (node (node (lf 1663115) (lf 8412724202890844700724) (lf 1663115) (lf 1663115)) (node (lf 12953460909) (lf 1130525565817438282) (lf 12953460909) (lf 12953460909)) (node (lf 17248821409) (lf 8781532981377116962864) (lf 17248821409) (lf 17248821409)) (lf 864774700399067160)) (node (node (lf 6641530511650192507012) (lf 125351037190202) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685058205) (lf 1044931879700398088) (lf 12685058205) (lf 12685058205)) (lf 1630363545429098538) (lf 1138794)) (node (node (lf 12819095703) (lf 14362165334) (lf 12819095703) (lf 12819095703)) (node (lf 127007083520195) (lf 7305658332095684329492) (lf 127007083520195) (lf 127007083520195)) (lf 16577650871) (lf 8486276978811053899804)) (node (node (lf 6912663591) (lf 1130493676490096662) (lf 6912663591) (lf 6912663591)) (node (lf 16174948497) (lf 1044925284241145888) (lf 16174948497) (lf 16174948497)) (lf 3244337) (lf 7896026213243641315372)))) (node (node (node (node (lf 1204359) (lf 117659287601196) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1130500274231050272) (lf 1400875) (lf 1400875)) (node (lf 12618104419007622332438) (lf 7674737335355692335136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3342663)) (node (node (lf 1695903) (lf 864791191127326774) (lf 1695903) (lf 1695903)) (node (lf 819754100241744018) (lf 1044916486537379848) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 128108474425541) (lf 1044949476047454278) (lf 128108474425541) (lf 128108474425541)) (lf 1116978478555529244)) (node (node (lf 1261021641035644936) (lf 109964048269376) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115691323553) (lf 1044916486805815308) (lf 106115691323553) (lf 106115691323553)) (lf 1657386792661942320) (lf 8486313005409049673752)) (node (node (lf 7084274890716363292816) (lf 9150666047623862812768) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13490512009) (lf 1044949472692011028) (lf 13490512009) (lf 13490512009)) (lf 1157561459784024256) (lf 900805692213379100))) (node (node (node (lf 2483134469) (lf 136350985551916) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 1130525563401519142) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376087635) (lf 7305676356389798494246) (lf 6376087635) (lf 6376087635)) (lf 3457381)) (node (node (lf 3422740499) (lf 8412724203990356328502) (lf 3422740499) (lf 3422740499)) (node (lf 11437512780695877238806) (lf 1044923083607244808) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 135805324288199) (lf 1116991672695062580)) (node (node (lf 85772310036618) (lf 8855464081656258527296) (lf 85772310036618) (lf 85772310036618)) (node (lf 14161584323) (lf 7305703363693911605260) (lf 14161584323) (lf 14161584323)) (lf 9445818464107209818288) (lf 8855301930079440338968)) (node (node (lf 15235080355) (lf 1130484879457419272) (lf 15235080355) (lf 15235080355)) (node (lf 15906513093) (lf 7305766419586253045782) (lf 15906513093) (lf 15906513093)) (lf 3293449) (lf 109961632350236))) (node (node (node (lf 1368199) (lf 864790090541957172) (lf 1368199) (lf 1368199)) (node (lf 909361) (lf 138004279984176) (lf 909361) (lf 909361)) (node (lf 1008928926440472734) (lf 7231916403891613597738) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3473785)) (node (node (lf 10182728842672787832836) (lf 105559156588602) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581209) (lf 8191102041038283653128) (lf 1581209) (lf 1581209)) (lf 132506789404873) (lf 1080981567373705302)) (node (node (lf 720662262378037388) (lf 13422641224) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369576645) (lf 1044919785877618708) (lf 15369576645) (lf 15369576645)) (lf 1859763) (lf 125354526933016)) (node (node (lf 12148121765) (lf 1130493675819008012) (lf 12148121765) (lf 12148121765)) (node (lf 14966972615) (lf 7305658335394219212826) (lf 14966972615) (lf 14966972615)) (lf 3490073) (lf 126454307012636))) (node (node (node (lf 147337511018500) (lf 125356405981236) (lf 147337511018500) (lf 147337511018500)) (node (lf 132504104607917) (lf 1130534363252768862) (lf 132504104607917) (lf 132504104607917)) (node (lf 7181475939) (lf 1044949474571059248) (lf 7181475939) (lf 7181475939)) (lf 1008889888475185176)) (node (node (lf 1252030384833749010) (lf 737338) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 4362592315) (lf 1044942874816839688) (lf 4362592315) (lf 4362592315)) (lf 16175177901) (lf 6346382606463792283672)) (node (node (lf 1318945) (lf 15033172058) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 1044928581970771988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 25233924214) (lf 810733700873879580)) (node (node (lf 15503646887) (lf 1130507970141470742) (lf 15503646887) (lf 15503646887)) (node (lf 6107619411) (lf 7674593220167616217120) (lf 6107619411) (lf 6107619411)) (lf 3473717) (lf 100067101294636)))) (node (node (node (node (lf 1335435) (lf 11543461932) (lf 1335435) (lf 1335435)) (node (lf 58827831861283) (lf 1130496975964553252) (lf 58827831861283) (lf 58827831861283)) (node (lf 1843415) (lf 1044957170078826528) (lf 1843415) (lf 1843415)) (lf 3195211)) (node (node (lf 11879456909) (lf 8265042165009354391606) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856916) (lf 6493929528659879837704) (lf 169328347856916) (lf 169328347856916)) (lf 1044961022799544484) (lf 1026915282100977708)) (node (node (lf 10805780629) (lf 117660629778496) (lf 10805780629) (lf 10805780629)) (node (lf 12953460897) (lf 8781325796003048243212) (lf 12953460897) (lf 12953460897)) (lf 132507192074449) (lf 7084369463003828371480)) (node (node (lf 8265006124671624741008) (lf 8855473108646722584676) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15638077641) (lf 6125039690877872898070) (lf 15638077641) (lf 15638077641)) (lf 3227907) (lf 1026906483658801180))) (node (node (node (lf 9463472261) (lf 8264961099116549947444) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 1130507971483648042) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232909840411) (lf 1044939578295173158) (lf 52232909840411) (lf 52232909840411)) (lf 3441003)) (node (node (lf 10403094675) (lf 8486529194683838267446) (lf 10403094675) (lf 10403094675)) (node (lf 16577454263) (lf 6493992579054663139336) (lf 16577454263) (lf 16577454263)) (lf 131407143297191) (lf 126452897726522)) (node (node (lf 18143888236557) (lf 1080969471202246720) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 1044942875085275148) (lf 15235342531) (lf 15235342531)) (lf 811091) (lf 109961363914776)) (node (node (lf 1351717) (lf 1130493675550572552) (lf 1351717) (lf 1351717)) (node (lf 129756332376260) (lf 8191237156723686408214) (lf 129756332376260) (lf 129756332376260)) (lf 3260685) (lf 1026906483659063324))) (node (node (node (lf 1188989885655097348) (lf 8486403092794760036404) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 516135) (lf 1130514569895690302) (lf 516135) (lf 516135)) (node (lf 6510223393) (lf 1044943976610185258) (lf 6510223393) (lf 6510223393)) (lf 3219847)) (node (node (lf 12147925139) (lf 1008916274136809530) (lf 12147925139) (lf 12147925139)) (node (lf 34638576050203) (lf 7305676339897124077576) (lf 34638576050203) (lf 34638576050203)) (lf 16175145189) (lf 1035951068658057312)) (node (node (lf 846764701413179532) (lf 123159664394326) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15369543813) (lf 7305631310497920057364) (lf 15369543813) (lf 15369543813)) (lf 8121147479) (lf 9150666008041444212760)) (node (node (lf 15369412773) (lf 1130507969470382092) (lf 15369412773) (lf 15369412773)) (node (lf 62128917192777) (lf 7305793443383040573466) (lf 62128917192777) (lf 62128917192777)) (lf 3178785) (lf 131951865233436))) (node (node (node (lf 10537246853) (lf 136351522422836) (lf 10537246853) (lf 10537246853)) (node (lf 132504104607889) (lf 6051162634893771505672) (lf 132504104607889) (lf 132504104607889)) (node (lf 15504023779) (lf 1044949475510583358) (lf 15504023779) (lf 15504023779)) (lf 83571944275992)) (node (node (lf 118209782145171) (lf 1035953265466703930) (lf 118209782145171) (lf 118209782145171)) (node (lf 12886466718) (lf 1044943974328483848) (lf 12886466718) (lf 12886466718)) (lf 1957999) (lf 8412417942723020161048)) (node (node (lf 53330676293657) (lf 131948912394330) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646665) (lf 7674638249566820237332) (lf 1646665) (lf 1646665)) (lf 2040041) (lf 98966515908636)) (node (node (lf 1368229) (lf 1130493676758532122) (lf 1368229) (lf 1368229)) (node (lf 1728707) (lf 1044928582776078368) (lf 1728707) (lf 1728707)) (lf 3408183) (lf 94565114003500))))) (node (node (node (node (node (lf 286725) (lf 864785693569187884) (lf 286725) (lf 286725)) (node (lf 1351817) (lf 1130512368456482842) (lf 1351817) (lf 1351817)) (node (lf 1613973) (lf 1044931881311010848) (lf 1613973) (lf 1613973)) (lf 3375425)) (node (node (lf 1187975) (lf 1026920777309962294) (lf 1187975) (lf 1187975)) (node (lf 3557187603) (lf 5682263782215928414216) (lf 3557187603) (lf 3557187603)) (node (lf 1035953273856082082) (lf 8191291225207982391364) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 810733703893778460)) (node (node (lf 7896026205551489900678) (lf 15435874362) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 175926223028272) (lf 1044957168468213768) (lf 175926223028272) (lf 175926223028272)) (lf 16108085478) (lf 6641602569237720039448)) (node (node (lf 123705863954589) (lf 8486529217773582450784) (lf 123705863954589) (lf 123705863954589)) (node (lf 1477220814650114056) (lf 7674728321559367811092) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 2105533) (lf 819740900128636956))) (node (node (node (lf 7158066364012550996100) (lf 123156845821996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1130496976098770982) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843401) (lf 7305703376888051138596) (lf 1843401) (lf 1843401)) (lf 3178845)) (node (node (lf 11879587985) (lf 9150548930943806783542) (lf 11879587985) (lf 11879587985)) (node (lf 12685058197) (lf 6051252706886319079432) (lf 12685058197) (lf 12685058197)) (lf 13208400242012121219142) (lf 900818890580885556)) (node (node (lf 1269787) (lf 12885639232) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 7305631306099873546252) (lf 1597507) (lf 1597507)) (lf 132507057660081) (lf 900803493190123544)) (node (node (lf 6644080675) (lf 136354743648356) (lf 6644080675) (lf 6644080675)) (node (lf 181425458995266) (lf 7231871356900223533078) (lf 181425458995266) (lf 181425458995266)) (lf 3514795) (lf 864776896402423836))) (node (node (node (lf 13221601413) (lf 900818886352912436) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 138004279935018) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1826911) (lf 8781532975879558823974) (lf 1826911) (lf 1826911)) (lf 3359091)) (node (node (lf 14161207443) (lf 8855473083357955145782) (lf 14161207443) (lf 14161207443)) (node (lf 1581239) (lf 6272640657369000624136) (lf 1581239) (lf 1581239)) (lf 9076843046387410583718) (lf 1080969472745799744)) (node (node (lf 88521223397525) (lf 117661166649416) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530236715075) (lf 7231799298206673846292) (lf 55530236715075) (lf 55530236715075)) (lf 2023651) (lf 8412724187497681911832)) (node (node (lf 55528894275589) (lf 1130511267736879112) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027448523) (lf 1044943975268007958) (lf 14027448523) (lf 14027448523)) (lf 3162391) (lf 1008892085552283676))) (node (node (node (lf 1155211) (lf 117659824472116) (lf 1155211) (lf 1155211)) (node (lf 7583834161) (lf 1130525565414785092) (lf 7583834161) (lf 7583834161)) (node (lf 123710025113761) (lf 7674728336952530599984) (lf 123710025113761) (lf 123710025113761)) (lf 810731504870522904)) (node (node (lf 10537312389) (lf 117654858416186) (lf 10537312389) (lf 10537312389)) (node (lf 12953559213) (lf 7453277314084833198088) (lf 12953559213) (lf 12953559213)) (lf 9150666052579048063176) (lf 1117018060974129252)) (node (node (lf 10671579287) (lf 1035945569153761366) (lf 10671579287) (lf 10671579287)) (node (lf 1468229558448218178) (lf 6493992585651732906004) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 16712130791) (lf 7895981168451274506268)) (node (node (lf 8412526040113556504708) (lf 1130500273425743892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16174948553) (lf 6493992592248802672672) (lf 16174948553) (lf 16174948553)) (lf 3260711) (lf 98967589650476)))) (node (node (node (node (lf 1335429) (lf 900814490588217388) (lf 1335429) (lf 1335429)) (node (lf 15637815433) (lf 1130493677161185312) (lf 15637815433) (lf 15637815433)) (node (lf 65426780905495) (lf 7674728328156437577760) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 1695883) (lf 8265006136212335362102) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 7231790284410349322248) (lf 12148170899) (lf 12148170899)) (node (lf 195719848542244) (lf 1071984267817238596) (lf 195719848542244) (lf 195719848542244)) (lf 1008892087766876188)) (node (node (lf 18143619768329) (lf 16643981370) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575601) (lf 6493920523659648335884) (lf 12953575601) (lf 12953575601)) (lf 62129856716849) (lf 9150359763266782461976)) (node (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490512069) (lf 1044943975133790228) (lf 13490512069) (lf 13490512069)) (lf 17248952545) (lf 819740901202378780))) (node (node (node (lf 2483101701) (lf 1035922479409578028) (lf 2483101701) (lf 2483101701)) (node (lf 1351106279510458404) (lf 1130512369261789222) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1646745) (lf 1044943976207532068) (lf 1646745) (lf 1646745)) (lf 3440993)) (node (node (lf 1543675923) (lf 100062672404534) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 7231844327605877866504) (lf 34638307581975) (lf 34638307581975)) (lf 135805726957799) (lf 1026919680415924276)) (node (node (lf 87421711769747) (lf 9150593972437638709312) (lf 87421711769747) (lf 87421711769747)) (node (lf 6644359235) (lf 1044926382410612748) (lf 6644359235) (lf 6644359235)) (lf 9445818464107210014928) (lf 8412580072309605793816)) (node (node (lf 15235063971) (lf 16643981418) (lf 15235063971) (lf 15235063971)) (node (lf 14027415693) (lf 7305703369191469744150) (lf 14027415693) (lf 14027415693)) (lf 3211529) (lf 864776897476165660))) (node (node (node (lf 7231862348606289805445) (lf 1035926877187293236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 401451) (lf 1130514568956166192) (lf 401451) (lf 401451)) (node (lf 1008928926440472734) (lf 1044946175365038118) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408249)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (node (lf 1581237) (lf 7305658325498614562824) (lf 1581237) (lf 1581237)) (lf 136904835916005) (lf 13422878792)) (node (node (lf 88521223348365) (lf 8855464086054305038408) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369543875) (lf 1044917586854330388) (lf 15369543875) (lf 15369543875)) (lf 2056403) (lf 8486529178191163850776)) (node (node (lf 15369281699) (lf 1130525561388253192) (lf 15369281699) (lf 15369281699)) (node (lf 13893198023) (lf 7010483408616565243930) (lf 13893198023) (lf 13893198023)) (lf 3293463) (lf 1026906484061798428))) (node (node (node (lf 1155085) (lf 8486511179185817124916) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 1130534361910591562) (lf 11879686289) (lf 11879686289)) (node (lf 1153045214564843680) (lf 7453376415266868084784) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 900803497418096664)) (node (node (lf 1237015) (lf 126450683035706) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 8781442887394336833544) (lf 12684992669) (lf 12684992669)) (lf 1630361895557480490) (lf 1117024658043895920)) (node (node (lf 14966579351) (lf 136353804124246) (lf 14966579351) (lf 14966579351)) (node (lf 127008023044291) (lf 7674593213570546450452) (lf 127008023044291) (lf 127008023044291)) (lf 1117028512710705334) (lf 8855211860285916020764)) (node (node (lf 1324114369164140578) (lf 1130494776001740822) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 132506252353681) (lf 6494001599448057430048) (lf 132506252353681) (lf 132506252353681)) (lf 3375413) (lf 8264961094718503436332)))) (node (node (node (node (lf 1335431) (lf 1008900880974168108) (lf 1335431) (lf 1335431)) (node (lf 3959791659) (lf 1130507970812559392) (lf 3959791659) (lf 3959791659)) (node (lf 12618104422856248573974) (lf 8191246169420499304480) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3457353)) (node (node (lf 927828394321723526) (lf 8855301946572114755638) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1482805) (lf 5903633718300100444168) (lf 1482805) (lf 1482805)) (node (lf 130307766132933) (lf 1044957172628963398) (lf 130307766132933) (lf 130307766132933)) (lf 810742499986800684)) (node (node (lf 1261025489527668744) (lf 8412679173491640680512) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953559217) (lf 6124994649384040972300) (lf 12953559217) (lf 12953559217)) (lf 202317723467824) (lf 8855247886883911794712)) (node (node (lf 8264866511433774596240) (lf 131956428636256) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 114912455598217) (lf 1044957169273520148) (lf 114912455598217) (lf 114912455598217)) (lf 3162371) (lf 963856087936090140))) (node (node (node (lf 2483200005) (lf 7084369478396991160372) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 138004279902246) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376087579) (lf 7231916401692590342182) (lf 6376087579) (lf 6376087579)) (lf 3539301)) (node (node (lf 5570224147) (lf 1008906379203444790) (lf 5570224147) (lf 5570224147)) (node (lf 12282388631) (lf 8781370829800298774536) (lf 12282388631) (lf 12282388631)) (lf 131407143526599) (lf 900819990092513334)) (node (node (lf 86871821664394) (lf 125357211287616) (lf 86871821664394) (lf 86871821664394)) (node (lf 15235326147) (lf 8191147079233580695564) (lf 15235326147) (lf 15235326147)) (lf 9445818464106941382832) (lf 9150449835259330035736)) (node (node (lf 12013887651) (lf 1130485978969063432) (lf 12013887651) (lf 12013887651)) (node (lf 14027366541) (lf 1044939577221431318) (lf 14027366541) (lf 14027366541)) (lf 3178765) (lf 8486466129995403804700))) (node (node (node (lf 1630343) (lf 8265006135112823734324) (lf 1630343) (lf 1630343)) (node (lf 352295) (lf 1130534360165761072) (lf 352295) (lf 352295)) (node (lf 122609909481630) (lf 7305703380186586021930) (lf 122609909481630) (lf 122609909481630)) (lf 3506553)) (node (node (lf 10268876947) (lf 1026926274868150330) (lf 10268876947) (lf 10268876947)) (node (lf 2040001) (lf 1044926382142177288) (lf 2040001) (lf 2040001)) (lf 16175145191) (lf 1117010364392734806)) (node (node (lf 846764701413228692) (lf 136352864600136) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13490495621) (lf 6125039689778361270292) (lf 13490495621) (lf 13490495621)) (lf 1728691) (lf 1035911484293300248)) (node (node (lf 11611185285) (lf 1130494775330652172) (lf 11611185285) (lf 11611185285)) (node (lf 16040714439) (lf 7305676349792728727578) (lf 16040714439) (lf 16040714439)) (lf 3162395) (lf 1080949679992946716))) (node (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 5460866824533992112136) (lf 132503030833297) (lf 132503030833297)) (node (lf 6778806339) (lf 1044942878440718398) (lf 6778806339) (lf 6778806339)) (lf 1026904286984699928)) (node (node (lf 1252047977019793426) (lf 1026943867054456890) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 4362592311) (lf 8781532959386884407304) (lf 4362592311) (lf 4362592311)) (lf 1941733) (lf 6715317487938654404632)) (node (node (lf 35736342732825) (lf 1117018059967332442) (lf 35736342732825) (lf 35736342732825)) (node (lf 8486466154191170060422) (lf 7231916391796985692180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 25233924214) (lf 8264952078723155656732)) (node (node (lf 127005875298467) (lf 138004279771158) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839151123) (lf 8191102054232423186464) (lf 5839151123) (lf 5839151123)) (lf 3506485) (lf 864785690750566444)))) (node (node (node (node (lf 1597579) (lf 8412724198492798189612) (lf 1597579) (lf 1597579)) (node (lf 11544125578) (lf 1130500274499485732) (lf 11544125578) (lf 11544125578)) (node (lf 1761481) (lf 7231871364596804927524) (lf 1761481) (lf 1761481)) (lf 3244363)) (node (node (lf 14026940557) (lf 8412616117599299239990) (lf 14026940557) (lf 14026940557)) (node (lf 169328347742228) (lf 7010438362724686807048) (lf 169328347742228) (lf 169328347742228)) (lf 1062975421309026468) (lf 1026915282369413164)) (node (node (lf 10268876937) (lf 1008911876090445888) (lf 10268876937) (lf 10268876937)) (node (lf 17248559281) (lf 7010456379322219577356) (lf 17248559281) (lf 17248559281)) (lf 132507192074417) (lf 8264961083723387158552)) (node (node (lf 8265006124671490523280) (lf 126459138850916) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14027399305) (lf 6493974572352735019030) (lf 14027399305) (lf 14027399305)) (lf 3260675) (lf 1035913683047759900))) (node (node (node (lf 10000343173) (lf 8412535051706494795828) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 1130512369530224682) (lf 130304007577741) (lf 130304007577741)) (node (lf 794715) (lf 7305793449980110340134) (lf 794715) (lf 794715)) (lf 3285391)) (node (node (lf 12013707411) (lf 1026920777712959542) (lf 12013707411) (lf 12013707411)) (node (lf 16577388711) (lf 7305649318299359805448) (lf 16577388711) (lf 16577388711)) (lf 135805189808295) (lf 900825487650652224)) (node (node (lf 2214830107) (lf 12885770304) (lf 2214830107) (lf 2214830107)) (node (lf 14161633475) (lf 1044943974596919308) (lf 14161633475) (lf 14161633475)) (lf 811059) (lf 8486466127796380549144)) (node (node (lf 55528357404707) (lf 1130494775062216712) (lf 55528357404707) (lf 55528357404707)) (node (lf 114362766885004) (lf 1044942875756363798) (lf 114362766885004) (lf 114362766885004)) (lf 3178773) (lf 1116978477548650524))) (node (node (node (lf 145140366778372) (lf 8855337974269622157364) (lf 145140366778372) (lf 145140366778372)) (node (lf 909351) (lf 1130517868430622782) (lf 909351) (lf 909351)) (node (lf 1585320401457250336) (lf 8781541985277836836906) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3416479)) (node (node (lf 99516339658901) (lf 1026930672914726970) (lf 99516339658901) (lf 99516339658901)) (node (lf 1414164371814629418) (lf 1044928581165465608) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 16712016101) (lf 15033491552)) (node (node (lf 10805829787) (lf 8486529212276024311894) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 7674566191972782178324) (lf 1630279) (lf 1630279)) (lf 8121147447) (lf 131951596797976)) (node (node (lf 15369281669) (lf 1130534357749841932) (lf 15369281669) (lf 15369281669)) (node (lf 184725470322760) (lf 7453376403172240179226) (lf 184725470322760) (lf 184725470322760)) (lf 3211553) (lf 136349911810076))) (node (node (node (lf 11610988677) (lf 864791188308705334) (lf 11610988677) (lf 11610988677)) (node (lf 1080969475564863632) (lf 6124949611188743929864) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15369789635) (lf 1071984267414585406) (lf 15369789635) (lf 15369789635)) (lf 1080947482513244184)) (node (node (lf 118209782210711) (lf 125351439925306) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935550622) (lf 1044946173351772168) (lf 105565935550622) (lf 105565935550622)) (lf 62129856929895) (lf 8486204919017992585240)) (node (node (lf 1297071879269613592) (lf 136347495776346) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 44535120453701) (lf 1044931880505704468) (lf 44535120453701) (lf 44535120453701)) (lf 2105595) (lf 819740897981153308)) (node (node (lf 1450151) (lf 1130494776270176282) (lf 1450151) (lf 1450151)) (node (lf 1728659) (lf 7231916398394055458848) (lf 1728659) (lf 1728659)) (lf 3522871) (lf 1080958476085575724))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8855301941074556616748) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1908901) (lf 1130514567479771162) (lf 1908901) (lf 1908901)) (node (lf 14094467220) (lf 8781442900588476366880) (lf 14094467220) (lf 14094467220)) (lf 3408193)) (node (node (lf 1302673) (lf 1080963973643714614) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 5903624711100845686792) (lf 3959873587) (lf 3959873587)) (node (lf 1876069) (lf 1044949475913236548) (lf 1876069) (lf 1876069)) (lf 819740903416971292)) (node (node (lf 1253401) (lf 131948912394298) (lf 1253401) (lf 1253401)) (node (lf 175926223028256) (lf 8781650052977196253192) (lf 175926223028256) (lf 175926223028256)) (lf 16108085454) (lf 6715389545532692463640)) (node (node (lf 106113677893785) (lf 1026943867457142880) (lf 106113677893785) (lf 106113677893785)) (node (lf 1477224663142154248) (lf 8191237155624174780436) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 1941693) (lf 8264961085922410414108))) (node (node (node (lf 1089541) (lf 1026915280154820652) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 1130500274633703462) (lf 26941055131661) (lf 26941055131661)) (node (lf 2040033) (lf 7674638258362913259556) (lf 2040033) (lf 2040033)) (lf 3162463)) (node (node (lf 14027071633) (lf 117659958689846) (lf 14027071633) (lf 14027071633)) (node (lf 12148056213) (lf 6125039683181291503624) (lf 12148056213) (lf 12148056213)) (lf 13208400242012121219110) (lf 963869285364187188)) (node (node (lf 50031738724379) (lf 8412724209487914467392) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 8191075021639542636556) (lf 4765294659) (lf 4765294659)) (lf 141303419314385) (lf 83568923983896)) (node (node (lf 2886000675) (lf 15435907174) (lf 2886000675) (lf 2886000675)) (node (lf 113263322349706) (lf 7305658333195195957270) (lf 113263322349706) (lf 113263322349706)) (lf 3547567) (lf 8265006121918684200988))) (node (node (node (lf 11074183301) (lf 98962086772788) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 1130534359763107882) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332690034775) (lf 7674737338654227218470) (lf 53332690034775) (lf 53332690034775)) (lf 3391859)) (node (node (lf 12013756563) (lf 9150620988537844842550) (lf 12013756563) (lf 12013756563)) (node (lf 12953510041) (lf 6494001586253917896712) (lf 12953510041) (lf 12953510041)) (lf 9076870068535266164902) (lf 963880280480464968)) (node (node (lf 88521223397517) (lf 13422510152) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530236715013) (lf 7305586274501646270484) (lf 55530236715013) (lf 55530236715013)) (lf 2023635) (lf 8486511163792654336024)) (node (node (lf 10773348927598900822020) (lf 1130512367248523272) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027448519) (lf 1044949472826228758) (lf 14027448519) (lf 14027448519)) (lf 3211543) (lf 9150593952646429409308))) (node (node (node (lf 1269899) (lf 1008905279020679220) (lf 1269899) (lf 1269899)) (node (lf 62126769446957) (lf 1130517868967493702) (lf 62126769446957) (lf 62126769446957)) (node (lf 17248821457) (lf 8191237171017337569328) (lf 17248821457) (lf 17248821457)) (lf 819738704125280280)) (node (node (lf 12147990677) (lf 14362001466) (lf 12147990677) (lf 12147990677)) (node (lf 12953559197) (lf 7674638242969750470664) (lf 12953559197) (lf 12953559197)) (lf 61030076604459) (lf 131950455947370)) (node (node (lf 12819095707) (lf 9150621006130030886998) (lf 12819095707) (lf 12819095707)) (node (lf 1468229559387750471) (lf 6494001592850987663380) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 16577781975) (lf 774704903854850076)) (node (node (lf 1368103) (lf 1130507970007253012) (lf 1368103) (lf 1368103)) (node (lf 16175079633) (lf 7010501426313609642016) (lf 16175079633) (lf 16175079633)) (lf 3309863) (lf 819749694074175532)))) (node (node (node (node (lf 1597573) (lf 109962706092076) (lf 1597573) (lf 1597573)) (node (lf 1908873) (lf 1130494776672829472) (lf 1908873) (lf 1908873)) (node (lf 12618104422856248672326) (lf 8191237162221244547104) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162439)) (node (node (lf 1302663) (lf 8412580088802280210486) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 7305577260705321746440) (lf 12282388643) (lf 12282388643)) (node (lf 1603336999258325028) (lf 1044946177512521798) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1026906486007955484)) (node (node (lf 18143619751945) (lf 8412616123096857378880) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575585) (lf 7010429357724455305228) (lf 12953575585) (lf 12953575585)) (lf 202317723713616) (lf 94568200896536)) (node (node (lf 123708011454621) (lf 1117015860944126048) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027399367) (lf 1044946174157078548) (lf 14027399367) (lf 14027399367)) (lf 17248952513) (lf 8855256896282189807644))) (node (node (node (lf 4630585349) (lf 11543593004) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1130514568285077542) (lf 97318390292645) (lf 97318390292645)) (node (lf 2039961) (lf 8191291207615796346916) (lf 2039961) (lf 2039961)) (lf 3514795)) (node (node (lf 1812111379) (lf 1080963973643976758) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 7305631303900850290696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 131407277777095) (lf 1035926879402246196)) (node (node (lf 711654513434574986) (lf 123158187999296) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 8781397853597086302220) (lf 13356277955) (lf 13356277955)) (lf 9445818464107210014896) (lf 8486367048604578218008)) (node (node (lf 11476983971) (lf 136355548954736) (lf 11476983971) (lf 11476983971)) (node (lf 13624713357) (lf 7674638250666331865110) (lf 13624713357) (lf 13624713357)) (lf 3227913) (lf 8855301932278463594524))) (node (node (node (lf 1122439) (lf 1080962874132086836) (lf 1122439) (lf 1122439)) (node (lf 401447) (lf 1130517867491098672) (lf 401447) (lf 401447)) (node (lf 123160269340830) (lf 8191291208715307974694) (lf 123160269340830) (lf 123160269340830)) (lf 3424633)) (node (node (lf 29139004465171) (lf 136351656640566) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482905) (lf 7453232278088559411208) (lf 1482905) (lf 1482905)) (lf 128108608659657) (lf 117656804606038)) (node (node (lf 103914654638221) (lf 9150611991234194735176) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369543875) (lf 7010456383720266088468) (lf 15369543875) (lf 15369543875)) (lf 2056371) (lf 1026904285038542872)) (node (node (lf 125905692565667) (lf 138004279656456) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 7305631313796454940698) (lf 14966972619) (lf 14966972619)) (lf 3408153) (lf 125354795368476))) (node (node (node (lf 1206988891270258692) (lf 123157382692916) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16174686381) (lf 1130525566220091472) (lf 16174686381) (lf 16174686381)) (node (lf 1859683) (lf 7674737344151785357360) (lf 1859683) (lf 1859683)) (lf 963853892201398296)) (node (node (lf 47832447000599) (lf 7114276922) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 1044939576281907208) (lf 1564735) (lf 1564735)) (lf 16175177957) (lf 16644104312)) (node (node (lf 14966841503) (lf 1026943867054456922) (lf 14966841503) (lf 14966841503)) (node (lf 127008023109831) (lf 1044926382947483668) (lf 127008023109831) (lf 127008023109831)) (lf 2039929) (lf 94568469331996)) (node (node (lf 12282290339) (lf 1130496975025029142) (lf 12282290339) (lf 12282290339)) (node (lf 8855446076609906933904) (lf 7231871362397781671968) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3391797) (lf 8412535047308448284716)))) (node (node (node (node (lf 1597575) (lf 94565114265644) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 1130534359092019232) (lf 58827831877675) (lf 58827831877675)) (node (lf 14967038151) (lf 1044943975939096608) (lf 14967038151) (lf 14967038151)) (lf 3490121)) (node (node (lf 9731940489) (lf 105565330604086) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 6124994647185017716744) (lf 29140480991253) (lf 29140480991253)) (node (lf 1062977070778040516) (lf 1071984267951456326) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 94567060160556)) (node (node (lf 88520954929301) (lf 963875880487796800) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953559201) (lf 6493929530858903093260) (lf 12953559201) (lf 12953559201)) (lf 132507192107241) (lf 98966247473176)) (node (node (lf 8265006124671624773784) (lf 136354475212896) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15638012101) (lf 1071984264596013076) (lf 15638012101) (lf 15638012101)) (lf 3187075) (lf 85767947239452))) (node (node (node (lf 4630683653) (lf 7896026217641687826484) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059277) (lf 1130534359494672422) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586587) (lf 7305703377987562766374) (lf 6107586587) (lf 6107586587)) (lf 3457383)) (node (node (lf 5570256915) (lf 8855446061760190873654) (lf 5570256915) (lf 5570256915)) (node (lf 12819292327) (lf 6125057697579801018376) (lf 12819292327) (lf 12819292327)) (lf 127008828350631) (lf 1008906381418037302)) (node (node (lf 1286173) (lf 1035933474525855808) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 1044931879968833548) (lf 13624729795) (lf 13624729795)) (lf 9445818463007429755056) (lf 105563317338136)) (node (node (lf 15235113123) (lf 1130488177992351752) (lf 15235113123) (lf 15235113123)) (node (lf 15906513037) (lf 7305793441184017317910) (lf 15906513037) (lf 15906513037)) (lf 3195149) (lf 963856089278496796))) (node (node (node (lf 1122313) (lf 105565196386356) (lf 1122313) (lf 1122313)) (node (lf 516139) (lf 1130511271360757822) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 1044939578563608618) (lf 1843297) (lf 1843297)) (lf 3539321)) (node (node (lf 99516339626131) (lf 105560230330426) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998272919437464) (lf 8781397851398063046664) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 15638257865) (lf 123154631229530)) (node (node (lf 846764701413228684) (lf 14362034262) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1876165) (lf 6493974571253223391252) (lf 1876165) (lf 1876165)) (lf 1126035161941164210) (lf 126454038577176)) (node (node (lf 15369347237) (lf 1130496974353940492) (lf 15369347237) (lf 15369347237)) (node (lf 16040845519) (lf 7305703371390492999706) (lf 16040845519) (lf 16040845519)) (lf 3195163) (lf 1116978477548781596))) (node (node (node (lf 10537279629) (lf 12080463924) (lf 10537279629) (lf 10537279629)) (node (lf 16174817457) (lf 5682227753418909384712) (lf 16174817457) (lf 16174817457)) (node (lf 6778806307) (lf 1044943977952362558) (lf 6778806307) (lf 6778806307)) (lf 1026904287253135384)) (node (node (lf 1252047979033067543) (lf 123152416636986) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 105565935550622) (lf 7674737322161552801800) (lf 105565935550622) (lf 105565935550622)) (lf 15906676909) (lf 702645108646051864)) (node (node (lf 53328528777241) (lf 15301640282) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466157489772093574) (lf 7305703368091958116372) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 3080313) (lf 8412526031313100505116)) (node (node (lf 1035927981061849222) (lf 1130534358420930582) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470404365078690807826) (lf 1044926383752790048) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3522869) (lf 1026915279751823404)))) (node (node (node (node (lf 1335443) (lf 8486511174787770613804) (lf 1335443) (lf 1335443)) (node (lf 94569476931722) (lf 1130507971080994852) (lf 94569476931722) (lf 94569476931722)) (node (lf 2040023) (lf 7305658340891777351716) (lf 2040023) (lf 2040023)) (lf 3178833)) (node (node (lf 10805715081) (lf 109963377180726) (lf 10805715081) (lf 10805715081)) (node (lf 12148170917) (lf 1044917586049024008) (lf 12148170917) (lf 12148170917)) (lf 1062977070777794724) (lf 1035922481355735084)) (node (node (lf 1253525) (lf 105560230543424) (lf 1253525) (lf 1253525)) (node (lf 17248559265) (lf 7305604284502109274124) (lf 17248559265) (lf 17248559265)) (lf 141303419363537) (lf 8412535036313332006936)) (node (node (lf 1335331) (lf 1080989262411546724) (lf 1335331) (lf 1335331)) (node (lf 8560226109437932765320) (lf 7305631311597431685142) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3326211) (lf 85769020981276))) (node (node (node (lf 13221568645) (lf 8486322028001467220020) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 1130514568553513002) (lf 103915460010125) (lf 103915460010125)) (node (lf 745501) (lf 7674728331454972461094) (lf 745501) (lf 745501)) (lf 3408241)) (node (node (lf 14161191059) (lf 8855464076158700388406) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 7674584199774221926408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076870068535266394310) (lf 1008911878707740736)) (node (node (lf 15944730714125) (lf 136352327729216) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1044957168736649228) (lf 15235375299) (lf 15235375299)) (lf 679987) (lf 1008889885857890328)) (node (node (lf 55528894275619) (lf 1130496974085505032) (lf 55528894275619) (lf 55528894275619)) (node (lf 129756332376204) (lf 8781532967083465801750) (lf 129756332376204) (lf 129756332376204)) (lf 3195157) (lf 10469720092))) (node (node (node (lf 145140366901257) (lf 109963242962996) (lf 145140366901257) (lf 145140366901257)) (node (lf 909375) (lf 1130525565012131902) (lf 909375) (lf 909375)) (node (lf 15101321425) (lf 7305766433879904206896) (lf 15101321425) (lf 15101321425)) (lf 3383707)) (node (node (lf 10537345173) (lf 13422362682) (lf 10537345173) (lf 10537345173)) (node (lf 1414164371814629402) (lf 7010555456314998652936) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15638241481) (lf 15033524320)) (node (node (lf 10805829783) (lf 1026938369899003990) (lf 10805829783) (lf 10805829783)) (node (lf 47833655337027) (lf 8191075026037589147668) (lf 47833655337027) (lf 47833655337027)) (lf 7986798679) (lf 136349643374616)) (node (node (lf 99517413499013) (lf 1130493676355878932) (lf 99517413499013) (lf 99517413499013)) (node (lf 1513271053890756680) (lf 8191246166121964421146) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3244321) (lf 7084360466799689891884))) (node (node (node (lf 11611119757) (lf 900819985864540214) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 6272523563778688778248) (lf 1466419) (lf 1466419)) (node (lf 15369789603) (lf 8191246189211708604484) (lf 15369789603) (lf 15369789603)) (lf 1116976279532273688)) (node (node (lf 6715326495144419672198) (lf 1080989262411497530) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819284126) (lf 8191291192222633558024) (lf 12819284126) (lf 12819284126)) (lf 7584211047) (lf 702645111867277336)) (node (node (lf 1297089471455658008) (lf 868442) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 40136939708425) (lf 8781442893991406600212) (lf 40136939708425) (lf 40136939708425)) (lf 2056429) (lf 7084369465202851627036)) (node (node (lf 1368201) (lf 1130496975293464602) (lf 1368201) (lf 1368201)) (node (lf 14430134467) (lf 7305703374689027883040) (lf 14430134467) (lf 14430134467)) (lf 3359035) (lf 11543199788))))) (node (node (node (node (node (lf 1106053) (lf 105564659515436) (lf 1106053) (lf 1106053)) (node (lf 1450121) (lf 138004279803930) (lf 1450121) (lf 1450121)) (node (lf 1761367) (lf 1044939577892519968) (lf 1761367) (lf 1761367)) (lf 3440961)) (node (node (lf 1695889) (lf 7379562420672666271798) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 6124985639985762959368) (lf 12282405043) (lf 12282405043)) (node (lf 55531981545509) (lf 8781587035567761784900) (lf 55531981545509) (lf 55531981545509)) (lf 963856091224653852)) (node (node (lf 18143619768341) (lf 868410) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 1071984263790706696) (lf 175926222913568) (lf 175926222913568)) (lf 16040902862) (lf 8412490000317058220056)) (node (node (lf 123705863938201) (lf 9150612004428334268512) (lf 123705863938201) (lf 123705863938201)) (node (lf 1477224663142137864) (lf 1044942875622146068) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 140754267504828) (lf 8412535038512355262492))) (node (node (node (lf 872488965) (lf 8855464070661142249516) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1130507971215212582) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843353) (lf 7674728330355460833316) (lf 1843353) (lf 1843353)) (lf 3318163)) (node (node (lf 14027202705) (lf 1008906378532306998) (lf 14027202705) (lf 14027202705)) (node (lf 846776247694688404) (lf 6272613635771236352008) (lf 846776247694688404) (lf 846776247694688404)) (lf 131407277777123) (lf 98965375369268)) (node (node (lf 1270046982634954770) (lf 8486511185782886891584) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 5033730115) (lf 6494001588452941152268) (lf 5033730115) (lf 5033730115)) (lf 132506789224625) (lf 83569997725720)) (node (node (lf 11476967587) (lf 136354877866086) (lf 11476967587) (lf 11476967587)) (node (lf 14027415749) (lf 7674593214670058078230) (lf 14027415749) (lf 14027415749)) (lf 3383707) (lf 8412580074508629049372))) (node (node (node (lf 13221666949) (lf 1008905279020417076) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 1130507971886301232) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 192420978090074) (lf 1044943976341749798) (lf 192420978090074) (lf 192420978090074)) (lf 3252619)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (node (lf 1499289) (lf 7010510420318724866056) (lf 1499289) (lf 1499289)) (lf 9076870067985174806694) (lf 1008916276754251848)) (node (node (lf 86322065875085) (lf 123158724870216) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495683) (lf 7674521155976508391444) (lf 13490495683) (lf 13490495683)) (lf 2023603) (lf 1008889886529028120)) (node (node (lf 11611185315) (lf 1130514566271811592) (lf 11611185315) (lf 11611185315)) (node (lf 14966989007) (lf 1044957169407737878) (lf 14966989007) (lf 14966989007)) (lf 3227927) (lf 123155772080156))) (node (node (node (lf 1400971) (lf 12080332852) (lf 1400971) (lf 1400971)) (node (lf 1369155863667154988) (lf 1130525565549002822) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15101206689) (lf 1044942877501194288) (lf 15101206689) (lf 15101206689)) (lf 83571943882776)) (node (node (lf 12147925125) (lf 123151745499194) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 8191147077034557440008) (lf 12685058221) (lf 12685058221)) (lf 1630363545429098570) (lf 1106026)) (node (node (lf 14966579355) (lf 126458199326806) (lf 14966579355) (lf 14966579355)) (node (lf 1468229559387742274) (lf 7231871355800711905300) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 16577781943) (lf 8264916049926136627228)) (node (node (lf 3691307043) (lf 1130488178931875862) (lf 3691307043) (lf 3691307043)) (node (lf 15101206673) (lf 7674584212968361459744) (lf 15101206673) (lf 15101206673)) (lf 3440941) (lf 7084369473998944649260)))) (node (node (node (node (lf 1138823) (lf 8412679162496524402732) (lf 1138823) (lf 1138823)) (node (lf 1044931881714614408) (lf 1130496975696117792) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12618104422856248672278) (lf 1044942876427452448) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211591)) (node (node (lf 1695879) (lf 8486367065097252634678) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 7674512142180183867400) (lf 12282388627) (lf 12282388627)) (node (lf 195719848296484) (lf 8191291226307494019142) (lf 195719848296484) (lf 195719848296484)) (lf 1035913685262712860)) (node (node (lf 1261025489527685140) (lf 900825485704495168) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17248559295) (lf 8191020978444014092300) (lf 17248559295) (lf 17248559295)) (lf 202317723713584) (lf 810731499703140376)) (node (node (lf 123708011454609) (lf 15033253984) (lf 123708011454609) (lf 123708011454609)) (node (lf 114912455614601) (lf 8191291198819703324692) (lf 114912455614601) (lf 114912455614601)) (lf 17248821441) (lf 100066027552796))) (node (node (node (lf 1409392645) (lf 131952938975276) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 1130517866820010022) (lf 97318390292621) (lf 97318390292621)) (node (lf 1117015867253129368) (lf 1044949473765752868) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3391845)) (node (node (lf 1812127763) (lf 12214550582) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 7674566185375712411656) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407277777063) (lf 1080962875676033076)) (node (node (lf 86871888846986) (lf 1026926275271098432) (lf 86871888846986) (lf 86871888846986)) (node (lf 13624713411) (lf 7231916387398939181068) (lf 13624713411) (lf 13624713411)) (lf 8892402629997261095088) (lf 864774698452910104)) (node (node (lf 12013854883) (lf 1130480481410842632) (lf 12013854883) (lf 12013854883)) (node (lf 15906463885) (lf 7231979443291280621590) (lf 15906463885) (lf 15906463885)) (lf 3260681) (lf 105563585773596))) (node (node (node (lf 1237127) (lf 7379562419573154644020) (lf 1237127) (lf 1237127)) (node (lf 516145) (lf 1130525564072607792) (lf 516145) (lf 516145)) (node (lf 123160269275294) (lf 1071984265803972646) (lf 123160269275294) (lf 123160269275294)) (lf 3449251)) (node (node (lf 29139004497941) (lf 900825483422728250) (lf 29139004497941) (lf 29139004497941)) (node (lf 2039989) (lf 7674593206973476683784) (lf 2039989) (lf 2039989)) (lf 15638257893) (lf 1026938371845161046)) (node (node (lf 103914386137229) (lf 125357748158536) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646789) (lf 8191048004439824875540) (lf 1646789) (lf 1646789)) (lf 1859795) (lf 8855464059666025971736)) (node (node (lf 125906229436579) (lf 1130488178260787212) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040714443) (lf 7305649328194964455450) (lf 16040714443) (lf 16040714443)) (lf 3424537) (lf 1035913683316555804))) (node (node (node (lf 147336437276676) (lf 8486529193584326639668) (lf 147336437276676) (lf 147336437276676)) (node (lf 106114751766673) (lf 138004280246352) (lf 106114751766673) (lf 106114751766673)) (node (lf 6913040483) (lf 8781541988576371720240) (lf 6913040483) (lf 6913040483)) (lf 83571944144920)) (node (node (lf 47832446984211) (lf 131948912263226) (lf 47832446984211) (lf 47832446984211)) (node (lf 35738356244535) (lf 8191237149027105013768) (lf 35738356244535) (lf 35738356244535)) (lf 1974509) (lf 16644137080)) (node (node (lf 8191210140627843104918) (lf 1117015860944044122) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7896134315035445444742) (lf 8781397857995132813332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 25233924214) (lf 6715425576528734748700)) (node (node (lf 15503515811) (lf 1130500273559961622) (lf 15503515811) (lf 15503515811)) (node (lf 1728595) (lf 7305658338692754096160) (lf 1728595) (lf 1728595)) (lf 3424565) (lf 8486322023603420708908)))) (node (node (node (node (lf 1204363) (lf 1080958476085837868) (lf 1204363) (lf 1204363)) (node (lf 7181131819) (lf 1130494776941264932) (lf 7181131819) (lf 7181131819)) (node (lf 9076798001593970114710) (lf 1044949473497317408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162443)) (node (node (lf 10805715085) (lf 900819987072614454) (lf 10805715085) (lf 10805715085)) (node (lf 169328347856932) (lf 6272568599774962565128) (lf 169328347856932) (lf 169328347856932)) (lf 1062977070778040484) (lf 963864887317676076)) (node (node (lf 10268893333) (lf 8855401031261475225664) (lf 10268893333) (lf 10268893333)) (node (lf 106115557105825) (lf 1044917586317459468) (lf 106115557105825) (lf 106115557105825)) (lf 141303419363561) (lf 819738698957897752)) (node (node (lf 8265006124671624773776) (lf 1035953265735155812) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490495625) (lf 7305604289999667413014) (lf 13490495625) (lf 13490495625)) (lf 3195139) (lf 1008892084880883740))) (node (node (node (lf 4630814725) (lf 819754094268170292) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1130500274902138922) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107521051) (lf 7305766428382346068006) (lf 6107521051) (lf 6107521051)) (lf 3391851)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (node (lf 12819292311) (lf 6272631650169745866760) (lf 12819292311) (lf 12819292311)) (lf 135805726941383) (lf 1080963975187660854)) (node (node (lf 18143888236565) (lf 126456722931776) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 1044939576550342668) (lf 14161600707) (lf 14161600707)) (lf 974947) (lf 8486403077401597247512)) (node (node (lf 8338730055520019054755) (lf 1130491476527284232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906414733) (lf 7674728322658879438870) (lf 15906414733) (lf 15906414733)) (lf 3244301) (lf 117658213859356))) (node (node (node (lf 145137145552900) (lf 8412616116499787612212) (lf 145137145552900) (lf 145137145552900)) (node (lf 909355) (lf 1130512370872401982) (lf 909355) (lf 909355)) (node (lf 53332689952801) (lf 1044942877098541098) (lf 53332689952801) (lf 53332689952801)) (lf 3187075)) (node (node (lf 10537312403) (lf 12885426234) (lf 10537312403) (lf 10537312403)) (node (lf 34638576115755) (lf 6494019600652427411464) (lf 34638576115755) (lf 34638576115755)) (lf 136905372803301) (lf 1106010)) (node (node (lf 846763051944411276) (lf 1008923971389489238) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613957) (lf 7010483405318030360596) (lf 1613957) (lf 1613957)) (lf 8121147495) (lf 10201415704)) (node (node (lf 12148056197) (lf 1130500272888872972) (lf 12148056197) (lf 12148056197)) (node (lf 1712209) (lf 1044931880908357658) (lf 1712209) (lf 1712209)) (lf 3244315) (lf 10469851164))) (node (node (node (lf 11611021453) (lf 131953475846196) (lf 11611021453) (lf 11611021453)) (node (lf 16174686353) (lf 5903588682303826657288) (lf 16174686353) (lf 16174686353)) (node (lf 7181492323) (lf 1044946176975650878) (lf 7181492323) (lf 7181492323)) (lf 1035911486239457304)) (node (node (lf 1252047979033059346) (lf 15033172026) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12886466742) (lf 8191246156226359771144) (lf 12886466742) (lf 12886466742)) (lf 1941677) (lf 8264843990133075312664)) (node (node (lf 53330676293661) (lf 15435874394) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466157489704943750) (lf 7453277320681902964756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2105593) (lf 8486313007608072929308)) (node (node (lf 11879637157) (lf 1130491477735243802) (lf 11879637157) (lf 11879637157)) (node (lf 1761491) (lf 6494019613846566944800) (lf 1761491) (lf 1761491)) (lf 3359031) (lf 1035922479140782124)))) (node (node (node (node (lf 1597587) (lf 1008900881645305900) (lf 1597587) (lf 1597587)) (node (lf 11476942986) (lf 138004279885860) (lf 11476942986) (lf 11476942986)) (node (lf 1761433) (lf 7305676355290286866468) (lf 1761433) (lf 1761433)) (lf 3342675)) (node (node (lf 11879456905) (lf 8412679167994082541622) (lf 11879456905) (lf 11879456905)) (node (lf 12148170901) (lf 5903651732698609958920) (lf 12148170901) (lf 12148170901)) (lf 1892455) (lf 94567328989228)) (node (node (lf 10805780617) (lf 1080969471202115648) (lf 10805780617) (lf 10805780617)) (node (lf 141300197630113) (lf 6125039685380314759180) (lf 141300197630113) (lf 141300197630113)) (lf 132507191877809) (lf 8486322012608304431128)) (node (node (lf 2617548835) (lf 15301689444) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 8191075027137100775446) (lf 1663051) (lf 1663051)) (lf 3449251) (lf 1080949679992553500))) (node (node (node (lf 10000375941) (lf 8855256909476329340980) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1130517867088445482) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 794653) (lf 8191237165519779430438) (lf 794653) (lf 794653)) (lf 3457393)) (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (node (lf 1499317) (lf 1044925282630533128) (lf 1499317) (lf 1499317)) (lf 9076870068535266394278) (lf 1026926277485690944)) (node (node (lf 18143888187405) (lf 8265105225299742343240) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 6124994653782087483412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1666396739890462770) (lf 1080947480969560088)) (node (node (lf 29140078338053) (lf 1130500272620437512) (lf 29140078338053) (lf 29140078338053)) (node (lf 129755929673868) (lf 7674737329858134196246) (lf 129755929673868) (lf 129755929673868)) (lf 3227925) (lf 8412724189696705167388))) (node (node (node (lf 13490004101) (lf 8486466143189543338036) (lf 13490004101) (lf 13490004101)) (node (lf 1450033) (lf 138004280098878) (lf 1450033) (lf 1450033)) (node (lf 17248821471) (lf 1044939578966261808) (lf 17248821471) (lf 17248821471)) (lf 702645113813434392)) (node (node (lf 10268876933) (lf 1008923970718318650) (lf 10268876933) (lf 10268876933)) (node (lf 1414162721943142426) (lf 7231916385199915925512) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16712081641) (lf 1080989263955099748)) (node (node (lf 12819112095) (lf 8855464093750886432854) (lf 12819112095) (lf 12819112095)) (node (lf 56630687899719) (lf 1044923084412551188) (lf 56630687899719) (lf 56630687899719)) (lf 7986798647) (lf 6641602571436743295004)) (node (node (lf 125906229502117) (lf 1130494775867523092) (lf 125906229502117) (lf 125906229502117)) (node (lf 15101206735) (lf 1044943975536443418) (lf 15101206735) (lf 15101206735)) (lf 3277089) (lf 7379508371979579588652))) (node (node (node (lf 6346382602072256233604) (lf 100061598400566) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 6493884492663606050824) (lf 3691421747) (lf 3691421747)) (node (lf 15504007363) (lf 1044943978355015748) (lf 15504007363) (lf 15504007363)) (lf 10201653272)) (node (node (lf 7895918115861830975622) (lf 15301640250) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581121) (lf 1044949471886704648) (lf 1581121) (lf 1581121)) (lf 7449960551) (lf 9150287705672744402968)) (node (node (lf 1297089473536073752) (lf 16107044954) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 44535120453641) (lf 1044939577087213588) (lf 44535120453641) (lf 44535120453641)) (lf 2056381) (lf 7379517370382741323804)) (node (node (lf 1908903) (lf 1130500273828397082) (lf 1908903) (lf 1908903)) (node (lf 1728709) (lf 7453277327278972731424) (lf 1728709) (lf 1728709)) (lf 3391803) (lf 8265006130714777223212))))))
set_option maxRecDepth 524288 in
private def p20414 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26411b8d22999319343034a0b8a3e14122feccc90bf91936327864c8d3f280466f89f084270a0414c41458426282c6a3869f1a9a0514523824b1472343c671c24d144d287e10f8a38828b337c2bf857b0afa287c671882d1a9e0c84165815b028a0924483887511920a046aa4ce38d3e15fc2a685410afa0af468781f9048220b250fc69f0afe15342a0857d105a338c50f82bc99c70bfc67189069aa3093c4ff4d4f99c6235234fc57f0afa019c03182450d3d35366a38a0b13fe093c5004d479416351c4ff8d4d049a27ea6a6cd3719fe018c2bf857d143f343c0fc82409417084c50f8d471415287e50589070a9a150466f81fb057a287c67182691059338e46482ef1275287e1048a5e8c07180c2fe4a0b8412281a109c213120d27de0dc8d5293cf333c14b49dd8c8e16b402b49d187ca14c216bc5090a05084e109822119ca16546968cf319c605944fb89e713fa35344da810b0ead084e16b8a010442084a4e7c281052d084e374821314711ba6032821a8dcf059417e42d784420b5c373828505de1ba449d89cf043627f24e7c6e90442337c6aa82cb10ea086c2a4857d13da286415581c11446267c0ff84968dcf0b5c17686e719be353a373c22119ca27f216bc2d70dce0bb42a4857d1192353c4e789f9044627fc10482bf10ea125c0e0899e939f15ec2be820504020b0c16389ff127608941328301139e26a44fb80970a6a05741f281988dcf0b5c17682210afe15242bd857d05520bbc373893b13a207e4102820105960b444fd89ff06420aac11289e7139e057407e8041003a336c0f149d18a9215f44fc82cb044621d44ff81c1133e082424b42d785ae0bb42bf85490af615f46a882ef12763554165887513a2056c1908209092e267c0e08a1e93a30b443ab82cb10ea337c032857f0a9215ec2be8133017227441908209092e267c0e089dd141527461088319028a27444eb8227143535560dc82d3059626ac43a8d53852e17d430586551939354666f82ed1a9f15342a485410afa232415e82c9057e07e40ff81f1135621d424b89a50aae267c0e0846f19453536103820313fe088c4fc4cdf82c6337a6a4c0651a91352e0328027005227644f28d498172051c0984d4782ca165266ec09719b935161e485190a09169e14082dd0b4e17f2226c44d1369350e2a485410a0e141426984c29a830f240494d3f849634f61268a229a6f339412f8d1b0b2a0244283850509a6092c5214d21812a34824f4c0b919dd27764ee810713d10b1617e82c505f1275612f8d1a93a334dc4e889d49a77042c02b4d39804e01ba69bc229044a286269ac5dd0c8e16b2698c0a9015e34c268dc1f704a2346a699c65d0bf934c667789fa9a5f024417e4d2d85a20b1c17b4d2b852e34a6667857093a3088c4e84d278052015a692c6590b69348e020807e9a43018c01c807e99c705a46714d1f89420ca41b34d1d865210241b34d1b83ee33d468cc25b1449345e00e821e9a2b0294233819899eb07dc12b8cf519fe3394678400180ae00040784d138c8e171a688c34b09293376031814b19b9343632b85c299eb018c68781f704ae33c60ff8a4283ef15fc2be8cf103ee018c67a8d051a1a0904687c1ad043d34366818d049a17127c1b34d038616340a682ca351a0a294c67881f7045e094c5224d098552341e18582f69a0b093451a4cf583ee33c4118823719ea2912681c2b505ed340615a82fc94d704840c84145828a04ba2cac2fd05860be20fbc1f7011229aa0fbccf119fe15fc2be8595148a091c12981f7146929ae6788cff13b70c2c17c459593b633c467f8311142a0884116821f14420074010803119de282409c806d0b6616542e98d0105f202440b68169074a29c44fa8a6b015e10e40944d0199e20c2c67fc57f0afa091467ec24919f3019c67c4cfb849233e60d3821e99ef195c306431182be0c4417c412f80ca04ba67ac24b14a533c66728a4519e2294c18582f7056a094c51a4cf382be0c3417c4cf199ca092c5224cef82ca17ea676c0b701f933ae02b8ce98b86195c2d44ce78cb216f2672c0670435338e15b82fc995f01a46574ce1831a11aa31bc65b0c6d337e03280bf0265337601f807e8c7f021417e45a18b4218fa66dc355092933661eb83b88bf7019409945a58a0e024417c41b18b4a17ea0d7c1af0362155266bc075078133562ab856e998333042fe4cd3850233462b98299199f192c2f6c65b0bd9167e326859f0c0e0c0a310c6210b4f169c3248572999b032c14c46038b4e180a665c179060933262d386030609331e30185f78cba17da662c0dd02a5330e13f82988ba303b415745a38b461742660c65d0c9132fe32e86208bdf193c2f7427984f2024a65ec01d003e120a207c56101da103a65dc549194932e62798355077132de326864f0c5532d603483cb066a0e92659c2e30b0d06ae25484b10aa906a60d481ab0aa932c602983cb06dd32be1e683a48c4b0f54049411f813a013408f839700c1066e32b8624832b066c0428194995b118c1e383ec8c3b183432b861c889b271c21c89ca88931134048844887270134050839300c132ae1e2838f06dd32a61758586994f152c652c2e50b0d328e2b8848b1943192c317c65b0c5d327e27b8586993b156c2b94c9b87f20fec0114c9984ca144a16dc28505de0b6a64bc1ad03e9) (ReplayFast.packedGroup 6 0x15342a0854b13f628346798161057a289c518805d024e10e45168cb5074a28ac20b80210812087c51182d911c9049e45782ef11e101760008a0d02c228c46798a27015227ec048808900ba28d428281271446087c10d8021074a28b421c892304e23572093c001141a33cc685405d80022834679800384ba289a000c05d024e3424093800300ba00040b68a311a6202a44fd810b0122353c69185c30272195c4e985d9045e05fc511845704ae28bc5058a34824f01740b680030002024468d85070a0a28cc518817101d615042bd854b1a8a12b42688a2f08d628ac20b845708120dfc49f40018002049c12682531435049e000810b015200942d485ad0cae191c2e185dd02fe049c12689fe824f05b405780f3024e05ee1268a4e824f1114696874080033424000405d8006042c054805d024e09340bd8a01148e02bc6a78d230b8604d409c865703ea27642d48059046e00ac50e417b84b2049e0b880eb015205bc513812713a6357c0f2405d82e203ac054816f00060174513812713a6357c0f580a913f6289c51182d90afe15ec19088d6824f02a44fd80030216022409c817b024e177c16c863b144616e410d8221004e01b20f5c22f03cb09545114127815e07ac093405d82e202a42bf857b055607940aa805d064208bc1298a3883cb0aac22480eb03ea12e2001c0eb05fe000c15482f703ca0aac02e81f5089212e625c80270056276450e8237049a341a25cc0a9140202bc0858091011a022402c85a90cae164c2e1800501e60c8c20383a514b20c9c1948a5514ae0e2c1b74449811206740d28a1e83eb05c407580a902de12e452d844914aa0df452b841503e912e61bf84b90b8f105452b444981522804057817101d605bc085844901e6170c32b85b30b8e0ecc69c89d88b8f04e41d989d88893101c0fac45d0891017605482a905ee0aac50080af02e203ac0b7810b026a07d40be85dd0c8e16b42e3805d01e6101c22484b90b93117452d44b986f20244046837f0702295c52a832d06dd07d62bf81710152055415482f70556280405780eb02de042c22a8449080e03cc2e186570b52017420a8a5706fa0dfc52a83b314b50176085805c83d7175c2ea86470cb2171c2ed80f302fa101c22a844883cb0bfc00182a905ee042c0b880a90afe289c1778729198a02a44fd87a1026e04744ef4003821602a40f2800113f6353c2e186570b52000c50b80258056015a001c0850112015c012802713a608dc03f8a25046234fa000c0a9049a000c4ff800113f208b412989fc8003042c0548091033e000412d8627141217940f54003849a07d40858d4f0b86195c2d4800313ae009c02b40038216353c2e4863b0bc6170c32b85a90122094c02b825b000600ac25c81eb83d6127c28344b9948a08b451041e583ca15fc0b880a902aa07d608581f51a9e170c32b85a90b9218ec2f1810b0122015c126825304b6000c0158a1b03d608bc24f8507148907d6054824d04a627fc11789fc83cb15fc0b880a902aa04d408589fb015e353c2e185c70cae191c2d485d7024e04a40f28a2d196a0eac1d68a2b145e28a41bf802d00b1079621c8a3102da0bc451340a9811215342a08cdf02ca059c0ad81e50b9607d425c82bd144e28c45068a191a76288c374821f04420074098813511be0c044578a25015208bc31d89d30b7201b246fc10b143205ec69185df1ab218ec4ef85b91a9201b44e944b99ab635542e5815b02ce059466f88df1472355450780910a8215ec2a5825d049e291451b85070a0a147c25c846b147e105c51d84570812256246fc16511be284e12a824b148d237e6ad85cb024605140ad816702ca337c04885410af6152c12a8257042e284c53085070a0a147c25c846b14b6105c52b84570812237a6adcd5502ce05946ad8a5c83eb07940b3816503ea28c452e8d551ab7095452045b58972141a0fac5cb03ca056c0b2808903ea289c506810b143234ec51186e9043e088400e8131026a356c32c85b500da274c6afc22f1abb093c5124d5b8bb60bcc0bd4d3b83ca0594685c255144d2866013802913a635244ef41f58b96056c0b281f50c1a195c2d48a190056342c69d8a129a17286401581f50c1a195c2d48d550b96056c12a8d3b141d33c612e8a44943305940fc8a1904aa287250ccd5503f228620fac5cb02ca0aa46ad81f51aaa095467841f5812202340448a59196a0e9452b80210646102468581f49ab73554091814502ca356c272825d1471356e6aa85cb02ca02446ad85071aaa127c68e84b914ae095451d4d5b94c2095452245cb83ca059466f89eb13e2355412a89ec8b630244257850683cb059466f8d5d04b20792000c5b10b9600020f2cd5b19be05942a6854103ca0af40ad81671a96284c52e810b00ae16bc31d88af0153177c2e48089021603c407a80a9088a04c409a817c9ab7356c66f81651abb09644f84d5b82b6059404482ab1a96284c08580570b5619642da824d04a6291c51c86e9045e087c11089d9003a01b409a81309a0f291c15589ee9437286c67c8a36856f0adc683422d834e08b2308c6010c2108be031822f0435356605680ab13f6337c4f54d57946e0b645234d5580ce343a6a9ccc9060d08b6033822d0439353e05780f09a9b059417c4d478bf602e40ac45ff8cb617fa691c17b01e2344c2ee423780c6)) (q (ReplayFast.packedGroup 6 0x15342a085d500a609e408b82bd19be067213bc57d06c509ce00082770bc509560fd808b000209cc099801d043e095412c8a2284e7016c0cec25913f5049e0fa805b000215fc0938a0114b601940978133002202e40bd805b0d3e28040328001026602e44f281091a9605141e783d507a6296452e827314ad05ee0bd8092824f09540fa805b000215fc0ce8d55147e27f4032812f026602e409385e302f702640518158824f016c4fe8cdf13da01940008133017227840848029028a0f3c1ea83d302f629040938273874201661bf840900b20d840fbccf70b5107d61e48a0a833b00040ce85d50a0e141402984ad04e6290a0cec08b04b20672093c05b0002280c0938a3a833b016c00089fb024e288a0bdc05b0002281451e81279a2e04ca08bc127124502a665a84c680b70f7402d81f703ea0f1a02dc3dd03ee291c05481f700b629341e485050a32294202dc1f700b6346c02d82d900b6000a054c25d14a5016e02d800101520bf415a81f7022e00040bd8d3f049a1124515417b87a612e208bc00114920f4c22485b5022e28da054c05b03ee02a40fa805b0152338c02d824f015307dc054800114920f4c224819c80b70f5c0fb80a90a9215042bd857d06b6016c29882d719ea3414263817b0866289216bc05b05ae0b666aa82d885af000c02dc05b06fe0f5c0fb80a90af615f428285070a6a13444a242678af615f42eb419d9aae23c20bdc50b12fd016e02d80011a0207dc509805b1aaa0d9202dc1f700b6000c2f28d0480b70f540fb805b02f628c202dc1f700b6084469f811784a6289202dc001078e0be417f83cf01160dfc0fb8509043e086c00e819d034e088408b824d145a285c015805b0b5216b432b86470c1a17a42d88267093e0b5a08bc08f03ee00045258a1b065200ac02d85a90cae18342c98361000a101c20480ad13de278c08b80fe8a1334f451b43c783ee0f1c5138437849a291a1e3c1f70b950d960fb816982d228da1b1c06300d20ef20fbc1fb0002276c0fb836514b60d8c505800286cb07dc1b180030a0a147c12c8a2e86c7000c0fb83c9041229ba0fbc1f706c6000c1e3850486c707dc00185050a360964519427380ce086c139809283ef07dc1b18a5707a6000a1b1c1f700060f4c12c8a2a83ef0d6c0fb85d5000507de1ad80a90a9215041b18a2706ca07dc2638433894225da1b2c0a9079e296419483650b62127c28183c78a36297a1b2c60f0cb218641d1436380060f3c1eb857d04aa0964511822f077902a6054836506c600041e3844f08a6117420a8a6487bb00042ca40a9886e0f1c1b1800108a60d9405483dd03ee355420a825714750f761eb80010af615f42da85050a0e295c25782f9061614d2054c001015210cc4ed8d1a81530f5c1b283c706c615ec2be83dd0a0a141c29a84ad015212e61268a2a88670d941b18001078e114c21b85c687bb0004219436586c600041e3844f086e0f741b284b90a1233d42e4450986c60004227857b0afa141428384af08ba14d225cc3dd086e189c1b283dd06b60f1c2a485410a0a141c2618519145e0934526436587ba0d8c00083c7089e11542298407086e0dfc25c8d5506ca07dc67a8257147112e61ee836300020f1c227845508a6101c21b862706fe0d921eec1fb07b90d9628285070a12127c1b243a580d20e921eec3c7086e0d6c2ea84b903ed0d961b2861d07b912e612d84b8878f10dc1b183d503ee095c1b183d5086e0f1c3228d5519ea28e2322c36307aa0f1c21b862783ee17961288d18878f10dc1e38d551a0628e21e3c43706c60f540fb83cd078e189c2f2822f04b6288a313c57d00d60ef22f2c43706c60f540fb825b13a5178e02880928bab15242a085d48baf175c282443784aa10da2ebc507095e14d22eac5050a0e146c261443784ba0d8c21b8a4500ce343c1768002886f0f5421b8d550a0e12bc5214437800210dc2e5c24f04b22892224c57b0afa141428384ad089214d221bc3d50867114c2a485410a0a141c28d841509850d8e1b18433086e095c538443786c610cc538843700d22904687825b146112e600089db144d07de0fb8a6087b7009c0384363800210cc21b8069196a0f3c1d28a6706460cbc531837d06c629b403483cf074a005425c850486c714142838509093e0f6c30e8362886f10cc21b8a688b630ca41b1c37f06c51126033821f0026112225cc069097111262bf857d00ce086c10f8093034e112225cc3e90125112604d824888730f242a4854100ce343c28285070a32130a16cc2371472095c53040eb821603ca000c00103f603aa11bc25519e103ae0758a5103fe00020facd5503e903ae0008d5501d633d40faca1302d3093c51c40eb800216c412580011aaa290a054ca51095a2922000c091015214140008169011207d412c824d04a628e40758a4683eb02440548505000205a40448a2704aa093c5118a2501d709b410d40a9800205a4001c0a904b6000a054ca3504b22982000c00113d602a412d89f4815300040448091015227b44f5821b0a0a093413689ee8153000412989ea80bb08244f940018152017400080ea83d7039420241e58cb6191429f40eb81220224126825304b6291c51c8a6101d6086a000c05d00020244679824d04a6096c5088a0f142a3394075c26d0a0902a612c805d800203ac05480910112) (q (ReplayFast.packedGroup 6 0x23c22889ea93f7013c0268a9c93f3013455846e589de1b924fac05313ea0dfc1c08b8093eb014c0268a8d06f62a2a4f5c053009a324c1bf8b0293c713d42c346bb8ce20f6433d4577811e023435d86c7020a023404189e30d8e10a44fa85770af201341bb89eb15fa27b42c349f58af2041402689ef160627ae4f5810b183127be046808303320b940c949ed811e020c27783ec93d7013c5e349e58212042c5ae49e385a60662363c42d0cfd1aee20e84508c4f0bac313466b8d8e19ac0bc86ba93c3042c0868b4693bf19dc335835f0cd9276e029805113b311e426149bd811e020c4de40f599d203d204accc7060900e601c809500c10dc61e9837081ef02bc07b49d787fa14ce19e85548a5f14bc2c0853293a705e40c5c18b0ae9063e0c783e708d527361cf84e69397192c317848893930fdc2b48554938f11c424444cd88f21332311c6230531271614580d9054d270e27d847709cd18ce17584f700fa09122ccc4710916166431949c180c6019c27a81df048d26fe0e8823e899b133424a49bd8a320fb24ddc1d9092d26e632585ed042526c627789b08be3146c2f849b784fe033c14c49b580c601940ab497785ca018c03289768bdf17bc4e749b38c9617b44e749b180d2018c1f283bc935f11c42454977831a05522e8c5610ba1129e25385548a6f0b9c29b453989e2091229bc1d1048d0abe29b82ae8363156c0d845378a6e2d5c09e8b20855f14e45e541b1855e15cc0d88654927f0fb41de45bd8ab60a1414c85bd055d2396031806502a914e65a6813f163514de09b8139161906d629b8539081906ce0d981b50aa9237e0cf84328dd30594096469f88e2328a32ec48f0cb732842b846598b42194232bc18b1939193e23784771175191e126825116dd0cce19985b68c8b27742db464389e61252320cceb01e518ee1028afe8c7310dc2d5463580ae16ac69283da8c6301240114325864e0c94635462d89e6126a312c3cb0c4918a65a484151689181e2f786068c4f01f40ac4625866a0dc22ccc599052d188e29d84888c3f0d54202461d8ad2105a30cc58b0b0d0b8617085868c2f0d5424d46158c9615ca309c58d0b0d183607184048c1711f423d80228c13060c235418b99920c120c1c18b0306024a300c0e5054d17d614082de8bd315bc2f2c64d0c71178e23884ea87170cb41c5836e8bc313dc1df45df810e1412062c0c50259176e15580f08baf17142eacd2500e102f603e81548177007c05d80bd006212ce25984b70aa9174e2418554847708ec277827a86730ce419b8554863f04840cc4317863e0c5c2c345b5878a0dc2231c46303310c4e18985868a53009c2da45238a52148c2c345cf82da18922e5c17d00de34942ed45c99a6a05f22e3c19d025116d62da80568b870f141b744af8a4a14842c3430f861e161a02dc0d100b612ba121c15f05f108fe1218585047d17061f185348b5b053403f43338b5a0342198c333066215522dfc05719d2353a2dec5f70bd516d62d58d2500dd169e2ad85a6889b000422645b18c9e173a224c647089116b632385be8867195c219459d8cae185a2cdc60b0c11166630585f48b2f18b430a45938c8218d229fc6410c25146e32086308973197425c43f58c020fd2285c6010c51142631d85de886f196421b44d18cb2178225cc6430a7d1106311844087eb187c1fa40058b3a0012257c59b000911262cc8004886f165c00244338b2600121eec05319550f1e0528cac843f019c10f421d80ce08721b8c05306e103f602780fc8207013c0814061809a018203fc06300fd0406027810081ff013c07f412d80ca04b2098c06502610dce029837286eb014c1ba436f80a60dba001c39f00050e8619a8cb0823f00f408f439380a2325a1bbc00113950d9600089c886c300044e3435b80022712188c00113850c2e00089be85ff00044de42d9800226ea16bc00113710ade00089b684f300044d94277800226c2139c001135d099e00089b484ab00044e04237876a161a117c4f30b0d04560ae804f022a33b2116c0290437349c2d586590b7a0342105c58f196507d617384f7048105ee27b83b880db10ec0be403180a60dda001c117000600c202ec3e3077100c602e811706160be40b6831102f608b41178ce50442081c00089b5136e11344dc89af015e00c409c806d025216cc0cec6570ba505ee10380011376094c4de405d822e0adc02e4117822e05ec0fe820d0b96297a0bdc0011382093c4df411783f6000408b8207000209644dd416980022732099c03d0725049e033857f0afa33ec10d41179382082c52f405b8c761702000c3dd0001000e1858d4c80030004001811700b6289a08bc003000210da02dcd55024d0006000817b1aaa08da000c00300b6000408b816902f6014413385b5140601940978133012602e42bf819c82d3045c00180010afe05a4032812f0266004405c817b04ce024c0cec0a5013605620bdc0030b9505a608b805b02d2141c2578a0682d30d6c6a141178006000404581170266007410f8127942605a208bc05b1aa101662e186570b760342001c1fb0006016c000857f03ea045c5008a5b00ca04bc0998011017205ec02d869f140201940008133017227940848d4b079e0f541e98a5914ba295c1948058822f09540fa8277022e09cc282411784aa1414093805b0002) (ReplayFast.packedGroup 6 0x161c15180e905d61a442b4820f03c6276c283464d809a193402689bd040a2b02356c051009a2b4c1028ab48c9b081455e462b8aea19f22d8c45b0c5616c4089864d0aea047433e41198232184a30fc1b901620de4047808300a2013430f83ed0d5a1ae428f820e8d8b11e424b46bd80a201342018ac88d7301440268ad30d63096c58346ad86f2023c04180b10c3e0fb41bb8577137a149c08e84af054601440268011000e03a417584d909a61a4c2ba864b0bda1ab43588ad504a22b12358c04d0942093457546ad8d5a084c35c45978aea0e1c2cb86528c3f013402d868d15f902c602d837900a2187c3588403023a1af4058837d0d8a0ddc047808300a20044003801307da26f429384af054603a4175821d0d8e1b46621825118651b1e126825318a116fe0288c0b187a0c7c18c85be8d8b30f42ebc2090b7f093463140b18aee04742178407011e020c029805101621b1408e837700a616fc60884ef0c2516fe0158577023a10bc203837700a6013c008800713da149c257861305462e745fe80e9029e1a440a48b2305522f3411485d701ed02c601583770aee014c028804f0022001c36380b10a4e12bc15180e90d22052415480b3174a2f4408585be8167014c02780b3049a2eaa059c10b049a16fc5ea40b180a6013c5df810b0cfa00942ba85a909b2134c3248d0d0ce619dc075846f0aae02c405984b88d8f023c041805300a21b161f68c450d8708241268c6c8d7b0de4358805b0d7a0df4102808f0106014c0288c29183a0fb4293824d18451af630f837908061ac402d86bd040a1ac235ec08f010601446138c1b07da149c1268c208d6f134c1f646b18c3e016c358837900a632444f6808f01060fb40278bc306ee047430986bb18291ac630f805b06f20ddc0478083009e0df435886b7190a04741f689ed0c26303c35dc10b0cfd184e18f89ef0c251ade201861e8d63100c5dd461f8c3e1a345c944c58bda0a6a260c4c50a86130230fc05b06f20c041b3c367092701441268b6a863f0234041831e86cf08245bc4301811e020c1f689bd0a4e0c04028864716c90c0612d824d16f908b60a7807e80b7016c029804f045a1ac45e0422d86ce016c30f808f011a014c1168451171108b602d830109260484082808d00a6004405586b1182608b409a8137025a2f72199c13f06651ac61b386c28d5f1abc5e6813d16451abe09f8137163919e623889ca8c3f0474249c36706f215dc217436786020e0402d83d900a6013c1b381050926187c2018bb50c53042c604461f86ee15dc046808313de066418e822f0c3d124e1b3810506020e0402d83d906ee02340418053009e18a435789ef03320c7433c81091786124c5da467980b60c041b3804f0c521abc04681050106066418e89ef07020f641bb805313ea2e2c249c6790926161a314c10d021618a2357c053009e2e740848b588cf30ddc2bb808d010627bc0cc831d0c3f161c27786e50dd61b7c238844b939615d21b3c30106ce107c1c085770cfa15d4325862f0895145e1fb861e88970fdc20283550ce61224238867886cf15dc065811d0cfa15d432585ed087e197c07286630426199a180c05b009a014c3468af68557101c22841a389ee01f41e0405b87b2145c1b385770dd60dec1bf804f009a068c20f81210da2112c1aa82d1059a082416386bd0d5e1adc02d8a9904fe06c41808a9280b7145c1ec8577058e1adc16886bd06ba1bac2ba86550b36192c2f6837f00a2013402d8aa505560c12225c08f011a01342258aee80b704141ec86df05a20b3416386bd0d5e1adc0bb827f01de0a6414b8033037a016a0d1c36707b2145c1bd837f06f21aec2bb86b1034610ba358c051009e013454a86a18412093454c41a38aee1bac2ba86530b46192c31781a308b2044a34ec209093f093456f41a387ee101c06580ab080a0d5427186df091e122424f81a286cf15dc1ec85170dd615d4325862f06f60dfc1bb808d010601344f589fb15e2100c54883550dbe1a7435d810713f2066418e848906ce11c4372469d811e023420f84508a2f145c4f5868d811e0234227451786fe1a3428b808f011a0144026844f15a2096c582468d86f60dfc047808d009a1a342278aee8d33023400885fa8d1b0ddc3464695841214c2348c2a305ca037416a4377811e0234026844f06ed1a36277837b06fe15dc02680130b0e1a3417582e9043a082410284d309b21a4434985750c9618bc34c869515ae089c53f8459029a2aa234cc69d0d061a6234ac229044629f40a68459154d1a4e35086b103821b8a348c04d15721a4432585750dd91a46026801305d6087455b82e90bda1a4434989cf0d291a461128a79029a1164551468f8bda0a5a346c577087e1a442ba83550c961a3431784d30d1e1a0e23784888d0326e42ba43678b0e0234041804d0022001c170831505c60b9403f812d06ce18445428a7302722a0a308c61114ee04f454f4611827e04dc53a43678d221a0c340857506aa192c346862f0657070424741a383460cac01980050c220d9a361c08f011a1142199c33300dd15de2bc85768d7b1af41ec86c28aef10742bb466b809a2a422bbc6c70aee19ac36280ed08520b2435946c58aee1b12335c577011a0b4c04186c7020a0664335808f011a013c2288b9e8d8b10a4362466b885219aa2bbc08d0aee)))) (q (q (ReplayFast.packedGroup 6 0x7dc653840485c313441bc80ef01ea02c40298647011e020c1f680010886014c027811d03ee2f0c085867105c2107433684450cdd0b8608e867100a6013c21782e1080219a420b81770ad2197c07282d489a316fc1c080f500a61b0c6484233821607162e4805681df03d434680ef034a067c0e28053002631646158233043907160298013040a13dc10e8c1e81df16fc016838101ea0de4029804f0022001c08e85d7178632444f685d508aa305408580570b5616bc268850902fa04d4074841905260a9415f866d1856199407781c5068610da2ebc0f500a6004c10484f7043a09341298c528bab119c4f645bf804e03d40298c7f00a230ec104824d18c1148629f867d060319442ba40f586fe0df401380510a420df4013849306fa009c180846701ea042c294cc0f00a22fb4104824d17f5124e0278bbb009e01445d183db841209345d4430181ea04141bf837d0002009c058844306f2013c18083db02162edc0fb8bba87b716fc047808307da27b434c81f7811e020c1f6857907b610ba07ac02706fa014407a811d16ce2e1c104824d16e503d60588379004e0df41bf81f70812110c33680f50832014418084930a4330f42eb8c84892719b4000805300a20f6c620824d18ce147c26086bb19150f6e029804f0af2100420b8521095e15a415182d486032e0c1808b8681eb02c41bc802706fa0dfc0fb8409011e020c24983ed1706009c1be837f011e020c1bc80b103ee102424983ed190a110c33686eb07b603d2249c4190cd90f6e029804f0aca100420b41f780a2013c5db8b4317462eec2bc811d0cfa07dc33d82778aea19442d0824d0a2507de08e804f00a22e8c1f28519177a1284349867681eb15e41bc84e3040a18b2013c403011a020c028804d04ee187c1ed89db004e19ac5c88b6d07620ecc1f2846716222d7c294824d16a22dec189827b0c4e04ba013c0b11372187c1ed89db08120d042bc8027070e14fc328857508321b4a013c0b11372187c1ed80510412009c07a83b30c1e2daa07ac05116120934585402793b60824204805109260e9c2338205004e2d945aa8b6303ee042c01281e901e9009e013805113c2042c126805716c216ac11485d493c301441268b5283ef2d545bb8b63021634740fb802493b7013c5a589db04122d024edc04f00a2093459f43db8c3e26e41bc80b1009e0f6c2048b4706022d2a1edc61f13720de402883db06022dac104860f849a2de2189c31b06250f6e4ed808f010601445c88b6d074e0ecc1f68b8d16220f6c68f8b950a3e09345bd43db80a22db4009860f1a4a0f6c1298221043a2dc24edc04d151e0e14548461f93720dfc30f49b988061a3231dc05100a618ea376c21505b51bae029804f0a9e150c20b4529821614a2372ccf3022d1b8e27b827a8dbf004400382e705d603a2363c5f1091d00ae0298051183a2ca40158635845218d235dc4a10ced08b6041800704591ade02683610615199e028804d049a092c5614367809a004c110821d06ce29e41118a7c8cc7156c288cd2919850d9e1128229156d06d61138ad6816302c402681b506ce1174581804d0a22082457345218a420b82288c04d00a20934568436786ce06d4288866306f6199c35e469d8d3a2bc2333c04d08062bc4026869c86c3023c028804d002a0e94001c00306c1145628a8afe8cc706d40268aff0c5301445678515841209345724511836a013402980b115ee023c046841908a506d60588053009e06d41c0837d0832109c2128511191e2efc23086bb18211446029804f08ba119c5e08c13021619f433685590ade192465f840d07e219ba0dac0b1084e0d9c05886b708ba117c314800108321094201866d0cfa15640da85870546198c6698666836b19f42ac8051036a30f4642856f0ca2168412d824d190e144428a867a836b15641bf856f0c9619243178cbf036a122427986728d8330241bf8c0a8d73320c2338c0c8d6f01442018c89187e0934356c20918c918a62018053009e1ab41bf8c7d176a118431446ad8d5a320c5db84610216302a356c45d08ce2ee40858c0c8d33184c6074693811e020c35b40b181621b6a1b3c3670d1b014c323cb8b00a218ee5b48209049a2dd21b3c61f06fe0d9c5c88b9308ba1a321b3c61f06f218ec180837f06cd124e2498b788c77187c1be837f009e18ec22e846116b62784213867e8c77013c5c78b49170a119c5ae89e50c761a645a7463b87662c3c294c1390a51187e33585b1809a0144543824d04122a221bbc56f09721922058c04d08aa016c05883770b622a3a1c2c04d011e020c1f68051070916c61bc808f01060fb402680510cd60e1629389bd0c8e2a221bbc45506ee15dc058805b06f2023c041805300a2013430f85b115ea0fb44f6811d085e0b841c2863b095e1ae4260867702f21b0231dc05100a601345658011000e004c15180e905d608741298ad8870b0134029808f08aa020c1bc8af507da047400880070c7603a43268205095e13641c28abb05d614fc349865119a91936029804d15f118ee047845501060de41f6804d00a60a8c2578af885c30044003858d0b0e0b8417280e88c3f187c058805b023a18ec12d86ac8c770de40478083009a19341f6863b157919361bc8577009a19342178b0715fe0ddc2bb89ed0d73023c028804d0022001c009851f0a3a) (ReplayFast.packedGroup 6 0x20c1f68051188226f429386d088af01441d98c41137a082436842ab8056009c0148121020a109c186845700ae0dfc02880ab011e02342d48d0d032603ac1558c4c88af00a422b805708b609341bf8029015616a468680eb06ba082446f8c2488b70dfc01480ab185e015c0cf85a90b563434075835d086d115e126837f040a0804638421b827e086a186c37f005202ac0288bf1182e08145f38025833e0c34012835d0c710c3601285a91a1a03ca02cc45b032610fc02c41e78832109c33640f1805e02ac0fb85b71a2611240f380f0847710243364193881203ca0a4ccc90ae900ae0138149005608ec029804f061a042422b8baa800f023404180070322064c03f83b70415115e027805300a209345d2430d8292009c015823b00a600a402780570b52343422b824d175602ac2ed830d18b9115e029823b005201440278ba5186a02ac029805100ae16a46868457049e30da22bc04f00a601445d2830d861a0aa4078430d811a0c3417a440d84ca0c1a193c08f010604842ea84670c260fb211dc23b06320c9a1d5cc7f07023242193c08309de1b8a11dc20904760c64029804d06b60234041801302420c7c0c884690b0e0bac10e820100a6013c5e18c2b18b22cec08482270cc108ee18c8053009a0d6c192808304750c96046808302420c7c0c8846905c305342c3402b80a600ac1708bfd00a6082460a42e18056014c028824d17dd00ae01582e10292009c086802900a6013c1928bbf0156086a192c149004e043401481c500b7115402d42e1802204d40468027025a04dc029805117a22f7c104824d17a90696310840c80570c9c01581a5011e020c1bc83ed13da014c026835b0b0e12bc28e825b19290696047808306f20fb4029804d06b601442578c4680570de40478083064e0fb40a48027021a014c02881a505c2149c1928c35040a00aa192c527021a00a402980570b5634940fb824d16610b860d28149004e04340148053167608f632281f6834b023c0418379064e0fb40a48027021a00a4029804f000e004c1d983ab034a015c2d485ab19ce0c9411e807f05d208740f184d905c22ed405580d085c300a40298051009e311c5e18c8d18b202ac170432580a6004c192826d0a3e087422b825b04a6316a192c02900a60144026820f0a320c9412682511891115e02980511862095c624432580a601440278c351756318461180ab064a237a193c149004e0434014832713ba1772193c4550292009c086808d00a600440be8135064e04b4357438588ca161a193c3b307560694029804d06b608da0d2c083026a001c03f8137021a00a4046805300a2013c0088235047a04b45ed8bcf17a62f645e88b97064e009405581a50b55016e22b805a85c30c9c0d241f7827e01ba0d2c1a5086d0526026805302922b841048af8829301340298051049a2b2a077c13f0b9502c61aa8495005b153c202402786f2014c02680b1088600b4077802702920d6c54685af0c9905261bc81f7011e020c1f68051009a2b4c170851f02910b8602686b083ef07dc22185af070908b6217811d87ee1012013c027005a03bc0588053009a0b842d8811d15ea115c36d411d804e00b41168525023a15e41bc80b10886014c02780ef085e100420b85650b7e0b842d88051009a17241bd845715922bcc25086d88b9301440268acf04b62c022dfc08f0a0d16c6029804d15562abc1bd8aac8a4b014c0268af90a2b2bc41bd8afe85c300b40268027045a047404680ef0106066418c805105c2113412686bd09a30dec567444d95be0dec57242e180a6014402682e115950d9e1268209155103d6026851481df03bc0168053009a03d457c804d00a60824170c24d15c108de23282368467013408cc24d023108b602689f5151d07de221808f011a014c027804d002a00442a5854104f20e942fd84170812113436640f5804e00b4077804d0d3a02c4013802d01ea03ba0a4c24d15d103d61bd80f5009a004c0a48aff02d211942c384f7043a06d61298ada82930dec07a804d0026082412686b715ca11942c384f7043a04661298ad681eb013c02680f502171a8454e40f58812013400980f5021608145488a81023a080436f841915d2087434b822515b5042e026823d045a081454840f5881203d408585b10546053c0a440f58b0a01345488abf093a047415186df083203d435281c10d9d042e1268209009a004c5448ab914fe047436f80f5043a06d207ac4190d2d03be01680270162014c028804f009a2b2c54a8a871592102408e837b159e2b4c23280b30dbe081420c822d04121a5c1b38ac48167013402882d90026161c10484f7158a0874333402d8162110c1bc805300a2013c00080f50b7e0e040168b69174a3114623811d03ee119c2328bef021602cc2c3820504120ed40158c348167047402880530dbe081411682090cc230745948229186900b62df802d01ea03bc268811908ce02cc17041498022001c21380e88167119422a800100a6013c008800701662e2c5e18587023a0a8c0748135046502ce232863b0af200040088007023a161c15180e90412052434882a901650b860298c15041209345fe411989a203bc07a8001004e02c42218379011e020c02983ed05c214945c5811918291496029852516b216be08e81f68a4b023c04183ed0a4a023409081990326)) (q (ReplayFast.packedGroup 6 0x93458a402f821a00a422a813f03890096027804d000e009200ac04f000e013400a802593f6082454c8051049a2a5200ac0070056013c1bf8bc5002a08245d64015800e013c015837f00a209345d3401180a22e9c104824d1759001e0158053000e00541be837f006a004401286c108c200cc35c4011805600540038027021200440658379005d00d600a800106f20c9c0088027002a0424015800701960de401a802f823a00ba01ac027002a0424015837d0052001c055805108aa11742948033187e0934128821a8067009c00a8109005610240f34015804e00ac0088007002a041c019803501d614940268209027900d6026846700da0882019c03306f201642174033806a0de402685790a2a0f5c019405981960472017c02f085d001e00880270682001c02d857900b2041c33e859700b615e4008802700b2041c0558379005201bc035842e80df0164013802900b615e400881070cfa0d04055802b06f210640f389df06ba102c2b7864b0c5e015c26785a90ce610cc23a848880d7101c320405980b615e40088027000e01c4035834100b214841c34059804e00ac02d807100d60144014830d0766082402c81e708ba10245f98c0100de2c9202cc02700560044003805b00e201ac2bc805880e300d402d8579000e0de4008802b004e0c9c102807100520424041805980b232dc3154083821200a4055805108c2079c1ae8409189a30b446f85a91a4d01c61bc803500b6001c193804d0c51016605580590ce101ae028804d021201aa02dc00706f2009c0128015021200cc01ac04d0dca0ada019c04d15fe0c9c558402f847615da012c027020e0056008867e800f009c003810700b600ac1bf8051009a009400a8a8115a60eb457d824d15d200bc0198201157d00be0158329009a0dfc0288ad3004e041c02d80ab15d2080455f88df0bb203c2012c02f01dd00560138007020e00442bc867d00b619c4015837f0156079c1ae8409081615bc32a859b040a00540198025006a237c2ec8259060605fa01ac051009a023a012c051009a004c12682d914f62b441db845f0b0e064c333401580a2013455a8209049a2ae2003c02b06fe00440268015000e00944fc8209155200d40154025863e27bc01283190dca01440268587076e02ca003c01500560dfc008804d00e21b9423480831502001c1db818d0649020e028804d01060edc10480b281071b94028804d0b0e082418a8325016501ae1b38aa4802b00ac00a806b06fe0f5c028804d00260ef427b821d010606d4569408380a20134104866702322b12038c04d06fe27e41048aa9006b0dfc0964025863a0c7a008c02b004e009401a8071024201440268083154a2b4c02d8011011f08245624011809a01440908aa5020a02ac008808f01e6344c12785dd158e05f409a81370dd22a82047c04d00a2023c046840708122b4421384508107109c04140f1828205f2041c02502420134041836713f1020e0158027004a00d4038805b0db501c60908105084e020c07880f5020a0484213808301e201341d9823300e103c6028804d159e0ecc53d408381560144026802f01060ccc552408386f2023c041804d01e22abc1f6824d04b62aa428f8ab281e300bc05580f103ed08ce02683b3046503c62db8d1301e60d74078423384122a02110caa9025b0134028824d154902ce53d8071849a29fa01ac035002b005404783a4806b00ac0128071020a009c028804d016604b41948035093e2b2201ac03501560144026822115ba2b1457485db0b8a10dc0cf820515710886028804d049a093c563412d80a20134566824d15c502ce04680b3061204b20c9c235043902ce1108025032601c41bc8237016627b41df40b388ca004c2f0821d00a2013411980b315a508de11b8379011e020c1f684af00a20134574824d15a5088604682c5022d064e015802501d60134038813d849a1132096c2c705e901c6012802b004e01c4104852481d7014402684d1159101c6026820900e2147c583804d00a2096c569407186f20824090808f01060fb4075845d08ca108427b807081d7020c168827a80e30d840468083009a0044189858704f60bac11c812d0c221a1c2048b0280db01341048ab0804b0484015837d055601b401283b3181e01c41048bfa80e301441d9824d17d900960368027005204840828051004a2fd458f820517c2082431a8bea804b01b40158027005202ac0388121020a0824012820117d101c6036802b004e0484082824d01d501be69385ab1a4a00a4037807081d700a40558c03004a08145f1406f844202ac69385a91a1a176c2d58d2500520044009802500de089409a813d01d6081410e8bf881d72f943748bc880db0aac015837d004e04141bc808f010601b4126845707da03ac1d981930a4e147c12d8c8a83270de41d98c67137a096c63440eb805233ac1bc808f01060fb412680ab011a064c075840706ba03c42288b3d0a4e2cca22bc029020a02ac22a845d04a203bc6758193167a0824599421b8156086c68985dd02fa04fc59c8209165d09461d98ceb0437064c3568c8880db0aac015837d004e04141bc84270052014422b845b074e086c5958c4b027e07dc19485b30b721674284806d0745086e047808307da00a40558051137a149c128821b164d0946014805104a20ccc596445b811e) (q (ReplayFast.packedGroup 6 0xbc61788302894b048c36841e983d2129236bc56d05a91b4e36d843b0dad1b4614082dc8d9f0d3c20246cd86fa3212364c50f0cb319642b844b9850212e2363c5ed0502128425c42ad850a0bbc15646c389e21634138852c8d83155420082a68d7b13d4016849a8d7706cc10f45e180fa17821b4c4d506d11676276859c8d73163c670461789e6185a349c4f50d2503c6078821284df09bc04946b780760182359c2e7193d1ac617385868d5f02946a046ad85d6327a351c1b9091d14ae1408367819e334211bc479137502ee0488504809f13b426c804f05d2076424b85510c0102361aa84ed0b160f942958367046e0ee2027c6a109da13641bb86ad06aa1a8c24e84950372153c2a88543080a035c3128023009e023417c86af017518960318069077d16d631285b507711abe0fc82bc82a30194031808101120542356c4d909da163465d8cda8d4b159c0f884c88d4711ec68846a189da0d642ce469d83da06da34cc2e5031a056234bc16d05f105fe2b384c2817702ec0bf800704661aca322c3590c8914964da80dd0a491a4e23e81cd092d1a460ad85fa8d1b0f5428346698cd224f231cc3fd067d00d601a86388cef087c12340d585d205640aa80d50ced08ae10a822a8d0f34dc185467f86be25aa33ec223060519ee1a683f9080919de03280228cdf01a43374673898218ac1d041a79a8e05520b1c1a7043902fe0b180bf01f919c60aa815913d2045a337c32f004519b613882488cd70074677811688a70214229412b8256054c0ae80c88cb7196c418466992160bbc46646678b6a0dc429746658ace191c2aa466185de241a32fc32d0c99196e4d5821512151936144828b00451916174834d0c89191e146828f004516962d281168c8b0394320c9c5054e0a24011463b85de1ca230ec0fb0c3905460cc815080e701cc0aa46398aae259a31ac863083e1c52316c62f138d18ae2b284be8c531b1c14b462191221cbc07689148c3f156c46544eb84220e7c27542fb810a0bea309c32d06e5184623884e68c1f042429d830081df13ec0774607838221da229c08708a517d61f383df012517a62b28555005f11fc017405d89de0d3c02e45dd87f21762180c3010915176e64d85d9869210122ebc1c903ae008a1b4c56703e211fc1b484c28a3713bc1e043018a360c022eac5d50ae90ca62ad83288bab32844d745cd80f205622d6c5ad1325172e09181528b9307042cc45c1887621422dfc5ed0b9916e61e7823b0749142e28580048187030c08045b7873e33622d9c39f06820ee22d8c3f1088a103a2d7c2650a1d16b627d898a8b5711e424c45a989da12722cfc179060d167626c81db0939165e03180690102022c49f45798ab6155c463457788fa072c24d44e988ee13ec274453d8ab6156441a445f88be1012299c505097914a6433844510c5149e10083208a4b0204044819911c914861ec8c988a33054c0ab8097033107160e283be8a2b09941814509867e008a268c189064112861f7853d0941133613f89f68993130c25f83d306dd0486279812089433334202439d9a420e7224fc0111055124e2ad88c883cf079c14d4475887e1e2a232c7d708c310fc4c7445f81ba10ba22dc5670902155222bc9730876261a228c03f089f026403f444d889a25bc21e87c4889b10ec21f87ba8867219c21d886c884301e41ab83c08817102c3b9843d10c9102e21d843f0ee11026458843b11510f6e21d87bc87571e8c21d87a4870f0d04202437788fa072c24b436789da11e4264849486c311dc193435d8aca155219ec1ef090206da19dc59f0ae10cce32d89c6858b097c162432984fe0dda193c35f0ae619442c984a2864b11bc2ab8ca2863f09fc2af84b8827f13e409f8530862b136429a430d838208ce1198c9c805309d401442f587ca11aa162c171060d0aae1f2852a84a3070411ec27f052d08ee19d8532847309fc0dc8296846f0f3c283423384fe279a110c3c307d9086e109829904fe220a0fbc17702e61d0a075c2e301d5079e6678574838b0e941e183c0815702ac3d341b582ee1bf20d6c3570c19064e177865682ff001c364417d869e101421580e88293007410f4141824617d209fc25f060d04f66a98572825f0cf41d2412d8aae17a44e1412186a21332085c0a507d904264f3857481eb275c1d240f382920c1a078c607060d03be1af84a281d709a412440c7899e125a05dc0070d4502ce0ea849c815705d4395408f84d60922041c3d3017500ce1eb803280e313bc2e0406f825e059408b406d85ce2702035c207041a14ba02dc4e1073901661e884150715015e04b85ac80a31544261404d8a2619642ba404387aa05b422740358aba15644d3403386fe0eaa017c481004500ae19685c2805316342984027835a0872012c0c70bf500561e6844e8027010c03f40118aae11bc4e58570800f001c0158051009e0134008837d02162a52008c015009e0134003802b004e01440098011152a094c10f8a968023013c1bf802500222f12012c04f009a09e41bc8051064e124c0198379009e0ecc014810d004a08f458b4025876626f4086802900a2013c02b85ab1a4a07dc589825b16310056003802b004e00540128467009e0144017803397322e84104824d173500be1be8051009e00bc0198ba307b62eea019c04f00a20ecc58b8b130412) (ReplayFast.packedGroup 6 0x10d2365c4fb0b5d10d630081898aa6101205ac1d10c01001e00381890d95001605a8435000919f6177867d05b5282e065802c8da7097c366c2eb00fa13dc124418988461b4a039c18900e5123e1c3848e806700cc57f86cd192112764fc8c7a806700cc24e8af8816313cc05849b398f631dc2728c549317355412045298a5221b24b6cc03166a04e45eb48a58ab22292364cc9b080913a62a78a0a87db155c27d84e904961b221f5c3eb0a610216042809107d91d1e3a387a08bcb26cc2b744e999aa179427447c39916315c2728c80814f029c1f6473d8b160f9429a83bd0132004a2ebc55307f20fec2eb86008e47151c2a884be80270ef400983b88d2701f427b81c486730ce42634315862a1064175841d08990f6e1778cca862b0f6c34983150e4610fc669843d13151c8e20c82eb0f8e1064175843b0f891bde21e896c8d27106417582e708150f6e20c82e705d6102c20f82eb0d260f6c21f869388320bac349873d087a1bda349c41905d6032c06783f7080a1a4c1aa87be8d270bac20c80cb019e0fdc20283410aea192c31789c70f8516a63c880cf0e450c5617584190f2908fe0ea826d0b521a4c18a83b3047d285e5088778942b23c421e87a08f1f10f43c74a13838e074c01147478e8e1eba508c43d10cd283e21f877c941b033c3404a0b819200ba129cc3904a63152504c2ef05b91d1e177878e836b06d449487c302e61d1a503c4d903aa16a2222c5470a9a154c35d41a58ab20fc422281a4914b156c45246e98ab22552268c0d301be008a18ac4ed0629118e17284d082c3058423144ab814e12aa059c4f70165077617381dc8977029c25d468799fe1a1a336c4ef0dd100d62b68034873713c4336411b8736046a282c5410a92140c26183d387a61412502c4f10ced279e2ac83268ce315fc338466d85c619b222dc28d08b5063e2c7818e866f0cb419b45438a8615442a489e68a1f038c06b802e836b06d40ba81790f5506d60da872e89fb098c27e850e8a27097c1eb8512940713c465449d985de28024dcc0ed13711b161fb84168ac7158c36281f913b107ce0f981b694030a142e845cb8196172a251c3a102f511e623c861686a30dec25140b386a2137405949ff83f2132209bc2ef05ba04dc32b49fd87f2007c2ec42f58b160bd2251c46f094527ee2ab80110682335432586c70c9127e64d389ad09f626aa255c3c9095527de240821e847f087c11f40a381460662245c28503c90fd60e0862f0bda0fd4245469782da27dc34b82e513d20562284c0e3080614224fbc38905f127d600f8483197a002c0744629850218a24b7c3510dd5197e2ab8d2a879b0f344b7405380a6197a19cc33906dd27be1778910832f0204044819693db085427441df8c16077c24d49eb85ce077c32045bf819e043c2df8cc293cf0ce41b949e5859222da4f0c64d13bf045c2aa49dd8876219a345c0210439046e08d868a93b713bc30c49d785de05cc32b49cb87ee0fe435249c38b1a13c4138853493830b9c32049bd86ae10120c5c173031526ee1758152937315d408785a30ca5262e4b98970930f0f9429a49738ab210644aa496f865e0e9200fc01f001a03a249fc6cf085d059e0b385fa92370d3c1e0404b86a6012a1b3c27f06cd239e27d850c893713d424d460185d21802351c3410d4507760ee80e7054d237e0b9826517fe30142728bf68bb7176c01148cb87720efc318c09b00fd031e27a81d5018d147e17283208977147c13d44b5896a12ec2aa44ab8a3e0fb21eec33507b905ae198863081ff05ac07f44a78956129a463c7cd087a25d21b8c3f706e122a6278826d0505219649b890305de231a36ac8bf12660bbc47f463b8e4218ec39a46a9993a22fa19bc33708091a9e41c87eb038222c2345c0a10d6d12761bf837b15e10d761fb835c8013002400c81e30ff6127211bc4f3046d1a2627988648a6f327466082da81ab018c0338536801f003c031801b0012006436a86a701aa1a2421d868a8d4f1a9c21d89b10d511a2e4d8868a8dab10fc21e89b10da901960318065071121961aa86248ff7002400c87fa893b0bac24e483585d203944da47fb84da078a29cc5470aa212f224ec06300ce14e2114c3550939089e114822714f2088c53f4227844a089c55c40518a8e01423f0c06900c60eea114ca7d156e08a456b42918042007c148479783e209b427884d3041e0b1c01c8249047e160c29a80a1043e002c030402d86aa00b430b47958f2e239c21f87948f2f10f421d87968f8b1ef421f897087570eac21f843d1235073623e81cd0c2d1f060ea861685070b9c0e88240819b0a0c06682988f770e7c308468f8c5e1a3c29d848c87eb14ec14b407189c209b4038400587ea00121b8c41708360dc23d2c281042a0b7a3d1c4710ae2192c324833306821b1a3c5c0cb0d011dce0e0860e8ee3133c3a1c4790e5713cc66d449783aa13d424b47018b0a0552375c4f309391ba61f283b88d5f019c35746e5878a0dd232cc6590a251b8e00e80e887130b940aa406f80de099a015c38900550b7614282dc8dbf1f8410987fa8a331f0437d81790f51057628c815d02a500c61e5833500611b6e36d892d0e6a05d43d746db8db61f1c0b987488db705e40bb8700818f11e406340b7816e0402024c04903c506fe0df89ce8db30b8c138858d0641))))) (q (q (q (ReplayFast.packedGroup 6 0x10d41a38600842f0afc10b42858ea224cc0c587cc842f0b3410b8284891f06e4152848e850b0b2c452856f0caa166c1a9828511921c843f8889506661a7c132834103720c0c2068435070f05cc3a342858ade19542cd86490bee201c1c383330d3e0d040dc84350b7a1cd446b8285123116f6467840d0f4205cc394447f887e24a21c3c93b0caa166c32485f70cc2201a10bc419042d0d763e2843b087a1f1a10bc2cb06ba20d41d582170d090d7616585750c9618bc17b83f70bb20d4c1c3811706b90e1e236847f090212242de8386842f1e5423282170a6d0a1614282b08fd7156c2b786510b42233c64c83d911e508563b0843f0fd5032607288350c020324091840910220a1410a481191e610ec474464d851216f44de864c88eb11d445945d985120a2c14f89bd0bb2008a10ac2df14120852403c8070ffa1c344ec88108cc3099433083028d9f24a44ab89d911e91ad641a86ce8d0b1a1421f86b48f7312040f7879999ca06da09dc8cf14120bbc0c9813b0ec6280437840b9831a1a6405c83888def1bdc3df843b0f711bde21f86f68ba31e6421f88f2856317dc07685d104b20ac24b7c5810b060902367c0e50bae1b3a0f0c0e5086a073e20281e1039d22d60ec896e8f3f22d421f878c8ed71e343e9876b0f5a1bb43cf4911887610fc3dc46b18a8a153c299411384fe2212088c6d50e8e18ec3088111022605cc3104439887e1d221c7c4f104da074445485571aaa0e3c26084390a3a1ac2450c9cf047a220a2abc98b041d0e762ab88a0806313bc1f1841b069e01741e0803107390d4e48888be868f0d4c1a3864c937708cc42949b78c2224ea38dc1730e351f9e3f381c11119261e1aa86ea92870b9c27888a903a209b41c98249041e0b3401c48a18ab2156c450423984721b320e7c1cf144123f62b6815c904f267445e882711fa233c49848d388a611aa400c039041d0856400892f042a234a458c787087e22c217ec0bb05f92446499899f105223fc467c2150a6d227633188be8a0314041b684c090fb13d40ea8228869711ec1a586428e8b10fc3a241cb87f6072a421c42708bd076e2c78ca48397076c0e58022861f11ec23e85bc86130c241874809939611aa343c2e90c310f5604883d514d611aa28cc687022d05de28c817302ee1d123d8c2ab09de1cf427c89cc8eeb10fc3ba468780061a1a3c8c34f000d1ce618a82468b7b039c2de42ab8b1613bc1554657924a10fc3d34615817204c2306c2f9022d17e62a9864706a618322dec0d90045129606b802285bb035c003426b82ba254a0d8c4ef130d057613581b102ba1ec416e87b10ab6109c39c86150bda26dc165885c84d7057413541b182ba233c44e81b111b90b7621f8946836324443d88c9d0cae192c2ff813b05b905760ae8947087625120aec1b102ba227421388dd0f220bb41728739031a0b2c42e8943050a03b42e885bd0bf2032c252479184ea147a0d8c8cf03622272186c8350bad06c646e894f122206c44a38c9d0326192c0b881790bfe1ce416e80dd0246054c4dd82e9101a0c3442e41b191ba109c39c8285036203b44a145a985d602f20aec95302ba288c2d4889d050a156c3d8885d19a210fc0678947084e1ce22d4c87d1086156c13f8cd10f22109c2d4415d944605744a7885d0ee6183c404880c82bb288c467815d13de192c2ff88dd113a0a1416e81230ab621744888cd10ee6195c065880d144b05c44dd4a2393f6286e3d8843d1289250e20c894293f70b2c4fd46a3880a1a8c32049fb913a237407282e9119e156c2b7864b0bfe0b74091815302e2064c488451f8b1e063428f49ef8ae2156c44e48cf93f6221c4fd89ef119d27ee46e82ef113925b60d9821c8b7f05cc2df48d980b21302237c46f13f522661fb85e8912f05cc206477f8efe10fc44c47918f2210fc46c429d873e08542f1426b8efe10f444b416b84ca25b2064c29d03ae07245108007019205aa049c26b012527862a985510bb226f44f049cb810e02440c845c985021722348c69102ad25362fd838892970d2401145138a26068a46dc23d198606e406582c491370d04194c4a10651215e32a81b90196166c162409585de05e404a8a008e0306b42ed42c58c4e0b1436646c98baa21d22d3c2eb1435057646d894d1296243444d85a710ad02fe05f815c8673153c4e541658a9e154c19c411f823e00e40ac415f811202440b2815f0c120ed43804007800e1b22274c00709d1175e00385d69427001c50944d1800e1342287c0070a1d1426003850893d7001c4f549c1800e27020efc00703bd18260038608805f001c01745e9800e17a24f0c00713c105ae003816a8bb7001c2ed4665800e1992305c0070c151abe00386ae84df001c137466f800e19ba326c0070c99191600386448beb001c2fa4641800e1902323c0070c8d060e00381828b9f001c2e74093800e024a011c007004528860038c9a901306e450f419d89f21842094c28514120bbc0d88305015e04ec094819d08811eee27c87ba894b17fc25281528b4f0bbc2ad828119a2169c19d86570196048c13281711376202206dc0db0c4d03ae0dc80ea943f09a43664a1d830e189a50dc4f700fa091a50cc07d02ad18f631e85ae8d231a440ac4a0580fa189c0ab8a05003a1a42077c47701dd197e140865e83130624153443581ca) (ReplayFast.packedGroup 6 0xf9427786950f6104fe1ce856f1192067432a859b0c9618dc317818b11fa11dc2c581bb0e3a227c1f284ef02e604fc4f341bb938e0d040dd87050cda0a7438b41bb8b1605cc183825f07ca13bc33687bb0a61062e38f8865031506761ce856f0c9618dc3b087890f0e00441f284ef06821dec14e83b883370e742b786510b42164c325862f11fa0dd44e3819b033a223c1a88892833b0e742b786510b261684325862f138e19542cd843d033a0d44456419d8fde1c7c44b88c283371e343c080ef0f11026608881dd064a06ec179819b12660e742b7864b0c5e271c1a084710c6e10f4468848b07de101407384ef02c219b403f839f013206741f542f3873a15bc32586490bee066c2ff843d02760bcc392419b8f5e0e742b7864b068a23f42b7864b0bfe066c37886ed0de9066e2b78649197e17dc32584550bfe04ec3c9835f01da104c2088431088e066c22043458bfe1da4376879a837711541ce856f0ca216842c9864b0c5e23f41ac8387126e16ac4e381bb06a21cc20ddc56f0c9232fc32885a10b26192c31789af138e0d0c1a28351122e201421e835f01da06ec2098411088e0fcc285438791fa0e742b786510b4210f41c382f307961c1c365874e879715bc32885a10b26192c31789c706a21cfa179c2f303150e1e1ce856f0c9217dc32585ff027610f4475435986b21ea41f687ac86b30e742b786510fa20d642d0859309f603bc2d7876286b315bc32585ff0ed50c9608881dd073a15bc3248cbf06b20c944878915126a24bc310835f0022104c208834108860fbc0b082f519ba1012192c39d0ade0e1c32a859b0c9617fc1e587530e121d34192867d0e4d0f2e1ce856f0c9232fc2b689d702e609ac48088fb11c600441af80ed13720d0420880cb07de10121c3c6490bee1eac37e87b513b21e721acc11103ba0e742b786550b360d6449d875713ae05cc3fc840d12090d662b786510b421eac3e984fd0f9d04462b6811105a90d363bb82170f910446088856d03be10ba194c4af0771077e27882e70c320bdc08b41118ada0b54088806d83aa077c1a68359080601b20efc2e7138a077c0738188822315b408882d483ef08cc1a084870651044647e81dd0ada0e742b786510b2607dc1ba8111085d0dd645e88b9117603bc44f411191fa15b4271839d0ade192c3178111119107de2b68375085d02ae1c381f7015624921bac8fd03ba0dd423483ca8b5724c4077891288d30e742b786510b2625844d080ef13350f2e3e5874d125e275c47d437583a223f40ee856d09c60e742b7864b0c5e0dd4088c9c706820744173818901ce011c27b806102d204421a8c4fb06a2239a1bac2e7138a040447e856d09c611a448a89350c420d7c0088bc306820dd41e586e502f511a63ab896901da27cc3598469174205cc3eb45638aa6193211fc4d9047d146e1758a0487d7162c1f5407385c601ca047c08f03c320d40f0416187ca146a052c0a502c1142620085088997132c2b1406d80da27aa1b3c55b06cd077e03681de81df157407745658c5e1dcc23889c70fd21f941a085590d8d141605b810107f61012275c67d11f5135638186ed0e1d133e32586370c5e11c44e389af091f0d040dc838e89130b140dc88a088e709fc158438f8b4e13ac2f04343868611cc24443878f4e1be40bc87be850b08dc38c877d02ea222a11bc237087e1c6a11bc78502f21bca10bc5750c9617b431784711136271a0eec00f0dad06c626785aa811f20d432240778a8a0592007c2cd001d011e27b8077011d0036006807b008e071206acc7515da0df4639400f8596003a02ac21f0b4d003e0078055057e0bdc1fb856505ce07444e284f701aa06640ee802f13bd015602a800f057e13dc06a80c709aa0744104819905ce271427b824900f600bc0fa86cd05ce0a9c452856d0ae2192c31b821105ee13dc2178403036215041c283b9073e085c2f186d50509085e3ab87d7119224ec4eb89068363045c36041998aa617620aec3a5077102fe2c0828280ab0b2c0078055017d044620c8385077203261d08032817f06c427b80d505ce074405f82bf018e15b40ae89c505ee04440c480e7053e00bc0cc83f7019217a20ccc401085e06643398117070a0ee20d8c1d11aaa07ec0fa41998bbe01840b48385096600ca088c4f701aa07441a4835708062702064c5050c5502fe278826d0113155c01c824880ab0b2c00782bf05ce074420d80c70ada0bdc452834f031210d40658423032a02242c888a904da0e3c02e8d55041e14bc1cf805509f215bc32586530c6e168c08886db180d022608b86b2801f003c2678236801f0afc16682cb001e085c269841908460224174883501ca175c202811f02d2276a044c4d3114a15bc32a859b0c9618dc2c584ef05561cf40d884f9073e097c04489b706a5022618383870605003e04482170526003c2b680bf01ca175c49f40bf811215b4217821709de0d3c1f1805d0782348465a805a81130a4c10b80bf001f02040448199001d02fe1ae80e507ee0ba405f821709a60bdc2b285750c9618bc2ff89e10c02080c247816901910e1e1c3863a842f0afc16582170c3e15c4325862f104e16f441a80e50bae10141a089c7135116f630f85710c9617fc3b5843d0b790a2641a80e50c02175c4e282890e0116f64bc891f115a23bc4678816868f)) (q (ReplayFast.packedGroup 6 0x2d605a83aa827710ac00240b5800a109c05a41038b8e16ea05ac005016a03740818355005a07840dc89ba820703741aa802d03c206e411985c0816b156c2b7864b0c6e17b43178103124a11c44e389af068206e421a838f0169040e499855b042e1a7c19981b9068210ec21a885081df21d406585108133156c2b886550b36192c2f688da811f038c06b860a809f00b430b80e301ae1a2430540118a261b32007c3410196188a002c0051192004436b813f000a023c00780ef0aea19542cd8285009e0854206879e809f1b5c0078005011e013c07785750c9619543178637050a166c458821509de271c4d783f7060e0d0411184050bc6039c1cf83bf07720fa403f406d916208543b981ea801f1b5c03680990dae0744007804f062a0014047856d01de15d432a859b046e13dc183825f050609241c9841b09c6200204cc575000a023c02786d701de003c04c81950c9618dc31788a904220c5427881d104da092445882370836271c2f1894300720d041cf82b7065103be507888a811f001436b808f02ea0d042ba8679117d004620c804e800b013c20c800508ca07d4002855b0ade192c317804f027600440fa80050ab615bc32a859b0c9617fc2f6804f10ea08f466180cb01dd00460fa80050ab615bc32585ff0206003c04780e5002228240c981231449040e0fa80050ab615bc32a859b0c9617b408141f5800a013c20c8929087624720ecc43f11e904ee1fb808f083207643a68985027623ea0ecc175106a039417481ad06921a8a077c41901de094433e851711f503be40f870907b61fe2008c175068223ec0088900800b001409f86d6813302cc04c40b590a609443ff40ab82f21b4c1834005809e106402786d7016a02ac37b84070836156c34f8333006e327432584710c5e23f41a18795193a192c2ff855b141214dc10c8005091502ae64e864b0c5e02ac0ba8341138e0d4a05ac04f016a10641d540b58ab615bc325862f03b205d2055c55b009e15bc32a859b016a0a7417980ef05621064007856d09c6074417380ab060e097c27b81f504920e4c40042b183be1bda14ec55b0ade192c317804f138e0d040ba81dd88320d7205ac55b009e077420c86570d7e02d20eec56f009e1064325862f138e0d040ba83aa836b064c424418b8ab607a2077c41b009d026626c8942809f013c07781b50316026402781dd08460e742b786550b3608dc183824f849e0c120f5c76f087e20e20f4c4cf0add062e04c804f03ba0e742b7864b0c5e1c644478891111a193c4e3818b03d2108c44541e9868205d4507418b8ade192c317888d135e06e44e3863710661f9c0c5877d0a5621ea04cc099036b013c2b686b505a905de275882482eb0c340f5413b85de274a04cc04f013203be26e856d116a0b5204cc1dd013203bc1ce856f0ca2164c23b84ff03d103be02781dd073a15bc3248cbf01de05d4397813b125216c448e417583ba013c077839d0ade192465f85f7027606d40c987270d9e16c4476413b8846013a077c7b5087e108c4ab4099809e07741ce856f0c9217dc04c817501de04ec3d4843f02ed04ee2b786490bee192c2ff813b08461e520bac39d0ade19240ba8359069a085c21f842310d505d63d9885f06ce1cea077c1dd073a15bc324804f05ce07444b380ef0f521cb40ba80cb054e09f41584175937205d40bbc423124d03be0ee839d0ade192c31786490bee02644b381d105ce013c18789c706820624065842302ee26e43a286fa81330a7449a404f813215b402788fd011e0b52027c04f0ada03bc16a418b86820e3a08fc4f503aa126c35e857708f6038c25240ef813207741ce856f0ca2164c325862f0ada0c3407282e9011e10141a08613085e047c07788c9138e227c1a8837481df22e44e388c0809f026407789fb009e213c48782330cc6085c0dc80cb005a2432027c56d03ba026419380ef13f60e742b7831f064a23f402784770ca216840c587df0d96216a192c39d0ade192c2f6880b10ea1dcc1198cc303362522077c09903ba0e74077893b0dae15bc325862f061a0394047840503b30d044e3893281df15b416a81d9064a0c9c04c81dd073a15bc32585ff0c5e19442b6830d01ca0ba404784050682184c21789c7023e03bc1a8880f0dda2382077c5a10b260d1407789a0868b203c365895e864b0764193809903ba0e742b78345064a15bc32585ed10e608f40cd8cc2864b15bc32485f70c9617fc1928359042e13544ec884a86b31d2c239886e868b19242fb864b0c5e0c34072808f080a0d044e3830e83b30c9c04c81dd073a15bc32a859b0c9217dc328853f0ada0b542b6830d01ca0ba420283410c2610bc08f829d011e0d140ec835186be0d6c4ed41d980222572047c1d9011d0d162b684e300221d344ae899d104a0d7c2068383021a2e2a18fc8590e6e0c7c4a04327813215b417982d4864b217c10b895a80ab07540e68054863f11cc324430f8e96256c4ec88f88207236c43a40c18202040c060812a85e720d405ac19901690a764b1875313b2240204cc56d01320b520ddc4d90dd506761198663033706e4505418b86aa062a046c4d90119062e32585ed0c92128418f4099813204fe0ec81118c2e1a24187802c813315b4217811103ba0e742b7864b0c6e0264464819b0b1604fc443888d111e2224238832709f2) (q (ReplayFast.packedGroup 6 0x4c17482050511006e65a85e08027004c00d83b3004e0744173802b005e016622282a680570b9c0e883b1048d009e009801b07660b2c1678199012e014c20c802b08ce0ec417b866900de0e14150810103f6009c0c9402f8806006e00982cb059e06644a98053012e106402c840508ce1174017801b05ee19a406a401b859a02dc14f82a5059e0b2c2e183c500360bdc334861504aa05bc25a8093041d01662a2854f07f2170c35883c9097900be167819900a6106400982cb12a6025c152829f0546039c06c82f70cd2072c06a8255005e170c1d086c1004212dc10e89b30135004e16582cf059a06644a98053012e004c0e882e70192100c20c82a70a8e1544222805900a214e429981fb0bbe02fc1ea4059865a0164264858103f6155a064c01300a6106404b84a30065004e0298199012e0b3416782cb12a6032420c82f70cd206f41d0838b00b2021c2c0801280b30164404838a81930b2c16782cd0332254c0298097083200cc08180c903120cdc2c1836f07a22022064c0530832025c16582cf0332254c01982f7022e040c14f80e7080212d4064820e82631bfc3ac873302d61c2a080c20f0976130204bc053059a0b3c1658209040a07fc0c582f7033219a412a810107fe025c25385dd0396158a04bc1010bba072c1ab8097138218c423383a70eba026c098801d043a1f6c41889ad11be24f2098c66905ee04c41578174812f10642ee81cb06ae19044e085850b06073400983bd012e234a080c2f70cd2095420c826b080a06241fd858302020594256814882cb153c2a28165098e0f444e583c508d507a627b86768317081402982cb059e0b3414f82a30832100c05b82f704d60014334825503d205260a4818a83d312a425886c083172ebc54d837d176105d600287da829325ac3ae80ed1199014e1678053059606d2029c149041a080c0fe818b0c0205d441a8051007a014a0a4c2cf059607a417b818b000a19a416782cb0b220ba412a883502ea0524359816383f2058c129418b859e0b2c0c541e9859e0b2c102818b05d210d40e5814883c3001441880051356242c49e86ed119906d6281800505ee06d20ecc46b0bbe23620e6c32f074e0f3440483a48397001437741c384420efa0dac6690369064e0c98830837f23dc49682ef116d06f65768c7906fe31d20dac4e30939066616580048327315462f8225166d062e002844c82730014334406f85ee095403782b704e604e43a3418789f6266a0bbc43b1321057e28f830b05fa27520a4c403027706641534137875a0524122411182da057a04dc09b0fa90326064811081df0ea409487c306fa03ba09ac3c5014d04a657d8adb09ca2c1a088c44f0775040e1528405066e15142a789ff06e503be64a8c8d09ca3162070c36506220dec1ad40df89f61f4204dc43d12f50106016868906aa13cc33d81c50082001c0e6807f010e026c1d28cb881b718bc31b89c70b661842036c4f100d9034e2ac8634815b1aec2d340998ab20d82036c26d03e2134c4008248800b064c04c8005116610ec4554005832601b400280e100da02642ba864b0bda001405680d181a21e1421e88a681a310fc21d8782819b1a24016861701a6037c30540ad81ba00b40dc80ad087620e44e78880815b20dc4e7887e80db001416680cd013200142ba864b0c9201b40688135020a107c05640d18876102435385d4815b17fc2f680db10761fb4441821b0f4a06fc056810301a1036e2b28836819b026400285750c9618bc2f6863701b622c40f58471060204440de81c30f0a10f4066842b0efe0d0c224813b0c360e8a06dc0db0aea19542cd864b0bda037409480ee822310fc06d85750caa166c08885590252107c3c041298ab2107c06e82c50a7a227c0dc860e822310ec21f80db0aea19542cd864b0bda1e0c06e80ef83d2122441d40db8aea192c31b862f1116223421f84710602271c247877c8133036c002809901c31a2407081108133026443a855b0ae2192c2f6823d037209fc66880cb005a036e094809901b603bc43a82330ab615c432a859b0c9617fc0bb855b0ae2192c2ff87730ff20bbc16d824b067503be04c8005125e0b3404c80db10061dcc43a40db8252026406d800501de1f5c213887504fe156c2b8864b0bfe334409b81d881df1eac213847e81b702642ad800501b615c432586550bda166c46d82cd10e9036e04c855b000a062c494818701b603bc313418b8132062c49c855b0ade192c2f6800508560b34487887507b2196412f82388317026400280dd059a146c26688748133026420f800481b7061c06d413b8c22095c2f14099813204a616680048133001421381290132001420583550d1215b406e842b08be00b42ee81ca8253067404c40b581ba287204cc193025202d409d80990ab615c432485f7000a209c21588fd0fd6206c3fa83d904ee0ab2094c005042e102c21581e0813302d4002818b013221a43ba80dd0c4e05c40da4099816a062c04c855b0ae2192c32a859b0bfe24443df843d025217420c5c55b0ae2192c2f6833303ee062c20541cf8c6e0e3a09dc005084e04ec37b8217081504ee00284270276073c1a981e18ab615c4325856d08e20ccc10b834110860fbc2458847087621120e7c0dd039e06e428d41cf8ab608cc34f8870816b02d40c9c427000904461aa81cf0221) (ReplayFast.packedGroup 6 0x19442d0803a81c7038c23e872a81c70d2c26880b081a30da42fc40c587ae0e7c0bd40b9901a070442e40a7808a078a048c06700c6091203bc9f71aaa05fa03ac0910a0d01960e381d305ba284a028c005004b004c068802500fa13dc0328051031a19c4105406580fa09c41cd80fd0c66060409f40518aea192c0288075068218bc4e380d1004a13dc03e82e5092601940ab8123028a0c5c36681b90cb90196065806480eb03440288181004a15d432586370bda13dc2f081a30c4a0e7c1e1826f0c661b3410881b90bc621d407389cf025d014606880250aea192c3178627019601441a089c700cb13dc03e887501d61312028c0d1004a15b40d185e10786019420d80a700a101960d186270236100422f813b02d21ab418d80518c6633e4366402581a200940c68051068215d4325862f138e21d41fa881f08762052028c0d1004a06342ba8649197e192c0c28051023a10141f788a50c5e043409c8471135e079414a85290262218c207871480a30344012818d01fd009606882e500ea00a401283410832100c452869902a615bc1db81230c96076c3168144804b01d420c80d1084e0b9421180e300ca03bc03b80510bba10140128007017215142a780bb029101de0ed80a1020e08240af405181de01d420c88a501a2108c24288fd00ca15f403b8051074202e4345829100ea163c068842701961214172842311fa038c200856f0c9618bc2f68163135e271c0dc84b5096603140808061040e18fc2314101841e04a412f83810099031630386de81730dbc2e183d10d710146032850f0196109c172842301c615bc325862f02c626bc0dc805102060ea401980c500c101460f780510f7101de2be8419084607fc10482050a3e339469782fd020201dc05c81ab05220dba05cc50f098e151c19e8103075e02e2077c0750832034421382e50846121447e80e30ada138c08380ef0bba1a641b98039076a00ca083c1db014205a2077c56d00ea03442be80cb020e121421184e30a0610642b588a511fa10042b7896d0aaa192c148816306e603ba083c4850ada01d42c780d10846138c28184190ad6229447e854f0a92150c65d840512da032c2b7864b02c603be08382ed0a3e081c0778032820f034403a82e5114a15bc213810702650286050806080eb01d42ba83410c9618bc4e3813880eb01d407f811c81c7038c2e6407581a2019417285750c9618bc03a80ff0b9a04e44d789c703720d0420280070aa61ee209cc13910e903fe065810c80eb15d4325862f0c92229403a80ff0682121c21983f50d8e1ff2086c131021a198c4ee4025804a054a0a4c1ef098d041e1ce864b02c60fb432485f70c9617b436f83f5029220fc0838860826719242fb864b02661c4441e885f1402212a099c5ff0bda0fd409987f6804b0094202416390ea0fd466987f8829318dc1fa88750e1e1c4c4f68710827f08144e186af0d8504ee1ca8399034503f603e83890dce1b62050c0a119ad01d64d788750ee603f2014c18d05ea0f94277897704ea00a428f85cf00ea1a5a099c2130b961b42086c10d10d904c60988840824b192c2ba40d1800a004c09981250ab60342092c133024a285c2388333068215c432585ed0942079413f80d08267049450b8a150f46156c3c78972824b04cc27b87d7120e11841058145024a25f2099c13b026621d209dc8750ee61fc43b6855b0a22033c213870c82731dcc41641338ee604b2098c7730fe104be21d88ec825b04b421d843d0ecd04b6409843f0ec9044e1408112822307c4241410d8ee6208a083ca01109902fe24080be8207035c28441018b02044207fc9c70d06269207ec7f90cbe20aa073c233116503962f8832a81b321d4340890681ab21dc3ad852b121103261f884b8811f153c0478404818b163c235841908a502fe14681f28173063405c894c813f027c124409d8476178204cc3310131026e07f82bc813306a42e940978aa213a2049c0931146157446240938abe15844b240878cfe254a03fc10d081901be6a6824302a901660e2803f0c6201fc1dc8087025d014e4cf899b0132258201dc8e70b6e04b2009c2bf002500be1f286950555004e1658013059e04e2009c02f0596004c0ef81990076004c01782cb05ee014c16782cd0eba0b2c3ed81730bfa0782029c4ef0b161a1c12a83e5041a011e103853480770b2c1678199127900be16582cf000a19a400982cd0076265401782111152196a01dc2cb059e0014495843b124100be485875d119a05e42fe82da805713bc1f1891a802704fc16582cf039600ac0eb81c9054a1e44009402b85960b3c00981cb068e0b2c00282cf0026009e211844c80270b3c16581b50026083410181fd004e0ba407282a70e460f4c02840278026080c10382cd0072009c01582e700b226fa015c2cb059e0b34009820d040e080c0fe8005004e19a417b8039005e0a9c14587230176177c062819101fa00ac098402f859a014c009820d03fa160c017803d0266018404e81d8805f004c01382cd00a6083420c858500720efc1e083dd07861ac4202402b96fe2ecc0838c06804f0b2c16782cd0026083410181fd00760a8c03082fb008e00143348ce504a5004e00982e9004e074401582a70aa615342a380ac804f004c17482cf0596009c01589b5000a0bdc3348163027500ae0728012804f)))) (q (q (ReplayFast.packedGroup 6 0x1a4c0c081150029000e20e841f0002041c1348633083e00040838003028e09a40a183150dce0c842c08cfc8017070c0d14003801609a418a807d09ee000a005c41f08320c5427b807d01d6000e67e86328003106c1618001001600cc011856907ee081401b800b040a000c00b85690046002c102801f062a239404e8064803f00040058033004615a41fb801f006f000c04c401f802e002c0118569062a0fdc20c84050a4a052c03282010bc2028411d40178002107c0058033004615a41fb800d1392026400989f5080900361028003840605a2000c00b03a607c41fb8023000215a400581a9083a0c5427b8c9f000603e415e8309001a005c20182050832007c2808590803f15a401180f9057a13dc184841f083206540058201040a0c5464f841d0b221b6c27b80f5077214745fa824d04b6301200bc023000227242b4800303e203e415e84f70612005c6a68096801b13dc20f802301ae03ca001c001062a13dc011889906c6024429184190b2d000600580010a9215a40fc8205098500060058117196a000410182b50a320b6400182310231002e20f841b058613dc1fb800b080a0c5400f8089062a003401c83ad006e161c00182b5022d00de20c841d026d00361fb801f001a106439c80370ad21aea01bc7390a92355403b862b196a12ac1de401f801a0c5400f8037022e0be40818797017500de2be8269048209246aa8039008a0b6200fc4f7062a007c1048240803f00341fb845b043d003618a8023001600cc20e800d09c613c41368241003e0b0c08b85a50205007e2b483f7139206cc2418331080900360058419006610740118569062a0fdc27b85dd001a272464f8483036609041898136801b002c18a83f70afa05a4202803d013d002e27b800d00160c5401f8676801b00cc011856907ee00dc4e4801f001a06bc088400d803e008c01b89c9062a027c2018033001a010c241806d00462724019848306da0fdc0d5841902ba04d41074043801a008c01b89c9003e100c24085b4801b00342b48023057a00dc362816d06120be200fc037004615a411d84030026178400f4037801a0c5404f840308320aa420382d7062209e401b804300420c8c33b8d4904ce03dc05785c5086e067c0d082d91aaa0bfa021c3f70086028c08b80ad82da1652051c56907ee105c1b88cb5022e275415a80030615010e2b48043082e32d408b82b505b2000c022c24d0615010e2a48569082a045c15a8043098d0036006841900fa03ec18a824919be055418c80a2801b003407c80c68067145c0788419062a075420e840313c60b0c0dd859080470a1c146828f015a00cc27b8625008a107c08e802301d20cd42f04033883e02b4019828f051a0a1c1fb8045023a03a409c85a8815b02b4146828f0276018c4a5413b88320a340568287062a106c20181e909ee145c2ee86470b2e1fec04840ad851a0112019c28d0066011618a83f709ee01ec4de80450ced00ce2a683150066327a052c29710ed00ce20c828f051a15342b4831507ee0c740528023083e00cc0568194814b14940cb403380660d2418e841f0bc20652019c28d083e106c10182b3051e0a1c13e856907ee19bc19a8405083a105c06580a5040a00cc4a98575199e0a6442e4139851e059c30e85fa813f00e404f806081e70fdc2028419062a01f40a886270bb604ac68a80a301e60ef209bc26d0b21039607282508267082401941318372073a097c21311ed04a64fe8058824f004c436411b939e23da086c9af10e9041e00982d4805f13bc01740e38d12038a049c39d012503ce27b8136805f162c01740f18af6041a073c5750c9617b408088dc806b162401a4011858e10ba007c011001e0b12070c1bf05ee2eca061c4dd01b9030616180248117022c28340b7816e030c06040dd8e560d54344808e81b30f9c66b40d586f2276c1f284190cda05841d0803901c102f6175807d017a169a063c01301d10296052858d078d031611585ef0bcd02f60ab8211028102ce14085750d02215c084404d809a11640794087842617ac699828105d6169c366821104be0b7c078812302e202f201ac1d5130e136c0638035134e02cc083822f062a021c11f80350f82136c06384f508f6124405985b501aa27e406240d5847e1f0424881d501b903160ff820918920934637403589ea00d418a810c806b1f04248846d03aa015411f80c709ea033401680130aea19442d0864b0c6e032c01a80e701b2031406a40e7806a036406a80e701be1d544818a0d10e504362c381078a92031c11f84970a06045c081c2091a350406109819b139d03fe2c68a0281bb06c428140d180161b8a054c3f50c7902860938632801301442b3800880df183c36440478236011a004c051090a15b427780090a9e01bc312850f080901be1a0856d090a0144004846d0895002626982c303e2028425f834f06ae0d243528339083e0024332857f02d2045c01c806e8013004c277808113620d8c00480610956083a050c4d303e202842a58553067202a402e40a189a607c40bf84ef035a101406e80d102d20e4405040d1835a134c0f8817f09de18942aa866501a20cd43368349067e0dac22f40a98b7202a207ec58f045d031628680c509cd03ae0ac80eb02ad03be1cb8006802b0ff431c8015082d03ae0ad80a281ab03543ec40e78ade) (q (ReplayFast.packedGroup 6 0x741a0867703721a3a007c07d05d617b431784f7019613140dc8677004207141a089c703721b341368269120a003c46a40318aea192c3178013021a06e431b8875001211c44e38341071e285a004c0c1002600cc01880090aea1dcc328865510ee16842cd803b8b5e097428a40338066004c42a40338ee600c60188033010e1ffa019c03100261f743f985750c92011420c8919002e11c44014031801215d432a859b0ffa20bc016c26305e1005e2ac80c8801300b409284ef0026002400b83f507ca21d406d84f9005d002600d808d09de0024092862f0066109c1f2842100620d040b0866d01aa015c0a782f50bba32ba019c01300121f8c2428045087623dc23780968063271c24f402d806200b40e08045087a1db2018c013090a011421e80650ebd00b6009806e8057006c00240278afa19dc3358154804b10bc00dc4290036106c02280250846009c009802b0242024c2b7864b0bda00ec020402b8036108c0138051004a1bda013c027004b108c061801b008a00b402880aa803f242c43c89a3106217244d5401b8856108c00d80cb006615d432585ed0026007c022401b869e10141fd85530a9e152c009804313fa00940e280450c4a00cc1618423008200ac2ba864b0bda10a42c885870876006c01e8a13046a1a72015c34f004a0f8c02e84e1008e012c1a7802509c2011c009804300560f8c20d80d1080200fc0be803100e209b4297821f010625bc101805a8063138420d842900b200ac00980311a42114405381f1041d011e2a5857b02d2011c202404b880a32d42a2855300b616e4035404388460d3c01280330aea192c2ff85ed010e1894009886d001601dc47b80cb037210142ee80bd0a9e154c0e28079000e07b43cc403d80260d3c20d800b00ee032c0dc8007008601ec025403b8196007a00dc04508761bdc00d812c8067108c2148045005b10ec4ca40258852108c01284f308ae00942148045002613dc21184ef02ee10ec410886d03820b0c03982651255009627984f70846021c02f401f8876002a002c02d000a007c00980250082032c1aa84f303721dc42bc856f0c9619442f685a1007a0a6c43a803b10e500b601280dd040a0016012804f004a007c009808d000a21dc04c819d11090016002802d006611e403480df087e16b2034c0a110e900b623c85790ade19442d0864b0bda00b4034809d0a1902860ce8474813b032c1ec800a80d30014019c03300d1007e01284d910fa009426c801f0161009600282d10146028404e802511fe20a435480a5113a192c172818d019617fc0a981230f4a267a051c025014502ae21d8988814b22fc3e683670ea1028601280a10147021c4c440a1814200de0c6858f05c613dc01b86ad00fa16a433589e90a4e19da050c09d004a22fc3e6827f0ab6334406784270ea10276165802510e1021e21d80448047273c10981b900450136026808681331e2c01640979306005c40e4095933e13ec4d04091932e061c4cc404d81960132046c08d008a10ec2128946811b004c42e8953011a286c4a785750c9618bc4a889c7068211c4009860f026202e2046c95301ce004c42e408b80721adc0ac40898bea182423583cf05c20ef2034c4f30c2e03340168355025100f601e8876806b13b426b8035040208a201ac4ed09ae162429a8035071a0d2c3a18666806b022403484ed09ae162429a83a709da135c1bb80350d42288400f8404811313b42c484cb06aa167426b84950a5a00d4045808f119501de08d886c80e721b44c6882100db031447b4065942e1dcc463405f9312005c411401585ea173c00a40598ee20d5404684d9140e038c06e8031085d013605e860305890116022898100b210a44a24045808a013402c894508460d72026c04d12ea01644a2804f083606e4374806c809b01343b98818809b01344ba8059128a108c4b8805500bd013602c8945084625c430780c1124606e41ae86cd04be09b4026897e80bf10fc3de405980b22604216805e80b3017c163801310ce15b402f88af00b208cc4ba81b90199017e00988670e82017c4c080650f7a033c2ba864b0bda084c478406d8bca23c2032c0651246017c4c0801310ce01b40dc804f12ea1dcc50f881880db017c4c0801310ce15d432585ed00d9019602f898100261d04433837900ca25c41ae8073037215d40f381090c96032c29d862f045a0d04246835512e901ce02789750ee615d440c86550b3602aa032c05f13021d044b985730caa166c03287bd02e6093c09e406580be260400989730ae6192c2f6886700ca25d402781b900db273c478406580be26044b985730c96004c43383f5103202cc478405f85a61074164842512e2248c3a08955115e0254478405980a22602022c01310cd010e217805f01dd00f608980a4806f01f434c403385c603c407e4023819602f200fc35509e6190c06e834b00b1005e02882c3002e01443b9801f020a0b0420f842b01a621b442a886310ba15c432885a10a4221dc004887306be0694433401f8ee6004c436871510aa15d432a859b04c2167a00bc0170ee6004c3bc401b80261dcc43640178ee610fc093401589de2742005c12f10d9000e18a80031432005c27b841b0832005407f8403000601cc03e800a802f107c20e8001020d005620e8003083e000420c8403020e15242a0801b0b52) (ReplayFast.packedGroup 5 0xd54047800f00aa208c0038499131e06e4036400f800a24b436e8265023e208a005c7c7001a00140008a1100061b6c21c80cf087e256400585f30b46043c07689e48017033c005400d885a0002004c4250001001e26d8000800b0b4c000c00900460024002800105260042000c00d001e0004140804d0372001a007c00f002a0b440018024800b004c0024015884e0052001c41d00121074009801700060042003c599000d005e0ee8021083a013c0044015802a005c00e86b905860b940c6801f002610942c78029031e0f84045815f0031007e21280370011007600b8015015a147a00cc22f0021005e212800904d2004c21282e50412081c0b480fd002100562128009808a10f400440018002268a008c001003d003e000893c801b0004485400980021f6a003c0011355001643c8001800215d432580050026285c2f6800502022852000c0050002231a002c00505d613dc03e80070c6608041234007802a001417584f7016a001c1ab801b00120034366809f041205a2004c011000e087c1ff81b2800b339400d8005000e0d5c1a480190c8e00fc00a80110aea192c2f6800f0056273c10981b9019600742ed8a210012005c2aa4009801215fc095860c802f005401f857508320004011864908da005c022401d8b1613bc0f680bf036e152401780750d1a0222007c023001e00fc0118009000224cc2ba86550b3600b200cc03f002a001c1ab8023003615d432a859b0c9617b4004801300020064033806301021afc355869b084e26c4024827b00c2084c33a86e100fe089a008c011003a00bc0008023003600142b38569011a13e40294011803600142b4856d0021007600d80050ace008c000856d09c6140c00e82bb0572313c12c8c7a803b02540484017802e2582003c007023a032c011800100561a0447f4007800e00560228023000202aa003c031000e0bac27b807d034618941ef8183004e0e12003c4270036001404680330076162c27783e502c219b406a80d9084200e40a7814d0742001c0998405002a0bd400e81ed051a151404d403b807a00ec0118001105100ee0118001001224cc2ba86550b3619442d0803a807f008c00088fe807b008c0074033804615d432885a1001200043f086bf0d3626c41eb8c990dc100c60dc8023000215d432585ed0056273c47f402b8046004c00088708047013c010c20501b9003e00089a080130b0c0154001806215d432585ed001e17fc0048023008a192421e8021002e01442ba864b006217fc2f68009004600043db4021808a10f423887d6801f00c400485750c9619442d086550b36285427b82eb00fa003c2ee8691038a))) (q (ReplayFast.packedGroup 2 0x162449682a901ca03b441185bf09e21f1c65482eb037e0bdc05b89f0800f004c436800b000e26240078005068224b400881b90382208c02688f6802318a447b400f800a264c0038989125a21b40078823015209941fa860504ba0c0a007c00b05d601f42f081a30786021408581a6800f002c43689930dba) (q (ReplayFast.packedGroup 1 0x2400d8001085a0004002800700160d0400189590e920b2426f88b70a0a03b4070400b8002004c4368007001a279400080050e92000c4ac80351312) (ReplayFast.packedGroup 0 0x10e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20414 : (runProg 6 (evenMask 217) (s20414,get4 s20414 0) p20414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h23 h28 h30 h46 h52 h63 h64 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s20414 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5241,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z6260,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7441,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3613⟩,⟨⟨(R u71 Z318 71),(R Z5424 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z6729 u52 52),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2548 121),(R Z7806 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4054⟩,⟨⟨Z543,(R (R Z5577 u93 93) u117 117),Z543,Z543⟩,⟨Z1614,Z6877,Z1614,Z1614⟩,Z2857,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z787,(R (R (R Z5837 u63 63) u109 109) u127 127),Z787,Z787⟩,⟨Z1831,Z7145,Z1831,Z1831⟩,(R u126 Z3201 126),Z4957⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5296,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z6400,Z1076,Z1076⟩,⟨(R u108 Z2275 108),Z7514,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3716⟩,⟨⟨(R u71 Z367 71),Z5476,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 Z1325 92),Z6766,(R u92 Z1325 92),(R u92 Z1325 92)⟩,Z2632,Z4246⟩,⟨⟨(R u108 (R u92 Z591 92) 108),(R Z5630 u109 109),(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨Z1656,Z6937,Z1656,Z1656⟩,Z2916,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5861 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,(R Z7200 u52 52),Z1888,Z1888⟩,Z3335,(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5326 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,Z6484,Z1124,Z1124⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z7610 u52 52),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3830⟩,⟨⟨(R u65 Z427 65),(R Z5499 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1423 92),Z6805,(R u92 Z1423 92),(R u92 Z1423 92)⟩,Z2662,Z4450⟩,⟨⟨(R u46 Z665 46),Z5675,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1712,Z7042,Z1712,Z1712⟩,(R u121 Z2954 121),(R (R (R Z4882 u63 63) u109 109) u127 127)⟩,⟨⟨Z882,Z5996,Z882,Z882⟩,⟨(R (R u102 Z1976 102) u110 110),Z7275,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z3417,Z5037⟩⟩,⟨⟨⟨Z189,Z5387,Z189,Z189⟩,⟨(R u23 Z1184 23),Z6600,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R u108 Z2487 108),Z7705,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3982⟩,⟨⟨(R u106 Z482 106),(R Z5553 u93 93),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u126 Z1539 126),Z6832,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u84 Z2711 84),Z4684⟩,⟨⟨(R u71 Z740 71),(R (R Z5806 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1787 u3 3) u39 39),Z7082,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u57 Z3034 57),Z4922⟩,⟨⟨Z910,Z6124,Z910,Z910⟩,⟨(R u102 Z2067 102),Z7398,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3489,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5252,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z6292,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z2207,Z7461,Z2207,Z2207⟩,Z3619⟩,⟨⟨(R u71 Z324 71),Z5434,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1270 121),Z6737,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7815 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4092 u109 109)⟩,⟨⟨Z548,(R (R (R Z5585 u63 63) u93 93) u127 127),Z548,Z548⟩,⟨(R u92 Z1633 92),Z6888,(R u92 Z1633 92),(R u92 Z1633 92)⟩,Z2878,(R Z4780 u117 117)⟩,⟨⟨Z798,(R (R Z5842 u63 63) u127 127),Z798,Z798⟩,⟨Z1845,Z7155,Z1845,Z1845⟩,(R u126 Z3301 126),Z4961⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5302 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,Z6420,Z1088,Z1088⟩,⟨(R u108 (R u106 Z2282 106) 108),Z7547,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3757⟩,⟨⟨Z387,(R Z5482 u109 109),Z387,Z387⟩,⟨Z1341,Z6782,Z1341,Z1341⟩,Z2642,Z4288⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5634 u117 117),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u1 Z1672 1),Z6964,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2924,(R (R (R Z4825 u63 63) u93 93) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1953 102),Z7240,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3351,Z4986⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5334 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,Z6508,Z1128,Z1128⟩,⟨(R (R Z2448 u109 109) u127 127),Z7617,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3858⟩,⟨⟨Z436,(R (R (R Z5505 u63 63) u117 117) u127 127),Z436,Z436⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6810,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,Z2693,Z4506⟩,⟨⟨Z684,(R Z5694 u117 117),Z684,Z684⟩,⟨(R u106 (R u102 Z1743 102) 106),Z7050,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R u121 Z2958 121),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),Z6012,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2013 71),Z7293,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3427,Z5042⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5397,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1219 84),Z6664,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2499 108),Z7711,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3998⟩,⟨⟨Z487,(R (R Z5560 u93 93) u109 109),Z487,Z487⟩,⟨(R u126 Z1545 126),(R Z6837 u52 52),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R Z2741 u54 54) u61 61),(R (R (R Z4720 u63 63) u117 117) u127 127)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1794,Z7100,Z1794,Z1794⟩,(R u121 Z3060 121),Z4932⟩,⟨⟨(R u23 Z935 23),Z6180,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u102 Z2072 102),(R Z7409 u52 52),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3547,Z5213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5284 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z6308,Z1023,Z1023⟩,⟨(R Z2213 u44 44),Z7469,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3651⟩,⟨⟨(R u71 Z331 71),(R Z5439 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1282 u93 93),(R Z6746 u52 52),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2589,(R Z7825 u52 52),Z2589,Z2589⟩,Z4114⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5597 u63 63) u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1640,(R Z6899 u52 52),Z1640,Z1640⟩,(R (R Z2901 u52 52) u54 54),Z4794⟩,⟨⟨Z805,Z5850,Z805,Z805⟩,⟨(R u108 Z1853 108),(R Z7165 u52 52),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z3315 u127 127),(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5312 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z6440,Z1108,Z1108⟩,⟨(R u46 Z2296 46),Z7571,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3780⟩,⟨⟨(R u1 Z401 1),Z5488,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1365 u28 28),(R Z6791 u52 52),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2647,Z4306⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5640,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),Z6985,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2928,Z4835⟩,⟨⟨(R u65 Z853 65),Z5960,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1962 102),Z7258,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z3357,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5344 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z6528 u52 52),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R Z2452 u127 127),Z7635,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3862⟩,⟨⟨(R Z462 u42 42),(R (R Z5513 u93 93) u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z6815,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,Z2698,Z4610⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u102 Z1750 102),(R Z7066 u52 52),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u121 Z2962 121),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R u84 Z901 84),Z6048,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2021 71),Z7325,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3437,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z5407 u63 63) u127 127),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1223,Z6708,Z1223,Z1223⟩,⟨(R u57 Z2512 57),(R Z7725 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4022⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u23 Z1555 23),(R Z6861 u52 52),(R u23 Z1555 23),(R u23 Z1555 23)⟩,(R u126 Z2813 126),Z4734⟩,⟨⟨Z758,(R (R (R Z5822 u63 63) u109 109) u127 127),Z758,Z758⟩,⟨Z1814,(R Z7116 u52 52),Z1814,Z1814⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4944 u109 109)⟩,⟨⟨(R u84 Z952 84),Z6200,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2095 57),Z7418,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3568,(R (R Z5221 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1041,Z6356,Z1041,Z1041⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z7486 u52 52),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3663⟩,⟨⟨(R u71 Z363 71),Z5447,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6753,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2610 u122 122),Z4230⟩,⟨⟨(R u92 Z584 92),(R (R Z5624 u63 63) u127 127),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1649 92),Z6916,(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2910,Z4800⟩,⟨⟨Z809,Z5854,Z809,Z809⟩,⟨(R u108 Z1861 108),Z7189,(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z3321,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5320,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,Z6460,Z1116,Z1116⟩,⟨Z2310,(R Z7603 u52 52),Z2310,Z2310⟩,Z3805⟩,⟨⟨(R u65 Z418 65),Z5494,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1374 92),Z6795,(R u92 Z1374 92),(R u92 Z1374 92)⟩,Z2658,(R Z4402 u93 93)⟩,⟨⟨Z654,(R Z5647 u117 117),Z654,Z654⟩,⟨(R u65 Z1701 65),(R Z7014 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2945 57),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨Z864,Z5976,Z864,Z864⟩,⟨(R (R u102 Z1971 102) u110 110),Z7269,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z3376,(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z5358,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z6580,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u46 Z2469 46),(R Z7671 u52 52),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3868⟩,⟨⟨(R u106 Z476 106),(R Z5525 u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1461,Z6822,Z1461,Z1461⟩,(R u84 Z2705 84),Z4654⟩,⟨⟨(R Z704 u110 110),(R (R Z5801 u63 63) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 Z1758 106),Z7075,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u57 Z3021 57),Z4901⟩,⟨⟨(R u84 Z905 84),Z6068,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2047,Z7370,Z2047,Z2047⟩,Z3469,(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5417 u63 63) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1228,Z6717,Z1228,Z1228⟩,⟨(R u121 Z2535 121),(R Z7789 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4034 u117 117)⟩,⟨⟨Z535,(R Z5572 u93 93),Z535,Z535⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z6867 u52 52),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,Z2825,Z4745⟩,⟨⟨Z777,(R (R Z5832 u109 109) u117 117),Z777,Z777⟩,⟨Z1818,Z7123,Z1818,Z1818⟩,(R u108 (R u92 Z3117 92) 108),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z6240,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7432 u52 52),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3574,(R (R Z5231 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5243 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z6268,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7442 u52 52),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3614⟩,⟨⟨(R u71 Z319 71),(R Z5425 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),Z6732,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2556 u117 117),Z7809,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4058⟩,⟨⟨Z544,(R (R (R Z5580 u63 63) u93 93) u127 127),Z544,Z544⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6881 u52 52),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z4768⟩,⟨⟨Z788,Z5838,Z788,Z788⟩,⟨(R (R Z1842 u44 44) u52 52),Z7147,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u126 Z3203 126),(R Z4958 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5297 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,Z6404,Z1077,Z1077⟩,⟨(R u108 (R u106 Z2279 106) 108),Z7515,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3742⟩,⟨⟨(R u71 Z368 71),Z5479,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 Z1326 92),Z6779,(R u92 Z1326 92),(R u92 Z1326 92)⟩,(R Z2634 u52 52),Z4266⟩,⟨⟨Z599,(R (R (R Z5631 u63 63) u109 109) u127 127),Z599,Z599⟩,⟨Z1659,Z6939,Z1659,Z1659⟩,Z2920,(R Z4814 u93 93)⟩,⟨⟨(R u1 Z821 1),(R (R Z5862 u63 63) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1893 u5 5) u38 38) u39 39),Z7219,(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R (R Z1893 u5 5) u38 38) u39 39)⟩,Z3337,(R Z4983 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5328 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,(R Z6488 u52 52),Z1125,Z1125⟩,⟨Z2401,Z7611,Z2401,Z2401⟩,Z3833⟩,⟨⟨(R u65 Z428 65),Z5500,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6806,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,Z2663,Z4458⟩,⟨⟨Z679,(R (R Z5679 u63 63) u127 127),Z679,Z679⟩,⟨Z1715,Z7045,Z1715,Z1715⟩,(R u121 Z2955 121),Z4883⟩,⟨⟨Z884,Z6000,Z884,Z884⟩,⟨(R u71 Z2007 71),(R Z7276 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3422,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5389 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u23 Z1191 23),Z6620,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨Z2489,Z7707,Z2489,Z2489⟩,Z3986⟩,⟨⟨(R u106 Z484 106),(R (R Z5555 u93 93) u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1541 126),Z6833,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2713,Z4686⟩,⟨⟨(R u71 Z742 71),(R Z5807 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1788 u3 3) u39 39),Z7084,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u121 Z3046 121),Z4928⟩,⟨⟨Z915,Z6128,Z915,Z915⟩,⟨(R u102 Z2068 102),Z7400,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3503,(R (R Z5207 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5254 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1015 84),Z6296,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2209,Z7463,Z2209,Z2209⟩,Z3620⟩,⟨⟨(R u71 Z326 71),Z5436,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),Z6740,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7817 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4096⟩,⟨⟨Z551,(R (R (R Z5586 u63 63) u93 93) u127 127),Z551,Z551⟩,⟨(R u92 Z1637 92),Z6890,(R u92 Z1637 92),(R u92 Z1637 92)⟩,Z2888,Z4782⟩,⟨⟨Z799,(R (R Z5846 u63 63) u127 127),Z799,Z799⟩,⟨(R u108 Z1846 108),(R Z7156 u52 52),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u126 Z3304 126),(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5303 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6424,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z7550 u52 52),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3760⟩,⟨⟨(R u1 Z389 1),(R (R Z5484 u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z6785,Z1358,Z1358⟩,Z2644,Z4292⟩,⟨⟨Z626,Z5636,Z626,Z626⟩,⟨(R u1 Z1675 1),(R Z6969 u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2925,Z4832⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1954 102),Z7241,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3352,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z87,(R Z5335 u93 93),Z87,Z87⟩,⟨(R u23 (R u7 Z1132 7) 23),Z6512,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R Z2449 u109 109),(R Z7621 u52 52),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3859⟩,⟨⟨Z440,(R (R Z5507 u63 63) u127 127),Z440,Z440⟩,⟨(R u92 (R u84 Z1431 84) 92),Z6811,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,Z2694,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z689,Z5695,Z689,Z689⟩,⟨(R u102 Z1744 102),(R Z7051 u52 52),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u121 Z2959 121),Z4889⟩,⟨⟨(R u84 Z894 84),Z6020,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2016 71),Z7298,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3428,(R Z5043 u117 117)⟩⟩,⟨⟨⟨Z247,Z5398,Z247,Z247⟩,⟨(R u84 Z1220 84),Z6672,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2504 u110 110),Z7712,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z4002⟩,⟨⟨Z493,(R (R Z5561 u93 93) u109 109),Z493,Z493⟩,⟨(R u126 Z1546 126),Z6838,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2744 u54 54) u61 61),Z4722⟩,⟨⟨(R u71 Z749 71),(R (R Z5816 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1805,Z7102,Z1805,Z1805⟩,(R Z3069 u127 127),Z4934⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z6184,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z2076,Z7412,Z2076,Z2076⟩,Z3563,Z5215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5285 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1025 23),Z6316,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R Z2214 u44 44),Z7471,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3656⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5440,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1288,Z6749,Z1288,Z1288⟩,⟨Z2598,(R Z7830 u52 52),Z2598,Z2598⟩,Z4190⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5619,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u92 Z1643 92),Z6904,(R u92 Z1643 92),(R u92 Z1643 92)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4796⟩,⟨⟨Z806,(R (R Z5851 u63 63) u127 127),Z806,Z806⟩,⟨Z1857,(R Z7170 u52 52),Z1857,Z1857⟩,Z3317,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5314,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1109,(R Z6444 u52 52),Z1109,Z1109⟩,⟨(R u46 Z2299 46),Z7580,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3783⟩,⟨⟨(R u1 Z402 1),(R Z5490 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u92 Z1370 92),Z6792,(R u92 Z1370 92),(R u92 Z1370 92)⟩,Z2651,Z4322⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5642 u63 63) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1695 65),Z6989,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2929,Z4836⟩,⟨⟨(R u65 Z854 65),Z5964,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1963 102),(R Z7263 u52 52),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3372,Z5024⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5345,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z6532,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7636,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3863⟩,⟨⟨(R u106 Z470 106),(R Z5515 u93 93),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z6816 u52 52),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R u84 Z2699 84),Z4614⟩,⟨⟨(R Z701 u110 110),(R (R Z5707 u63 63) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u106 Z1753 106),Z7069,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u121 Z2963 121),(R Z4894 u117 117)⟩,⟨⟨(R u84 Z902 84),Z6052,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2022 71),Z7336,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3441,(R Z5051 u117 117)⟩⟩,⟨⟨⟨Z287,(R (R Z5411 u63 63) u127 127),Z287,Z287⟩,⟨Z1224,Z6713,Z1224,Z1224⟩,⟨(R u57 Z2515 57),(R Z7774 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4026⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5566 u93 93),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u23 Z1558 23),Z6862,(R u23 Z1558 23),(R u23 Z1558 23)⟩,(R u126 (R u102 Z2815 102) 126),Z4736⟩,⟨⟨Z770,(R Z5826 u109 109),Z770,Z770⟩,⟨Z1815,Z7120,Z1815,Z1815⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4945⟩,⟨⟨Z958,(R Z6228 u52 52),Z958,Z958⟩,⟨(R u57 Z2099 57),Z7420,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3569,(R Z5222 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5292,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z6360,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z7493,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3665⟩,⟨⟨(R u71 Z364 71),Z5448,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6755,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2611 u122 122),Z4232⟩,⟨⟨(R u108 Z587 108),(R Z5625 u109 109),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u92 Z1650 92),Z6923,(R u92 Z1650 92),(R u92 Z1650 92)⟩,Z2911,Z4806⟩,⟨⟨Z810,(R (R Z5856 u63 63) u127 127),Z810,Z810⟩,⟨(R u108 Z1862 108),Z7191,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3323,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5321,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,Z6468,Z1118,Z1118⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7605,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3823⟩,⟨⟨(R u65 Z421 65),(R Z5495 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1376 92),Z6799,(R u92 Z1376 92),(R u92 Z1376 92)⟩,Z2659,Z4422⟩,⟨⟨(R u46 Z656 46),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1703 65),(R Z7020 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2946 57),Z4871⟩,⟨⟨Z871,Z5980,Z871,Z871⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z7270 u52 52),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3412,(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z5360,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1148 7) 23),Z6584,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7672,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3875⟩,⟨⟨Z478,(R Z5526 u93 93),Z478,Z478⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6827 u52 52),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u84 Z2707 84),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u71 Z733 71),Z5802,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,Z7077,Z1765,Z1765⟩,(R u57 Z3022 57),(R (R Z4902 u63 63) u127 127)⟩,⟨⟨(R u84 Z906 84),Z6100,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),Z7377,(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,Z3470,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5418 u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1232 u87 87),Z6718,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u121 Z2541 121),(R Z7796 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4038⟩,⟨⟨Z538,(R (R Z5573 u93 93) u117 117),Z538,Z538⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z6872 u52 52),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,Z2826,Z4746⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R (R Z5833 u109 109) u117 117),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1819,(R Z7126 u52 52),Z1819,Z1819⟩,(R u126 Z3195 126),(R Z4952 u93 93)⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z6244,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7436,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3579,(R Z5232 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5244,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z6272,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7443,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3615⟩,⟨⟨(R u71 Z320 71),(R Z5428 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z6733,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2560,(R Z7810 u52 52),Z2560,Z2560⟩,Z4064⟩,⟨⟨Z546,(R (R Z5581 u93 93) u117 117),Z546,Z546⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6882,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),Z4769⟩,⟨⟨Z796,(R Z5839 u117 117),Z796,Z796⟩,⟨(R (R Z1843 u44 44) u52 52),Z7149,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u126 Z3208 126),Z4959⟩⟩,⟨⟨⟨Z35,(R Z5299 u117 117),Z35,Z35⟩,⟨Z1079,Z6408,Z1079,Z1079⟩,⟨(R u108 (R u106 Z2280 106) 108),Z7517,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3750⟩,⟨⟨(R u71 Z369 71),(R (R Z5480 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 Z1328 92),Z6780,(R u92 Z1328 92),(R u92 Z1328 92)⟩,(R Z2635 u52 52),Z4278⟩,⟨⟨Z609,Z5632,Z609,Z609⟩,⟨(R u1 Z1663 1),Z6943,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2921,(R (R Z4818 u93 93) u109 109)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z7220,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3339,Z4984⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5332 u93 93) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1126,Z6492,Z1126,Z1126⟩,⟨Z2402,Z7613,Z2402,Z2402⟩,Z3835⟩,⟨⟨(R u65 Z430 65),Z5501,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1426 92),Z6807,(R u92 Z1426 92),(R u92 Z1426 92)⟩,Z2664,Z4478⟩,⟨⟨Z680,(R (R (R Z5686 u63 63) u109 109) u127 127),Z680,Z680⟩,⟨Z1728,Z7046,Z1728,Z1728⟩,(R u121 Z2956 121),Z4884⟩,⟨⟨(R Z888 u20 20),Z6004,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u71 Z2010 71),(R Z7285 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3424,Z5040⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5390 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1197,Z6636,Z1197,Z1197⟩,⟨(R u108 Z2497 108),Z7709,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3990⟩,⟨⟨(R u106 Z485 106),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u126 Z1542 126),Z6834,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2735,(R Z4710 u117 117)⟩,⟨⟨(R u71 Z745 71),Z5809,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1790 u3 3) u39 39),Z7096,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,(R u121 Z3058 121),(R Z4929 u109 109)⟩,⟨⟨Z917,Z6136,Z917,Z917⟩,⟨(R u102 Z2070 102),Z7402,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3505,(R Z5208 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5257 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z6300,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R Z2210 u44 44),Z7465,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3642⟩,⟨⟨(R u71 Z327 71),Z5437,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),Z6741,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7821 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4098⟩,⟨⟨Z557,Z5592,Z557,Z557⟩,⟨(R u92 Z1638 92),Z6892,(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z800,(R Z5848 u117 117),Z800,Z800⟩,⟨(R u108 Z1849 108),(R Z7161 u52 52),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u126 Z3305 126),Z4963⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,Z6428,Z1103,Z1103⟩,⟨(R u108 (R u106 Z2284 106) 108),Z7558,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3763⟩,⟨⟨(R u1 Z392 1),(R Z5485 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z6786,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2645,Z4294⟩,⟨⟨(R Z646 u93 93),(R (R Z5637 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1689 65),Z6970,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2926,Z4833⟩,⟨⟨(R u65 Z849 65),(R (R Z5872 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1957 102),Z7243,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3353,Z4988⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5337 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z6516,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7624,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3860⟩,⟨⟨Z446,(R (R Z5508 u63 63) u127 127),Z446,Z446⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6812,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,Z2695,(R Z4590 u109 109)⟩,⟨⟨Z692,Z5696,Z692,Z692⟩,⟨(R u106 Z1746 106),Z7059,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 Z2960 121),(R Z4890 u117 117)⟩,⟨⟨Z897,(R Z6024 u52 52),Z897,Z897⟩,⟨(R u71 Z2018 71),Z7300,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3433,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5402 u63 63) u127 127),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u84 Z1221 84),Z6680,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2507,Z7713,Z2507,Z2507⟩,Z4014⟩,⟨⟨Z503,(R (R (R Z5562 u93 93) u109 109) u117 117),Z503,Z503⟩,⟨Z1553,(R Z6854 u52 52),Z1553,Z1553⟩,(R u126 Z2809 126),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5817 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1808,(R Z7105 u52 52),Z1808,Z1808⟩,Z3071,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u84 Z945 84),Z6188,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2081,Z7415,Z2081,Z2081⟩,Z3564,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5288 u109 109) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,Z6348,Z1032,Z1032⟩,⟨(R u108 Z2220 108),(R Z7472 u52 52),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3658⟩,⟨⟨(R u71 Z361 71),(R (R Z5442 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1296,Z6751,Z1296,Z1296⟩,⟨(R Z2607 u122 122),(R Z7832 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,(R Z4198 u93 93)⟩,⟨⟨Z573,(R Z5621 u117 117),Z573,Z573⟩,⟨(R u92 Z1644 92),Z6906,(R u92 Z1644 92),(R u92 Z1644 92)⟩,Z2905,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z807,(R (R Z5852 u63 63) u127 127),Z807,Z807⟩,⟨(R u108 Z1858 108),(R Z7172 u52 52),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z3318,(R (R Z4971 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5318,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,Z6448,Z1110,Z1110⟩,⟨(R u46 Z2302 46),Z7581,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3789⟩,⟨⟨(R u1 Z405 1),Z5491,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u92 Z1372 92),Z6793,(R u92 Z1372 92),(R u92 Z1372 92)⟩,Z2655,Z4344⟩,⟨⟨Z652,(R Z5643 u117 117),Z652,Z652⟩,⟨(R u65 Z1698 65),(R Z6990 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2930,(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z5968,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1966 102),Z7265,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3373,(R Z5025 u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z5351 u63 63) u127 127),Z141,Z141⟩,⟨(R u23 (R u7 Z1143 7) 23),Z6572,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2454,(R Z7658 u52 52),Z2454,Z2454⟩,Z3864⟩,⟨⟨Z472,(R (R Z5517 u93 93) u117 117),Z472,Z472⟩,⟨(R u92 Z1443 92),Z6817,(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u84 Z2702 84),(R Z4624 u109 109)⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z7071,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),Z6056,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2023 71),Z7346,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3443,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1226 84),Z6715,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2516 57),(R Z7780 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4028⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z5568 u93 93) u117 117),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R (R Z1600 u87 87) u93 93),Z6864,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R u126 Z2816 126),(R Z4737 u93 93)⟩,⟨⟨Z771,(R (R (R Z5827 u63 63) u109 109) u127 127),Z771,Z771⟩,⟨Z1816,Z7121,Z1816,Z1816⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4946⟩,⟨⟨(R Z969 u87 87),Z6232,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2105 u42 42),(R Z7421 u52 52),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3570,(R Z5229 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5293,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6368,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z7494,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3689⟩,⟨⟨(R u71 Z365 71),(R (R Z5453 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u92 Z1316 92),(R Z6762 u52 52),(R u92 Z1316 92),(R u92 Z1316 92)⟩,(R Z2612 u122 122),Z4234⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R (R Z5628 u109 109) u117 117),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R u92 Z1651 92),Z6925,(R u92 Z1651 92),(R u92 Z1651 92)⟩,Z2912,Z4807⟩,⟨⟨Z811,(R Z5857 u117 117),Z811,Z811⟩,⟨Z1867,Z7195,Z1867,Z1867⟩,Z3327,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,Z6472,Z1119,Z1119⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7607,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3827⟩,⟨⟨(R u65 Z422 65),Z5496,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z6801,Z1393,Z1393⟩,Z2660,Z4442⟩,⟨⟨Z657,(R (R Z5652 u63 63) u127 127),Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z7034 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2947 57),(R Z4876 u109 109)⟩,⟨⟨Z873,Z5984,Z873,Z873⟩,⟨(R (R u102 Z1974 102) u110 110),Z7271,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3413,(R (R (R Z5035 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R Z5362 u63 63) u127 127),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z6592,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u108 Z2485 108),Z7698,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3881⟩,⟨⟨(R u106 Z479 106),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6830,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u84 Z2708 84),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u71 Z736 71),(R Z5803 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1767,Z7079,Z1767,Z1767⟩,(R u57 Z3032 57),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨Z907,Z6116,Z907,Z907⟩,⟨(R (R Z2055 u8 8) u39 39),Z7380,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3471,Z5195⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5419 u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1235,Z6719,Z1235,Z1235⟩,⟨(R u121 Z2542 121),Z7800,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4042⟩,⟨⟨Z540,(R Z5574 u93 93),Z540,Z540⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z6875,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,(R u23 Z2832 23),(R Z4747 u117 117)⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1822,Z7127,Z1822,Z1822⟩,(R u126 Z3197 126),Z4953⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z6248,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u121 Z2123 121),Z7437,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3589,(R (R (R Z5234 u63 63) u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5246 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z6288 u52 52),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2189,(R Z7459 u52 52),Z2189,Z2189⟩,Z3616⟩,⟨⟨(R u71 Z322 71),Z5431,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),Z6735,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2570,Z7811,Z2570,Z2570⟩,Z4086⟩,⟨⟨Z547,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6883 u52 52),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z4778⟩,⟨⟨Z797,Z5841,Z797,Z797⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7150 u52 52),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),Z4960⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5300,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z6416,Z1082,Z1082⟩,⟨(R u108 (R u106 Z2281 106) 108),Z7541,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3756⟩,⟨⟨(R u71 Z370 71),(R Z5481 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1339 u122 122),Z6781,(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2640,(R Z4284 u109 109)⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5633,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u1 Z1666 1),Z6960,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2923,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z5868 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1951 102),Z7222,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3341,Z4985⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5333 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1127,Z6500,Z1127,Z1127⟩,⟨(R (R (R Z2425 u15 15) u39 39) u63 63),(R Z7616 u52 52),(R (R (R Z2425 u15 15) u39 39) u63 63),(R (R (R Z2425 u15 15) u39 39) u63 63)⟩,Z3854⟩,⟨⟨(R u65 Z431 65),(R (R Z5502 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z6809,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,Z2665,Z4486⟩,⟨⟨Z683,(R (R Z5692 u63 63) u127 127),Z683,Z683⟩,⟨(R u106 Z1740 106),Z7048,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u121 Z2957 121),(R Z4885 u117 117)⟩,⟨⟨(R u84 Z891 84),Z6008,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2012 71),(R Z7290 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3425,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1208 u8 8) u20 20),Z6644,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u108 Z2498 108),(R Z7710 u52 52),(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R Z3994 u93 93)⟩,⟨⟨(R u106 Z486 106),(R (R Z5559 u93 93) u109 109),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u126 Z1544 126),Z6836,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2740 u54 54) u61 61),(R (R (R Z4718 u63 63) u117 117) u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z5810 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1791 u3 3) u39 39),Z7099,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u121 Z3059 121),Z4930⟩,⟨⟨(R u23 Z928 23),Z6172,(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u102 Z2071 102),Z7406,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3530,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5279,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1019 84),Z6304,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2212 u44 44),(R Z7466 u52 52),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3644⟩,⟨⟨(R u71 Z329 71),Z5438,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z6743,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7824,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4102⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5594 u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 Z1639 92),Z6898,(R u92 Z1639 92),(R u92 Z1639 92)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4785 u93 93)⟩,⟨⟨Z804,(R (R (R Z5849 u63 63) u117 117) u127 127),Z804,Z804⟩,⟨Z1851,Z7164,Z1851,Z1851⟩,(R u126 Z3306 126),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5311 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z6432,Z1105,Z1105⟩,⟨(R u108 Z2293 108),(R Z7559 u52 52),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3776⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),Z6788,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2646,Z4302⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5639 u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),Z6984,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2927,(R Z4834 u117 117)⟩,⟨⟨(R u65 Z851 65),Z5956,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1960 102),Z7257,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3355,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5340,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z6524,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7632 u52 52),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3861⟩,⟨⟨Z452,(R Z5509 u93 93),Z452,Z452⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6813,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R u84 Z2696 84),Z4598⟩,⟨⟨Z695,(R (R Z5697 u63 63) u127 127),Z695,Z695⟩,⟨(R u106 (R u102 Z1749 102) 106),Z7065,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u121 Z2961 121),Z4891⟩,⟨⟨Z899,Z6040,Z899,Z899⟩,⟨(R u71 Z2019 71),Z7313,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3434,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5403,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1222,(R Z6684 u52 52),Z1222,Z1222⟩,⟨(R u57 Z2509 57),Z7717,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4018 u109 109)⟩,⟨⟨Z509,(R (R Z5563 u93 93) u109 109),Z509,Z509⟩,⟨Z1554,Z6860,Z1554,Z1554⟩,(R u126 (R u102 Z2812 102) 126),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨Z754,(R Z5821 u109 109),Z754,Z754⟩,⟨Z1813,Z7106,Z1813,Z1813⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4937⟩,⟨⟨(R u84 Z947 84),Z6192,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2083,Z7416,Z2083,Z2083⟩,Z3566,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5289 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1038 23),Z6352,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z2241,(R Z7481 u52 52),Z2241,Z2241⟩,Z3661⟩,⟨⟨(R u71 Z362 71),(R Z5446 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6752,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2608 u122 122),Z4218⟩,⟨⟨(R u108 Z576 108),Z5622,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1646,(R Z6915 u52 52),Z1646,Z1646⟩,Z2909,(R Z4799 u93 93)⟩,⟨⟨Z808,(R Z5853 u117 117),Z808,Z808⟩,⟨(R u108 Z1859 108),Z7181,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3319,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5319 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z6452,Z1114,Z1114⟩,⟨(R u46 Z2304 46),Z7598,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3803⟩,⟨⟨(R u65 Z415 65),(R (R Z5493 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1373 92),Z6794,(R u92 Z1373 92),(R u92 Z1373 92)⟩,Z2656,Z4358⟩,⟨⟨Z653,(R (R Z5646 u63 63) u127 127),Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z7007 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2939 57),Z4844⟩,⟨⟨Z859,Z5972,Z859,Z859⟩,⟨(R u102 Z1969 102),Z7267,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3375,(R (R Z5028 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z5357,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z6576,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2463,(R Z7665 u52 52),Z2463,Z2463⟩,Z3866⟩,⟨⟨(R u106 Z473 106),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1458,Z6818,Z1458,Z1458⟩,Z2703,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R Z703 u110 110),(R Z5798 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z7073,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u57 Z3020 57),(R (R (R Z4900 u63 63) u117 117) u127 127)⟩,⟨⟨(R u84 Z904 84),Z6060,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2030,(R Z7351 u52 52),Z2030,Z2030⟩,Z3445,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5416 u63 63) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1227 84),Z6716,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2518 57),(R Z7785 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4030⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R (R Z5571 u63 63) u93 93) u127 127),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6866,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R u126 (R u102 Z2818 102) 126),Z4744⟩,⟨⟨Z774,(R (R (R Z5831 u63 63) u109 109) u127 127),Z774,Z774⟩,⟨Z1817,Z7122,Z1817,Z1817⟩,(R u108 (R u92 Z3116 92) 108),Z4947⟩,⟨⟨(R u84 Z997 84),Z6236,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7423,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3572,(R Z5230 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5294 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z6396 u52 52),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z7505,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3706⟩,⟨⟨(R u71 Z366 71),Z5475,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 Z1317 92),Z6764,(R u92 Z1317 92),(R u92 Z1317 92)⟩,Z2613,(R Z4240 u117 117)⟩,⟨⟨(R u108 Z590 108),(R Z5629 u109 109),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1652,Z6933,Z1652,Z1652⟩,Z2914,Z4808⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z7199,Z1871,Z1871⟩,Z3333,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5324,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1123,Z6476,Z1123,Z1123⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7609,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3829⟩,⟨⟨(R u65 Z424 65),(R (R Z5498 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z6804 u52 52),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,Z2661,Z4448⟩,⟨⟨Z663,Z5673,Z663,Z663⟩,⟨Z1706,Z7040,Z1706,Z1706⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4880 u109 109)⟩,⟨⟨Z881,Z5988,Z881,Z881⟩,⟨(R (R u102 Z1975 102) u110 110),Z7273,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3415,Z5036⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5385,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1182,(R Z6596 u52 52),Z1182,Z1182⟩,⟨(R u108 Z2486 108),(R Z7703 u52 52),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3974⟩,⟨⟨(R u106 Z481 106),(R Z5552 u93 93),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6831,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u84 Z2710 84),Z4682⟩,⟨⟨(R u71 Z739 71),Z5804,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1773,(R Z7080 u52 52),Z1773,Z1773⟩,(R u57 Z3033 57),Z4921⟩,⟨⟨Z908,Z6120,Z908,Z908⟩,⟨(R u102 Z2058 102),(R Z7381 u52 52),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3472,Z5196⟩⟩,⟨⟨⟨Z294,(R (R Z5423 u93 93) u109 109),Z294,Z294⟩,⟨(R u57 Z1239 57),Z6720,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2547 121),(R Z7801 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z541,(R (R (R Z5576 u63 63) u93 93) u127 127),Z541,Z541⟩,⟨Z1606,(R Z6876 u52 52),Z1606,Z1606⟩,(R u23 Z2838 23),Z4749⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1825,(R Z7143 u52 52),Z1825,Z1825⟩,(R u126 Z3199 126),Z4954⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),Z6252,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7438,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3591,Z5240⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20414 ok20414)
