import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s39925 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 7969687071156861091852) (lf 90117)) (node (lf 88859811120685952352403462) (lf 6715389545532692463640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 126450951569460) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076801099) (lf 1103490770289606676) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 684626317392527492) (lf 10200743947) (lf 7453232284685629177876) (lf 684626317392527492)) (node (lf 16040452267) (lf 100067101294636) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 8265123232001670463546) (lf 51132995510293) (lf 51132995510293)) (node (lf 958565) (lf 138001058660388) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 7453250302382673575962) (lf 1812111379)) (node (lf 105016045559979) (lf 125358553464916) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909840411) (lf 123152416637004) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 134703328591940) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214813709) (lf 125351037075467) (lf 8191264187117543702566) (lf 2214813709)) (node (lf 8338874188302428700867) (lf 8265096202707324796972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321433) (lf 1130484879457419272) (lf 15101321433) (lf 15101321433)) (node (lf 3244331) (lf 972852292208558088) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138823) (lf 3457381) (lf 828755799320117260) (lf 1138823)) (node (lf 102816082665643) (lf 1116976278525083672) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124504285601153036) (lf 8486403093894271664182) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941733) (lf 138000118136854) (lf 1941733) (lf 1941733))) (node (node (lf 5167521805) (lf 1008889885857349643) (lf 909808495569223700) (lf 5167521805)) (node (lf 3691421747) (lf 14227767348) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1008916274136842312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 1130511269750145062) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235091) (lf 7113965579) (lf 909818389160312864) (lf 117108257235091)) (node (lf 34638576148511) (lf 126459138850916) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956933029675162) (lf 981901274113589332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 1130534362850115672) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 1008926172627337306) (lf 7453340386469849055280) (lf 4228112411)) (node (lf 117111478853765) (lf 9150611975841031946284) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076773038304280644) (lf 1130507969201946632) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 7231916385199915925512) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 7969903243938975268876) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 8486403077401597247512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 9150539923744552026166) (lf 16040714443) (lf 16040714443)) (node (lf 16040960177) (lf 1130496975293464602) (lf 16040960177) (lf 16040960177))) (node (node (lf 647215) (lf 12483387450) (lf 909817289648668694) (lf 647215)) (node (lf 1499191) (lf 12214681654) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 981894677043822664) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905573990584) (lf 138000118644778) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 48929945346069) (lf 1008906378532012043) (lf 111057654333472) (lf 48929945346069)) (node (lf 105015911309471) (lf 94565113954348) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853205) (lf 9371954915616207143002) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 630578721601978376) (lf 3326223) (lf 3326223))) (node (node (lf 3422871587) (lf 125351439925255) (lf 8191246189211708604484) (lf 3422871587)) (node (lf 13490512067) (lf 981894675969933364) (lf 13490512067) (lf 13490512067)) (node (lf 61029942616135) (lf 1130484879725854732) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 891787499989942280) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1105927) (lf 3219847) (lf 738671705165398036) (lf 1105927)) (node (lf 3288719403) (lf 9371900836136794882072) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 8043681238323460374586) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 138000520839200) (lf 2056437) (lf 2056437))) (node (node (lf 7600842271574581133446) (lf 16644104312) (lf 999910174259494934) (lf 7600842271574581133446)) (node (lf 1107986675685277862) (lf 123158724870216) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711950553) (lf 9372062992111659581512) (lf 16711950553) (lf 16711950553)) (node (lf 2007277) (lf 138004682702958) (lf 2007277) (lf 2007277))) (node (node (lf 118759605084296) (lf 109956263641095) (lf 828755801064947750) (lf 118759605084296)) (node (lf 4765294659) (lf 8043681230626878980140) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 1117018059967381604) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522845) (lf 909801896485765128) (lf 3522845) (lf 3522845))) (node (node (lf 55528894341157) (lf 1144050653250650123) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745161) (lf 1008922871206674484) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805189808295) (lf 134699570495500) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375437) (lf 7969660049559096819724) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 101164465258508) (lf 155659)) (node (lf 1035923583015338118) (lf 8264916047727113371672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 1144050653250650164) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176133265261609002) (lf 1103503964429336596) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 900803498022609030) (lf 819738704125280280) (lf 7453277320681902964756) (lf 900803498022609030)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 9150566947541339553850) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007269) (lf 1130512369127571492) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 102263909990452) (lf 972878684917268506) (lf 10403094675)) (node (lf 105015911276699) (lf 139652204838996) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 125351439925324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1148555359906676926) (lf 1103500669249847366) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6241394701) (lf 136347495530507) (lf 7969786166841337839658) (lf 6241394701)) (node (lf 46734412161093) (lf 9150539918246993887276) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 134699301470216) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 7453223270889304653832) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3424615) (lf 7453277316283856453644) (lf 1204363)) (node (lf 837765199746654346) (lf 819738702179123224) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5302214727) (lf 954863182198439990) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 134703328296982) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95117487743109) (lf 1116976279532273688) (lf 855768595756695574) (lf 95117487743109)) (node (lf 3959840803) (lf 15435874356) (lf 3959840803) (lf 3959840803)) (node (lf 16577716441) (lf 1117002666804346952) (lf 16577716441) (lf 16577716441)) (node (lf 2023655) (lf 1130522264866586662) (lf 2023655) (lf 2023655))) (node (node (lf 116558434312338) (lf 136348770959412) (lf 891809487940616224) (lf 116558434312338)) (node (lf 11732696719070832476190) (lf 15435907174) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1810525) (lf 9371954912317672259668) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 138004682096744) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 119856096428122) (lf 7969885249331675054128) (lf 6375858207)) (node (lf 954873085387358340) (lf 1144008871808679980) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 107598678076773038304034852) (lf 1130512367248523272) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408183) (lf 792708308187611144) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 909808493555531796) (lf 4630814725)) (node (lf 103915460059301) (lf 954846689524023320) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101190345) (lf 9371927874227233570870) (lf 15101190345) (lf 15101190345)) (node (lf 1007735) (lf 1103489671180615706) (lf 1007735) (lf 1007735))) (node (node (lf 1302673) (lf 14228217940) (lf 909820588183601174) (lf 1302673)) (node (lf 65425170161687) (lf 12482871354) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865689) (lf 1008916274808094792) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007707) (lf 1103489672657010736) (lf 1007707) (lf 1007707))) (node (node (lf 18143619751945) (lf 1035927978913873974) (lf 828755800930730020) (lf 18143619751945)) (node (lf 140200551833759) (lf 819749695282135084) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690034767) (lf 9371981937213971415130) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 6124985639985762959368) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 1117018061242564708) (lf 8191327255104513048646) (lf 11208532131)) (node (lf 15503843527) (lf 109958276907060) (lf 15503843527) (lf 15503843527)) (node (lf 61029808365607) (lf 1130493675819008012) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195205) (lf 666609712141336588) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3441021) (lf 882786895388737556) (lf 581639)) (node (lf 3154468903) (lf 8412724187497681911832) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 900822187169611834) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 138001997414432) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 17046683659) (lf 765696601867157530) (lf 3288473613)) (node (lf 16711622839) (lf 136352864600136) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 1035944469373550668) (lf 16711884953) (lf 16711884953)) (node (lf 1941693) (lf 1130514569895690302) (lf 1941693) (lf 1941693))) (node (node (lf 6107127827) (lf 954873077803057163) (lf 855785095410728998) (lf 6107127827)) (node (lf 6644359235) (lf 900814490588217388) (lf 6644359235) (lf 6644359235)) (node (lf 14967070879) (lf 137998105485324) (lf 14967070879) (lf 14967070879)) (node (lf 3293473) (lf 6272586614173472079880) (lf 3293473) (lf 3293473))) (node (node (lf 125905692565667) (lf 100065759117336) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 1117009263874179124) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108012517094375590) (lf 1130488178797658132) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490125) (lf 738667307118805004) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 972854491231813644) (lf 548883)) (node (lf 1400875) (lf 819738698689445912) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 837769593363054646) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1103512760522489876) (lf 1941613) (lf 1941613))) (node (node (lf 352267) (lf 83572212465688) (lf 101165002719252) (lf 352267)) (node (lf 167129056133136) (lf 126455380754476) (lf 167129056133136) (lf 167129056133136)) (node (lf 117112149942421) (lf 1026922976736215098) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 134701181108260) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 5100699659) (lf 7969885237237047148570) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 14630600794) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 1117019159478976588) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 1130534361642156102) (lf 3219847) (lf 3219847))) (node (node (lf 1279072873453092876) (lf 1026937272601968724) (lf 7453340383171314171946) (lf 1279072873453092876)) (node (lf 55530505150469) (lf 981879283881033772) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789635) (lf 1103473177297993736) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 7453232278088559411208) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3391851) (lf 972878683977744396) (lf 1597587)) (node (lf 26941055131685) (lf 837753098675372056) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1035927976699068470) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 138003205521430) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 94567664820362) (lf 11543863340) (lf 84669374873622) (lf 94567664820362)) (node (lf 12282388627) (lf 102266795671606) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568621060294) (lf 8412670170690432434248) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 13872496543863466164312) (lf 1130500274902138922) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84022336846697872777953286) (lf 837769590141796363) (lf 118759604551712) (lf 84022336846697872777953286)) (node (lf 12819325103) (lf 17046683754) (lf 12819325103) (lf 12819325103)) (node (lf 761947) (lf 9371972926716181774420) (lf 761947) (lf 761947)) (node (lf 3178765) (lf 630578716770140168) (lf 3178765) (lf 3178765))) (node (node (lf 122058542669978) (lf 1026943869403299936) (lf 972886383511928902) (lf 122058542669978)) (node (lf 1026937276696404100) (lf 954863182198259764) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1099008066820260036) (lf 1103503963624030216) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391803) (lf 972878683709308936) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 6272586620770541846548) (lf 13221568645)) (node (lf 130304007577741) (lf 1116976278525280280) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101141137) (lf 9150593966940080570422) (lf 15101141137) (lf 15101141137)) (node (lf 1007715) (lf 1130522264061280282) (lf 1007715) (lf 1007715))) (node (node (lf 1433739) (lf 15033524320) (lf 118759604551702) (lf 1433739)) (node (lf 101717107957927) (lf 125356808634426) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426767385) (lf 1026930673317609544) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056379) (lf 1130525564072607792) (lf 2056379) (lf 2056379))) (node (node (lf 101715094446217) (lf 954865384912748602) (lf 792723701350400036) (lf 101715094446217)) (node (lf 12819308721) (lf 819749697295401004) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451359) (lf 1026943867457142880) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244315) (lf 7969660047360073564168) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 1117019160485757030) (lf 999917871512141912) (lf 11476983971)) (node (lf 57729259987013) (lf 119852807847988) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798918) (lf 138001058463756) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 6124985642184786214924) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3359103) (lf 81370840039444) (lf 1122313)) (node (lf 7449468967) (lf 9371954879332323426328) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 1008908577555447866) (lf 1728659) (lf 1728659)) (node (lf 2056419) (lf 16442523680) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 94563100622859) (lf 909811792090497050) (lf 9731940489)) (node (lf 1531963) (lf 15033172044) (lf 1531963) (lf 1531963)) (node (lf 119311307448473) (lf 1008926169741606988) (lf 119311307448473) (lf 119311307448473)) (node (lf 69826975227999) (lf 138001460822078) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120409073901723) (lf 1035937874518523976) (lf 972878685722574886) (lf 120409073901723)) (node (lf 13624713411) (lf 981879282807177260) (lf 13624713411) (lf 13624713411)) (node (lf 17114587295) (lf 138000118751274) (lf 17114587295) (lf 17114587295)) (node (lf 3162407) (lf 7305604282303086018568) (lf 3162407) (lf 3162407))) (node (node (lf 1026915284114751620) (lf 119856968712216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 1117012562409111604) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 1103473178103300116) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 76972793446412) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 7969732107153134878732) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 981868287690702872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 7822320307239519846454) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693645) (lf 16844587030) (lf 7315693645) (lf 7315693645))) (node (node (lf 1400971) (lf 981868290710913048) (lf 7969885233938512265236) (lf 1400971)) (node (lf 1450157) (lf 12214255668) (lf 1450157) (lf 1450157)) (node (lf 121510330671253) (lf 1144016568390074426) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 1130500274633703462) (lf 7986798647) (lf 7986798647))) (node (node (lf 3556974613) (lf 119852807651339) (lf 882795691481792544) (lf 3556974613)) (node (lf 1548475) (lf 126458870415456) (lf 1548475) (lf 1548475)) (node (lf 122610245066907) (lf 1144050653250650188) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 1130534361910591562) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 1117009263874179083) (lf 7969903260431649685546) (lf 2214846487)) (node (lf 117111478853827) (lf 9150593961442522431532) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 1103478674856214536) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309873) (lf 828755799051681800) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3342701) (lf 7305793435686459179020) (lf 872488965)) (node (lf 59926403964965) (lf 7822320290746845429784) (lf 59926403964965) (lf 59926403964965)) (node (lf 1827023) (lf 8265096208204882935862) (lf 1827023) (lf 1827023)) (node (lf 17114718415) (lf 138004682096662) (lf 17114718415) (lf 17114718415))) (node (node (lf 385041) (lf 12214919222) (lf 118753161642006) (lf 385041)) (node (lf 1387172460461703204) (lf 119858981978166) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 135254830153926) (lf 9371900862525073948744) (lf 135254830153926) (lf 135254830153926)) (node (lf 136905775325369) (lf 1130512369530224682) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256632915856606773254) (lf 954863185621057590) (lf 909835981346619424) (lf 10256632915856606773254)) (node (lf 12819292319) (lf 954857684640104492) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 1144030862041235540) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 828739306377019400) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 1117015861950873696) (lf 7969885257028256448574) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 900822184887795764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820014244) (lf 1130534357481406472) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522875) (lf 7969876220142187741192) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 7453178241490100633620) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 8412670144302153367576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 1116992771199942710) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 134701180551200) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 15435874315) (lf 909835981346619414) (lf 1695879)) (node (lf 105015642841255) (lf 139650460008506) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 9150620998433449492552) (lf 14564368585) (lf 14564368585)) (node (lf 1711434936395595868) (lf 134703329247300) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101165338624136) (lf 1116994970222805003) (lf 7969885242734605287460) (lf 101165338624136)) (node (lf 12752224432) (lf 9150422824656682041388) (lf 12752224432) (lf 12752224432)) (node (lf 140202833862875) (lf 1144037459111002208) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391773) (lf 74768938352648) (lf 3391773) (lf 3391773))) (node (node (lf 15235113123) (lf 136347495776267) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 7114162228) (lf 57729259986953) (lf 57729259986953)) (node (lf 127008828350631) (lf 1130512367516958732) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342663) (lf 7010429357724455305228) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205143286557491204) (lf 3473791) (lf 7231862348601457147924) (lf 9740205143286557491204)) (node (lf 12819243183) (lf 9371981900930087698456) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 1144016568389828666) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 1130494776941264932) (lf 1859763) (lf 1859763))) (node (node (lf 1187977) (lf 1035922481355735084) (lf 7453223280784909303834) (lf 1187977)) (node (lf 11585104751532957909034) (lf 16643981388) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1794139) (lf 1117012562409111628) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 1130514570298343492) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 981886983952621706) (lf 116557561364556) (lf 7453340380972290916390) (lf 981886983952621706)) (node (lf 14161600707) (lf 94565114150956) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457348696) (lf 138003608412254) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309863) (lf 101164196823048) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 10201415704) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 1035953265466703924) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1621361843598295112) (lf 138001058529300) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3178841) (lf 828747003226963980) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 693631315408535564) (lf 155653)) (node (lf 127005875298467) (lf 7379472332187444281368) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 1144040757645852724) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 1130512368053829652) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7379382255801213173892) (lf 10201686040) (lf 6494019607249497178132) (lf 7379382255801213173892)) (node (lf 12819226791) (lf 102266124582956) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 8412697184591615311930) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958549) (lf 1130507971080994852) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 1144008872681259052) (lf 7305703371390492999706) (lf 1812127763)) (node (lf 105016045559963) (lf 126458065109076) (lf 105016045559963) (lf 105016045559963)) (node (lf 50033349713947) (lf 1117015860944044108) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148555360443678942) (lf 1103512763743715396) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6241394715) (lf 126452897726540) (lf 8781559997477323096102) (lf 6241394715)) (node (lf 1613893) (lf 8412670155297269645356) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 134699301388296) (lf 15101305049) (lf 15101305049)) (node (lf 3260715) (lf 74773770272776) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204359) (lf 3506533) (lf 7453250294686092181516) (lf 1204359)) (node (lf 102815948431523) (lf 1143997876691959832) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 900819988146356278) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941677) (lf 138000520839190) (lf 1941677) (lf 1941677))) (node (node (lf 5167489029) (lf 1026904287253135384) (lf 972858890352525332) (lf 5167489029)) (node (lf 3959857203) (lf 14630469684) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 1026930672914759752) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783975) (lf 1130512369261789222) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235077) (lf 9329000500) (lf 972868784883023904) (lf 117108257235077)) (node (lf 69823216705591) (lf 15301689444) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029609626) (lf 8412724220483030745172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 134705073422430) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 1026940568519524363) (lf 855780693203468336) (lf 6375596059)) (node (lf 125907571875973) (lf 9371972904725949218860) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280612) (lf 1103489669972656136) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506485) (lf 7305703361494888349704) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 909804097522712588) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 900803495471939608) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972615) (lf 8412697182392592056374) (lf 14966972615) (lf 14966972615)) (node (lf 1958065) (lf 1130500273828397082) (lf 1958065) (lf 1958065))) (node (node (lf 81605370723245044590002182) (lf 13422878792) (lf 101166210138134) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 136351656640566) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332377) (lf 9150566955237920948296) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056315) (lf 1130534359763107882) (lf 2056315) (lf 2056315))) (node (node (lf 18143619768329) (lf 1008906381418037302) (lf 118754235842592) (lf 18143619768329)) (node (lf 140200551866551) (lf 1116987273641361452) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305045) (lf 1026940568922259546) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 666607513118081032) (lf 3162391) (lf 3162391))) (node (node (lf 6644097059) (lf 125353386131556) (lf 891820485338775620) (lf 6644097059)) (node (lf 13893181639) (lf 1008916274136809524) (lf 13893181639) (lf 13893181639)) (node (lf 61029942616103) (lf 137998104707084) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 909801898499457032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3375485) (lf 747678904554356756) (lf 73735)) (node (lf 3288719399) (lf 8412697165899917639704) (lf 3288719399) (lf 3288719399)) (node (lf 6107586579) (lf 8265042167208377647162) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 16845832224) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 16643981323) (lf 1071967769371164694) (lf 1187857)) (node (lf 1107989974287311014) (lf 125357748158536) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15101272217) (lf 981901273039798348) (lf 15101272217) (lf 15101272217)) (node (lf 2007261) (lf 1103489673596534846) (lf 2007261) (lf 2007261))) (node (node (lf 972878684850651272) (lf 109956263641099) (lf 7453250308979743342630) (lf 972878684850651272)) (node (lf 5033730115) (lf 8265042159511796252716) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 1144039658134257764) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178785) (lf 972852292208476168) (lf 3178785) (lf 3178785))) (node (node (lf 10773132750418740527108) (lf 1144050654123114616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101532535098123534344) (lf 1026937269984591924) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1108016365720846534) (lf 137998105378828) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391821) (lf 8191020978444014092300) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 882782497342226444) (lf 286731)) (node (lf 1035927981061849222) (lf 8486276976612030644248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 7379535399074901999670) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261412394) (lf 1130525562193559572) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1138699) (lf 819738698689216523) (lf 7969786154746709934100) (lf 1138699)) (node (lf 1369121227842879504) (lf 119858310889516) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510599237843) (lf 9371927876426256826426) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007253) (lf 1130514568150859812) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 109960223064116) (lf 101165405372442) (lf 12013707411)) (node (lf 105015911211163) (lf 123159932829786) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 1117018059967332428) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162371) (lf 1130525565549002822) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626674442252) (lf 136348770959436) (lf 792726999885283370) (lf 10478164982626674442252)) (node (lf 55530505183301) (lf 9371900847131911159852) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 137997836353544) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 828753600028393480) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3309929) (lf 7969786150348663422988) (lf 1335435)) (node (lf 837764100167843978) (lf 9150404799263056248856) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989323) (lf 981884780365316150) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324303) (lf 138001863180310) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 774698310208405636) (lf 1143997877296545816) (lf 891797393312530454) (lf 774698310208405636)) (node (lf 3959840787) (lf 868404) (lf 3959840787) (lf 3959840787)) (node (lf 16577667271) (lf 1144024264971223112) (lf 16577667271) (lf 16577667271)) (node (lf 16577781943) (lf 1130525563401519142) (lf 16577781943) (lf 16577781943))) (node (node (lf 954846693886673028) (lf 139646432870411) (lf 909823886718533664) (lf 954846693886673028)) (node (lf 11732696719070564040734) (lf 136354877866086) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6510321755) (lf 8486529211176512684116) (lf 6510321755) (lf 6510321755)) (node (lf 3260681) (lf 5460866824533992112136) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 1117012563684425818) (lf 972874283515314224) (lf 12819095707)) (node (lf 1026930679425286276) (lf 9372062976718496792620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307497681061) (lf 1130514566271811592) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424567) (lf 882806691161735176) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 972858889278242836) (lf 9463472261)) (node (lf 95119232770189) (lf 1008889885857775640) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695945) (lf 8412724203990356328502) (lf 1695945) (lf 1695945)) (node (lf 974947) (lf 1130511268944838682) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 14630871130) (lf 909823886718533654) (lf 1433745)) (node (lf 11437512784544503578662) (lf 116560715481146) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 9150593976835685220424) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007675) (lf 1130512369932877872) (lf 1007675) (lf 1007675))) (node (node (lf 48930482233365) (lf 1116992772206690358) (lf 7969759141945038684196) (lf 48930482233365)) (node (lf 9371806279240076607646) (lf 7822239236948668891180) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 69825498701915) (lf 1117012562409242714) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 7231790284410349322248) (lf 3293463) (lf 3293463))) (node (node (lf 11476967587) (lf 1144039658738401380) (lf 972886378143219782) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1117002666804314164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 65428391780391) (lf 1130494775330652172) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227973) (lf 5682263784414951669772) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122439) (lf 3473789) (lf 891794094777696276) (lf 1122439)) (node (lf 4228243499) (lf 8486511163792654336024) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 9150485882748046737466) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 138002265882656) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 17046790270) (lf 101165404782618) (lf 2214731785)) (node (lf 136901614297241) (lf 139651399532616) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709622493385) (lf 116555346772044) (lf 123709622493385) (lf 123709622493385)) (node (lf 1810621) (lf 1130522266477199422) (lf 1810621) (lf 1810621))) (node (node (lf 6107389979) (lf 954873081494143048) (lf 882806693175001126) (lf 6107389979)) (node (lf 5570650179) (lf 9150485875051465343020) (lf 5570650179) (lf 5570650179)) (node (lf 140202699612367) (lf 134700107522068) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178789) (lf 6493947543058389352456) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565637) (lf 109961363914776) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270279) (lf 1144030862041055284) (lf 14564270279) (lf 14564270279)) (node (lf 1108016365720617126) (lf 137998641659924) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539277) (lf 765688905285681164) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 6272631652368769122316) (lf 548899)) (node (lf 58827831877675) (lf 837753097467363352) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 9150422830154240180278) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315742821) (lf 1130534358286712852) (lf 7315742821) (lf 7315742821))) (node (node (lf 614411) (lf 954846692946640920) (lf 7453340371076686266388) (lf 614411)) (node (lf 11879702701) (lf 11543593004) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 9371972912422530613306) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147447) (lf 1103512761596231716) (lf 8121147447) (lf 8121147447))) (node (node (lf 945853788618653843) (lf 116557292929076) (lf 891797395594592282) (lf 945853788618653843)) (node (lf 9224227824150619963546) (lf 136354072559706) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439131) (lf 1144040757645852748) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 1130522267282505802) (lf 3252619) (lf 3252619))) (node (node (lf 1279072873855746060) (lf 116555346771979) (lf 855777394668585002) (lf 1279072873855746060)) (node (lf 97926090784102505085681668) (lf 9150566939844758159404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 1130494775062216712) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 7969741112153366380552) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3441003) (lf 101164465848332) (lf 1597603)) (node (lf 26941055131661) (lf 8412553050711841521688) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 100062672289846) (lf 7449862223) (lf 7449862223)) (node (lf 17114718439) (lf 138003608223766) (lf 17114718439) (lf 17114718439))) (node (node (lf 94567463469188) (lf 1105972) (lf 12348293142) (lf 94567463469188)) (node (lf 12550824099) (lf 109963377180726) (lf 12550824099) (lf 12550824099)) (node (lf 122060287918278) (lf 8486457146985404858440) (lf 122060287918278) (lf 122060287918278)) (node (lf 1693419988264583272) (lf 138001058709546) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256524826167014998022) (lf 837769595577647158) (lf 12348882976) (lf 10256524826167014998022)) (node (lf 12819325087) (lf 139654620758136) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 1035944469642133588) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 6051162634893771505672) (lf 3195149) (lf 3195149))) (node (node (lf 6509830175) (lf 1035951068658057312) (lf 108864000032838) (lf 6509830175)) (node (lf 1630279) (lf 1008906378532012084) (lf 1630279) (lf 1630279)) (node (lf 1099008066820260004) (lf 1130525561388253192) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440955) (lf 101164197412872) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 828747003763834900) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1143997876692156440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646737) (lf 1026920777712959542) (lf 1646737) (lf 1646737)) (node (lf 1007699) (lf 1130525562596212762) (lf 1007699) (lf 1007699))) (node (node (lf 1695883) (lf 15301640203) (lf 12348882966) (lf 1695883)) (node (lf 105015777091751) (lf 126456320278586) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210304249880) (lf 9150611991234194735176) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1007725) (lf 138000521297968) (lf 1007725) (lf 1007725))) (node (node (lf 119307280490633) (lf 981886982677020730) (lf 909828290805055524) (lf 119307280490633)) (node (lf 12685090993) (lf 7379535393577343860780) (lf 12685090993) (lf 12685090993)) (node (lf 12913153249393756454942) (lf 9371972933313251541088) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277083) (lf 8191020976244990836744) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 1117019160754192486) (lf 1071975465952804952) (lf 12013854883)) (node (lf 40136939708425) (lf 123151745384500) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798886) (lf 1130507969470382092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 6272559594774731063308) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 1071938082556870676) (lf 9739988966106397196292)) (node (lf 7449600047) (lf 8486529178191163850776) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1026922976333365306) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 16845176864) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 954857688331354156) (lf 972862187813208090) (lf 11879456909)) (node (lf 34638576115739) (lf 15301640268) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762026649) (lf 1026940568519524428) (lf 136903762026649) (lf 136903762026649)) (node (lf 69826975227967) (lf 1130534361105285182) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 120409073868947) (lf 109958276907019) (lf 999900283486847014) (lf 120409073868947)) (node (lf 14161584323) (lf 1008900880974053420) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161129118) (lf 138000521404464) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211559) (lf 7453178234893030866952) (lf 3211559) (lf 3211559))) (node (node (lf 125355399856260) (lf 123155503644696) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490495625) (lf 1144034160575987764) (lf 13490495625) (lf 13490495625)) (node (lf 66527500755017) (lf 1130494775867523092) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473749) (lf 6051225687487578062860) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 738667311682322444) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1008889885857579032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 8043681236124437119030) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 134701180551190) (lf 7315693613) (lf 7315693613))) (node (node (lf 1663115) (lf 981868287690473483) (lf 8191246162823429537812) (lf 1663115)) (node (lf 11879686289) (lf 12482723892) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 9372062984415078187066) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114800375) (lf 134702523793446) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704458261) (lf 125353386082356) (lf 909817289648668704) (lf 5704458261)) (node (lf 12685107373) (lf 15033253984) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 8265123246295321624660) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 134704670769240) (lf 3326211) (lf 3326211))) (node (node (lf 4228128799) (lf 1117009265149542484) (lf 909820590197129258) (lf 4228128799)) (node (lf 125907571876035) (lf 9371954890327439704108) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 1130500272620437512) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 7305676339897124077576) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 7453367388276404027404) (lf 1409359877)) (node (lf 59926403964941) (lf 8043681219631762702360) (lf 59926403964941) (lf 59926403964941)) (node (lf 1958095) (lf 8412670160794827784246) (lf 1958095) (lf 1958095)) (node (lf 17114718383) (lf 137999044313114) (lf 17114718383) (lf 17114718383))) (node (node (lf 647185) (lf 12214255627) (lf 6979584022) (lf 647185)) (node (lf 1387172460461703188) (lf 123157516910646) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 135254830104774) (lf 8265123239698251857992) (lf 135254830104774) (lf 135254830104774)) (node (lf 136905708437720) (lf 1130514568553513002) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1253401) (lf 954863182198259723) (lf 972886377069330464) (lf 1253401)) (node (lf 17114325175) (lf 981879282806980652) (lf 17114325175) (lf 17114325175)) (node (lf 761941) (lf 9372062998708729348180) (lf 761941) (lf 761941)) (node (lf 3244303) (lf 7305541231908302716936) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 1117015860944044043) (lf 891817186803892286) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 1116994970222805044) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 666609718516678668) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 882780300735184904) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 7969687075554907602964) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 8486457120597125791768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 1144014369366818870) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 137999715434528) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 15436177510) (lf 972886377069330454) (lf 1433759)) (node (lf 855785096552530086) (lf 13422395464) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16711885013) (lf 9371981927318366765128) (lf 16711885013) (lf 16711885013)) (node (lf 2056429) (lf 138001998348358) (lf 2056429) (lf 2056429))) (node (node (lf 118757524668552) (lf 1116994971498381370) (lf 7969903257133114802212) (lf 118757524668552)) (node (lf 12752191664) (lf 9371783753541599313964) (lf 12752191664) (lf 12752191664)) (node (lf 15101321423) (lf 9372063005305799114848) (lf 15101321423) (lf 15101321423)) (node (lf 3440925) (lf 101164196741128) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 136348770959466) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 136347495530548) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805726941383) (lf 1103492968776024076) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490121) (lf 7231790286609372577804) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740205143287027277830) (lf 3539327) (lf 7453223277486374420500) (lf 9740205143287027277830)) (node (lf 16040468655) (lf 1116976278525526040) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076869) (lf 8265096210403906191418) (lf 51133264076869) (lf 51133264076869)) (node (lf 1728691) (lf 1130496975964553252) (lf 1728691) (lf 1728691))) (node (node (lf 1450129) (lf 94565113888779) (lf 828753601236353050) (lf 1450129)) (node (lf 11585104751532957909018) (lf 17046683724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52233044189211) (lf 1144034160575987788) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529086) (lf 1103500669115629636) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 981886983751221386) (lf 119856096297036) (lf 7453376409769309945894) (lf 981886983751221386)) (node (lf 15235342531) (lf 1116987273641558060) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517664) (lf 138004682154094) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326247) (lf 882780298318970888) (lf 3326247) (lf 3326247))) (node (node (lf 10846928735012479320070) (lf 136349643374616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 125351439925300) (lf 1663051) (lf 1663051)) (node (lf 61030211084363) (lf 1103486372243030036) (lf 61030211084363) (lf 61030211084363)) (node (lf 3227993) (lf 7231817308207136849932) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 738667307118886924) (lf 286725)) (node (lf 127005875364007) (lf 774702703892070424) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 136347495776308) (lf 58829979639883) (lf 58829979639883)) (node (lf 58830516477995) (lf 1130514567077117972) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 900799099506311300) (lf 83571943833624) (lf 7453250299084138692628) (lf 900799099506311300)) (node (lf 16040452263) (lf 109962706092076) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 8486484160886587736122) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958517) (lf 1103489671851704356) (lf 958517) (lf 958517))) (node (node (lf 3422773267) (lf 100059182432267) (lf 7453277323980437848090) (lf 3422773267)) (node (lf 103916399583387) (lf 14227947604) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961290) (lf 1144037459110920268) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1148555360443678910) (lf 1130534361507938372) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1812111373) (lf 7114162187) (lf 972868785957175334) (lf 1812111373)) (node (lf 55530505150531) (lf 8486457131592242069548) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709958095064) (lf 137997836271624) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309867) (lf 6272631650169745866760) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3539301) (lf 7969759128750899150860) (lf 1335431)) (node (lf 6862972516324592599178) (lf 7822239225953552613400) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124504285601103884) (lf 9150485880549023481910) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906676909) (lf 16845832214) (lf 15906676909) (lf 15906676909))) (node (node (lf 5167751181) (lf 1035911486239457304) (lf 999880488116797460) (lf 5167751181)) (node (lf 3557187603) (lf 15033172020) (lf 3557187603) (lf 3557187603)) (node (lf 14564352199) (lf 1035937872303718472) (lf 14564352199) (lf 14564352199)) (node (lf 2089207) (lf 1130514568285077542) (lf 2089207) (lf 2089207))) (node (node (lf 83572884127876) (lf 136348502523956) (lf 891806189405683744) (lf 83572884127876)) (node (lf 69823216672815) (lf 136354743648356) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224362949183415074970) (lf 8486511196778003169364) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 138003608305758) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 1035947770123173978) (lf 7453367408067613327408) (lf 4228112407)) (node (lf 125908377182341) (lf 9371981911925203976236) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678058756990325784612) (lf 1130511267736879112) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522869) (lf 7453277314084833198088) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 972854492306014220) (lf 2483200005)) (node (lf 97318390292645) (lf 9150485864056349065240) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 8486484158687564480566) (lf 16040714439) (lf 16040714439)) (node (lf 1941681) (lf 138001058578458) (lf 1941681) (lf 1941681))) (node (node (lf 1187979) (lf 1138764) (lf 909818389160312854) (lf 1187979)) (node (lf 34638307680279) (lf 139650191573046) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865737) (lf 8412724213885960978504) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 138001058758704) (lf 1040507) (lf 1040507))) (node (node (lf 48930482233367) (lf 1026920779659116598) (lf 828753601907441700) (lf 48930482233367)) (node (lf 140200551866543) (lf 1144008871808237612) (lf 140200551866543) (lf 140200551866543)) (node (lf 123160135155924) (lf 9371972930014716657754) (lf 123160135155924) (lf 123160135155924)) (node (lf 3211543) (lf 5682263782215928414216) (lf 3211543) (lf 3211543))) (node (node (lf 3422904355) (lf 125351439925259) (lf 8191327254005001420868) (lf 3422904355)) (node (lf 15503794375) (lf 1026930672914726964) (lf 15503794375) (lf 15503794375)) (node (lf 65427989127207) (lf 1130488178260787212) (lf 65427989127207) (lf 65427989127207)) (node (lf 3547567) (lf 972852293282758664) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3391869) (lf 765693303332274196) (lf 188423)) (node (lf 4228259887) (lf 9150566928849641881624) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 8412616119798322495546) (lf 1745107) (lf 1745107)) (node (lf 2007251) (lf 138001460477984) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 16644137080) (lf 118754235842582) (lf 1140957193)) (node (lf 1107989974220161190) (lf 126457259802696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885001) (lf 1008922871206674508) (lf 16711885001) (lf 16711885001)) (node (lf 2007229) (lf 1130511271360757822) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 954873077803057159) (lf 828759099599880230) (lf 1269787)) (node (lf 5033746499) (lf 8412616112101741101100) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 1144040757645885542) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 74773770190856) (lf 3244321) (lf 3244321))) (node (node (lf 10773348923200854310916) (lf 94568200896536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512069) (lf 1035944469373550644) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720846502) (lf 1130534357749841932) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440973) (lf 666609717644263436) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 891789696731185164) (lf 548875)) (node (lf 1035927981531652230) (lf 774702705905336344) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385855918090) (lf 8043618185729653817398) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288167125515646877738) (lf 134700107366420) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 106507) (lf 837753102634795032) (lf 909828289731313684) (lf 106507)) (node (lf 1369121227842879504) (lf 123156845821996) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307530437) (lf 8412724206189379584058) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1103500666968145956) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 109955995041803) (lf 7305766421785276301338) (lf 14161191059)) (node (lf 102816351084699) (lf 125358956118106) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 1144039658134208588) (lf 122610379350219) (lf 122610379350219)) (node (lf 3187075) (lf 134703462809670) (lf 3187075) (lf 3187075))) (node (node (lf 1279072873855795220) (lf 139647305891916) (lf 909828291207708714) (lf 1279072873855795220)) (node (lf 55531042054213) (lf 8412697176895033917484) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 1103472077786349576) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 7231871349203642138632) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3342697) (lf 792710507210866700) (lf 1597579)) (node (lf 837765199679471754) (lf 9371765728147973521432) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731147) (lf 1008906378532192310) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324271) (lf 138001997414422) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 79174300680324) (lf 11543085063) (lf 909811792090447894) (lf 79174300680324)) (node (lf 12550856883) (lf 16643981364) (lf 12550856883) (lf 12550856883)) (node (lf 14967005383) (lf 8043735289215570313288) (lf 14967005383) (lf 14967005383)) (node (lf 2023607) (lf 137999850209318) (lf 2023607) (lf 2023607))) (node (node (lf 116558232961156) (lf 139647305891892) (lf 108863999754272) (lf 116558232961156)) (node (lf 96114251522628260181950494) (lf 139653412798566) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241869909) (lf 1026937270387376212) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 630578716099051528) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 1144034161180262490) (lf 891820490707484740) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 900819985864507444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909316706469) (lf 1103500665089097736) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 891813890416492552) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3473779) (lf 81370839957524) (lf 10000343173)) (node (lf 103915728511141) (lf 1026904284635693080) (lf 103915728511141) (lf 103915728511141)) (node (lf 1843407) (lf 8486511180285328752694) (lf 1843407) (lf 1843407)) (node (lf 974931) (lf 1130512368456482842) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 15033491552) (lf 108863999754262) (lf 1695889)) (node (lf 11437512784544503578646) (lf 119859250413626) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287234073) (lf 9371954905720602493000) (lf 53332287234073) (lf 53332287234073)) (node (lf 2089211) (lf 1130514568956166192) (lf 2089211) (lf 2089211))) (node (node (lf 48929945329673) (lf 900822189384204346) (lf 765702103586127908) (lf 48929945329673)) (node (lf 12819341497) (lf 8412535047308448284716) (lf 12819341497) (lf 12819341497)) (node (lf 69825498701903) (lf 1144034160576118874) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 7305577260705321746440) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 1144039658134208523) (lf 8781623065464292442182) (lf 12013838499)) (node (lf 1646665) (lf 1144024264971190324) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 1130496974353940492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342661) (lf 666609712812425228) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3506557) (lf 909808493555613716) (lf 1368199)) (node (lf 7449468971) (lf 1008889886529028120) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 9371846811632964010042) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 138003205521440) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 94567328546860) (lf 882790193923620890) (lf 3288473609)) (node (lf 16711622809) (lf 14227767372) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930389) (lf 1117009263874179148) (lf 136904298930389) (lf 136904298930389)) (node (lf 1126034063100707004) (lf 1130525565012131902) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 50031738740763) (lf 981894679258415176) (lf 891813892429758502) (lf 50031738740763)) (node (lf 6644392003) (lf 9371846803936382615596) (lf 6644392003) (lf 6644392003)) (node (lf 140202699612319) (lf 16845283350) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195173) (lf 828747002958528520) (lf 3195173) (lf 3195173))) (node (node (lf 94569074278532) (lf 10201169944) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512009) (lf 1008926169741606964) (lf 13490512009) (lf 13490512009)) (node (lf 9076870067985174806694) (lf 1103472078591655956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 792710503452557324) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 828752500785184780) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 900803493190074392) (lf 58827831894059) (lf 58827831894059)) (node (lf 119860593516682) (lf 9371783759039157452854) (lf 119860593516682) (lf 119860593516682)) (node (lf 7315742797) (lf 137999044263958) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155211) (lf 954846689523597323) (lf 7305793440084505690132) (lf 1155211)) (node (lf 1450159) (lf 136350985551916) (lf 1450159) (lf 1450159)) (node (lf 121510599237781) (lf 1035930175990972474) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800679) (lf 1130534359360454692) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 116553870114827) (lf 8781559990880253329434) (lf 1220629)) (node (lf 9224218816401005428890) (lf 139652607492186) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733373595) (lf 136347495776332) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 1130525565817438282) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 116557561544788) (lf 7453367404769078444074) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 8412724198492798189612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 1103475376321282056) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 747672311913824264) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7453340366678639755276) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 837753100688637976) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695947) (lf 1116992771199696950) (lf 1695947) (lf 1695947)) (node (lf 16040911055) (lf 16442523670) (lf 16040911055) (lf 16040911055))) (node (node (lf 139271) (lf 425995) (lf 108856349032470) (lf 139271)) (node (lf 12550824083) (lf 12214435894) (lf 12550824083) (lf 12550824083)) (node (lf 135254830153938) (lf 954873079279550536) (lf 135254830153938) (lf 135254830153938)) (node (lf 1693419988264583256) (lf 1130507971483648042) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256632912558071889926) (lf 900819990092513334) (lf 891817184522125344) (lf 10256632912558071889926)) (node (lf 17114325179) (lf 900814488306352172) (lf 17114325179) (lf 17114325179)) (node (lf 6510321741) (lf 9371981933915436531796) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 6272523563778688778248) (lf 3326221) (lf 3326221))) (node (node (lf 6509830169) (lf 1035951068926492768) (lf 111063023288394) (lf 6509830169)) (node (lf 56630151028807) (lf 1026920777309929524) (lf 56630151028807) (lf 56630151028807)) (node (lf 1099004218327990436) (lf 134699302060040) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473723) (lf 7453340364479616499720) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 7231817312605183361044) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 8043735262827291246616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843345) (lf 1035927976967716918) (lf 1843345) (lf 1843345)) (node (lf 1007667) (lf 137999044902938) (lf 1007667) (lf 1007667))) (node (node (lf 1302663) (lf 15301959780) (lf 891817184522125334) (lf 1302663)) (node (lf 135802505339063) (lf 12483117114) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900407449987383320) (lf 9371972920119112007752) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1007709) (lf 1130534360165761072) (lf 1007709) (lf 1007709))) (node (node (lf 119309428007061) (lf 102261695397899) (lf 101166076461092) (lf 119309428007061)) (node (lf 104466222612656) (lf 837764093791649836) (lf 104466222612656) (lf 104466222612656)) (node (lf 12913288357382577569822) (lf 1035951066711900256) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293467) (lf 666607518621007880) (lf 3293467) (lf 3293467))) (node (node (lf 15235080355) (lf 1144040758250029158) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 125351037075508) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526599) (lf 1103489670241091596) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 6493920523659648335884) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 6272631656766815633428) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 1035911484293300248) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 102261695545402) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 138004682096672) (lf 2056371) (lf 2056371))) (node (node (lf 1187981) (lf 1026915282100977708) (lf 6272631660065350516762) (lf 1187981)) (node (lf 34638576050203) (lf 15435874380) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930329) (lf 1035947767908483148) (lf 136904298930329) (lf 136904298930329)) (node (lf 69826975096895) (lf 1103490773510832196) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 837756402512576650) (lf 1117002667811340360) (lf 101166210678822) (lf 837756402512576650)) (node (lf 15235326147) (lf 1026915279751970860) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 138001460928574) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7969687068957837836296) (lf 3227943) (lf 3227943))) (node (node (lf 1026915284114751620) (lf 125354526933016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 1035951066443415604) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500738633) (lf 1130496974890811412) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 6272586616372495335436) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 828753600296828940) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 1026904284635496472) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928551710733) (lf 8265042165009354391606) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 137999715434518) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 981868290979348504) (lf 891794097059708948) (lf 1155085)) (node (lf 1450129) (lf 13422362676) (lf 1450129) (lf 1450129)) (node (lf 9003002018649834406036) (lf 954873077803089992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 138001058676774) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 125351036878859) (lf 101166210138144) (lf 46732801155093)) (node (lf 1548461) (lf 136354475212896) (lf 1548461) (lf 1548461)) (node (lf 120410684874907) (lf 8412697198885266473044) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 118755511042136) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 1144030862041055243) (lf 972870984980430890) (lf 6375612447)) (node (lf 125908377182403) (lf 8486529189186280128556) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930430971941) (lf 134702523547656) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391797) (lf 7453250292487068925960) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3211631) (lf 7453376395475658784780) (lf 2483101701)) (node (lf 26941055082509) (lf 8265042148516679974936) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 8486457137089800208438) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452463) (lf 1130493676758532122) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 385055) (lf 12214951990) (lf 765702099425329174) (lf 385055)) (node (lf 11363716796102272647188) (lf 125356540198966) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 8412697192288196706376) (lf 1777753) (lf 1777753)) (node (lf 136905708437688) (lf 1130522265135022122) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143619768341) (lf 954863185889493046) (lf 108858631045152) (lf 18143619768341)) (node (lf 17114325167) (lf 1026915279751774252) (lf 17114325167) (lf 17114325167)) (node (lf 761933) (lf 8412724223781565628506) (lf 761933) (lf 761933)) (node (lf 3260687) (lf 7453115184498247565320) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 1144037459983581280) (lf 972881980096708670) (lf 2885984291)) (node (lf 12027736546106405347334) (lf 1144016568389681204) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731273482279) (lf 1103463281961631756) (lf 57731273482279) (lf 57731273482279)) (node (lf 3244351) (lf 8781532959386884407304) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 693635713455046676) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 954846691000483864) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933443) (lf 900822185156345914) (lf 5704933443) (lf 5704933443)) (node (lf 111830139851395718072385586) (lf 137999849668640) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695903) (lf 1106026) (lf 108858631045142) (lf 1695903)) (node (lf 9076653869361651925158) (lf 116561655005256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 1117002666804592712) (lf 14564368537) (lf 14564368537)) (node (lf 2056413) (lf 138003608961118) (lf 2056413) (lf 2056413))) (node (node (lf 118759605084308) (lf 1144016568994218042) (lf 972867686445547556) (lf 118759605084308)) (node (lf 12617973936) (lf 900814488574951468) (lf 12617973936) (lf 12617973936)) (node (lf 17114603743) (lf 1035953265735155812) (lf 17114603743) (lf 17114603743)) (node (lf 3473693) (lf 882780298318888968) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 139646433312779) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 139646433067060) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941351) (lf 1130514566540247052) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 7305577262904345001996) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110511187370117) (lf 83571943604235) (lf 7969732111551181389844) (lf 110511187370117)) (node (lf 11745452199) (lf 1143997876692402200) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076821) (lf 8412670162993851039802) (lf 51133264076821) (lf 51133264076821)) (node (lf 9224480056518695862450) (lf 1130500274499485732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 94567328989228) (lf 7305658335394219212826) (lf 1204243)) (node (lf 11585104751532957843482) (lf 119860995244116) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51133398212635) (lf 1026943867054456908) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902398014) (lf 1103503967650562116) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8043618172539877081226) (lf 123154631229516) (lf 7969885243834116915238) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 1144008871808434220) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401323098144) (lf 1130480481410842632) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162411) (lf 891787497707929608) (lf 3162411) (lf 3162411))) (node (node (lf 10847144907794593103878) (lf 139648178307096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081294923) (lf 1117018059967332404) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030211084331) (lf 1130507970007253012) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277145) (lf 7305604284502109274124) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 765688905285763084) (lf 548869)) (node (lf 819750800901554310) (lf 7822194189957278826520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979607107) (lf 139646433312820) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261609034) (lf 1103500665894404116) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 900803497552822404) (lf 83572212269080) (lf 7969759133148945661972) (lf 900803497552822404)) (node (lf 16040583343) (lf 11543347244) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726246480931749908) (lf 981886980462428218) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2040053) (lf 1130511269615927332) (lf 2040053) (lf 2040053))) (node (node (lf 5570256915) (lf 102258474123275) (lf 909828290133966874) (lf 5570256915)) (node (lf 105015911276715) (lf 136353669906516) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961242) (lf 1035953265466703948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1148555360443547838) (lf 1130514570432561222) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2214764557) (lf 136348502523980) (lf 7453277332776530870314) (lf 2214764557)) (node (lf 55531042021443) (lf 954857686116761644) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 1130488177992351752) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 6493992579054663139336) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597575) (lf 3359079) (lf 765688909446594572) (lf 1597575)) (node (lf 783720904639398026) (lf 8043600154838469885976) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 9371846809433940754486) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 138001460477974) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 83572212711448) (lf 1071938082557460500) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 15301640244) (lf 3959873587) (lf 3959873587)) (node (lf 14967054535) (lf 109958276939848) (lf 14967054535) (lf 14967054535)) (node (lf 17114783927) (lf 1103500667102363686) (lf 17114783927) (lf 17114783927))) (node (node (lf 954846693886673028) (lf 136347495333899) (lf 909820588183601184) (lf 954846693886673028)) (node (lf 11732412989545260630046) (lf 139653278580836) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956382669815962) (lf 9150593983432754987092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 1130534363252768862) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 1035947770391609434) (lf 7453376415266868084784) (lf 6375596055)) (node (lf 1026937276696404162) (lf 1116987273641803820) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 107598678076771388835266596) (lf 1103490769484300296) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 7969786148149640167432) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 81366008119316) (lf 4630683653)) (node (lf 97318390292621) (lf 9371846792941266337816) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 981884781439172662) (lf 16040845519) (lf 16040845519)) (node (lf 15973843120) (lf 1130507970409906202) (lf 15973843120) (lf 15973843120))) (node (node (lf 1187975) (lf 14228185172) (lf 792726996127137814) (lf 1187975)) (node (lf 34638307581975) (lf 109963645616186) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 8486511190180933402696) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007723) (lf 1130507971886301232) (lf 1007723) (lf 1007723))) (node (node (lf 48929945346057) (lf 1026920777309929483) (lf 7453232293481722200100) (lf 48929945346057)) (node (lf 140200551833775) (lf 7379517379178834346028) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826911) (lf 1035947768177016922) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 666607513789169672) (lf 3227927) (lf 3227927))) (node (node (lf 6644129827) (lf 1117018060974129252) (lf 972885278631592004) (lf 6644129827)) (node (lf 15503777987) (lf 1035937872303685684) (lf 15503777987) (lf 15503777987)) (node (lf 57731273252903) (lf 137998104789004) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 1071931485487693832) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3416479) (lf 101165002129428) (lf 319495)) (node (lf 7449485359) (lf 9371927857734559154200) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 8486403096093294919738) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 134703328296992) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 17046683655) (lf 738675003700281370) (lf 2214731789)) (node (lf 12416639129) (lf 13422641224) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 1026937269984591948) (lf 14564270233) (lf 14564270233)) (node (lf 1941725) (lf 1130512370872401982) (lf 1941725) (lf 1941725))) (node (node (lf 3959644179) (lf 954873081225707592) (lf 7453277330577507614758) (lf 3959644179)) (node (lf 5570617411) (lf 8486403088396713525292) (lf 5570617411) (lf 5570617411)) (node (lf 17114587355) (lf 1144050653250650218) (lf 17114587355) (lf 17114587355)) (node (lf 3277089) (lf 693629111553441800) (lf 3277089) (lf 3277089))) (node (node (lf 88255274414894044026257412) (lf 10200973336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 119310502125765) (lf 116555346772020) (lf 119310502125765) (lf 119310502125765)) (node (lf 1071983720075411622) (lf 137998641578004) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457357) (lf 8781316788803793485836) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 909804095509102604) (lf 286739)) (node (lf 8486322024707295297670) (lf 9150359763266782461976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 8486340043499488362550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176132714901618730) (lf 137998642249748) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 221195) (lf 837753102903230488) (lf 972878684514615316) (lf 221195)) (node (lf 1369121227842879504) (lf 125355869110316) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510330785989) (lf 8486529196882861523002) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523817079) (lf 1130525563267301412) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 9060319284) (lf 7453340374375221149722) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 126458467762266) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350171) (lf 126450951569484) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 138001997692998) (lf 3195139) (lf 3195139))) (node (node (lf 1279072873855795212) (lf 1026937269984591883) (lf 101166479114282) (lf 1279072873855795212)) (node (lf 55531042086981) (lf 8486484153190006341676) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 1130493675550572552) (lf 15504023779) (lf 15504023779)) (node (lf 3506477) (lf 7305658325498614562824) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3359083) (lf 909828289194442764) (lf 1335443)) (node (lf 1417261) (lf 7379535382582227583000) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1026920777310109750) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 138002265882646) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774698310208405636) (lf 11543085067) (lf 972862187813158934) (lf 774698310208405636)) (node (lf 12282388643) (lf 17046683700) (lf 12282388643) (lf 12282388643)) (node (lf 16577716423) (lf 8265096218100487585864) (lf 16577716423) (lf 16577716423)) (node (lf 2039929) (lf 1130534359494672422) (lf 2039929) (lf 2039929))) (node (node (lf 116558434312324) (lf 837769590141796359) (lf 111063023042592) (lf 116558434312324)) (node (lf 12819325111) (lf 16643981418) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 9150611997831264501844) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 5682227753418909384712) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 1144034161448697946) (lf 107764488405060) (lf 14966841503)) (node (lf 1026937276495052932) (lf 100060658843700) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 1130522262853320712) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359035) (lf 909828288926007304) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 6051225691885624573972) (lf 11074084997)) (node (lf 97318390243469) (lf 83569997873176) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843401) (lf 1008906379203444790) (lf 1843401) (lf 1843401)) (node (lf 974899) (lf 1130514567479771162) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 15033171979) (lf 111063023042582) (lf 1302667)) (node (lf 105015777091763) (lf 123157785346106) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769369) (lf 8486529204579442917448) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056411) (lf 1130522265537675312) (lf 2056411) (lf 2056411))) (node (node (lf 48930482233353) (lf 954865381221548043) (lf 7969786163542802956324) (lf 48930482233353)) (node (lf 12819341489) (lf 8486322023603420708908) (lf 12819341489) (lf 12819341489)) (node (lf 69825364451407) (lf 8486529217773582450784) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 7453151213295266594824) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 1144039659006836836) (lf 972888577166475338) (lf 15235063971)) (node (lf 48933166964805) (lf 116553870311476) (lf 48933166964805) (lf 48933166964805)) (node (lf 65427854647335) (lf 1130500272888872972) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162439) (lf 6051198665889813790732) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3539325) (lf 972858889278324756) (lf 1630343)) (node (lf 4228243495) (lf 9150593950447406153752) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 981886979388571706) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 138003608223776) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 900814488306286599) (lf 891797393312579610) (lf 3288604689)) (node (lf 136351858475160) (lf 14630469708) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709622493337) (lf 1144030862041055308) (lf 123709622493337) (lf 123709622493337)) (node (lf 2089087) (lf 134702925938750) (lf 2089087) (lf 2089087))) (node (node (lf 85232590957989897410068490) (lf 1026930675532202056) (lf 909828290939273254) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 954857684640301100) (lf 13356277955) (lf 13356277955)) (node (lf 17114587343) (lf 137999716098084) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 7010456377123196321800) (lf 3227941) (lf 3227941))) (node (node (lf 125355869642914) (lf 116558433779736) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125705) (lf 1026940568519524404) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500755045) (lf 1130493676355878932) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 909804095509020684) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 7453223273088327909388) (lf 1106053)) (node (lf 58827831861283) (lf 954846689523826712) (lf 58827831861283) (lf 58827831861283)) (node (lf 119860392116362) (lf 900819986133090358) (lf 119860392116362) (lf 119860392116362)) (node (lf 7315742765) (lf 16441933846) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269899) (lf 954846693215076376) (lf 882786897804951572) (lf 1269899)) (node (lf 11879686289) (lf 139649520484396) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 9371981919621785370682) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 1130496976098770982) (lf 8523800631) (lf 8523800631))) (node (node (lf 3556941843) (lf 116557561364532) (lf 972862188887408666) (lf 3556941843)) (node (lf 9224227823600260169882) (lf 125359358771296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066955) (lf 139646433312844) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 138002266128458) (lf 3293443) (lf 3293443))) (node (node (lf 2214846491) (lf 1117009264881107028) (lf 7453376411968333201450) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 1008900881645305900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007331) (lf 1130496974085505032) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 6494019600652427411464) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3506539) (lf 855760901994168332) (lf 1089541)) (node (lf 24741897609229) (lf 900803493458673688) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695943) (lf 1144014369366573110) (lf 1695943) (lf 1695943)) (node (lf 16040911023) (lf 16845176854) (lf 16040911023) (lf 16040911023))) (node (node (lf 253969) (lf 1138740) (lf 111055640723478) (lf 253969)) (node (lf 837769598262853778) (lf 116560447045686) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135254427451590) (lf 9150539933640156676168) (lf 135254427451590) (lf 135254427451590)) (node (lf 1693419988130267224) (lf 1130511270018580522) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10256632915856673923078) (lf 100064618446902) (lf 909831583300042784) (lf 10256632915856673923078)) (node (lf 12819292335) (lf 94563100688428) (lf 12819292335) (lf 12819292335)) (node (lf 794717) (lf 1117009263874359380) (lf 794717) (lf 794717)) (node (lf 3162383) (lf 6493884492663606050824) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884619280) (lf 123154631311456) (lf 118759604682840) (lf 10625756950164884619280)) (node (lf 12027628456416746422278) (lf 1116992771199516724) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9003074083391570215076) (lf 137997836943368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 7305793433487435923464) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 7305604288900155785236) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 8265096191712208519192) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159128375440) (lf 9371981917422762115126) (lf 123159128375440) (lf 123159128375440)) (node (lf 811091) (lf 1130534358689366042) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 15436144742) (lf 909831583300042774) (lf 1433735)) (node (lf 135802102669479) (lf 136351925076026) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 1035937872572366920) (lf 15101272277) (lf 15101272277)) (node (lf 893021) (lf 138001461477438) (lf 893021) (lf 893021))) (node (node (lf 119309428007049) (lf 102263910383674) (lf 7453340379872779288612) (lf 119309428007049)) (node (lf 12752224440) (lf 837764095804915756) (lf 12752224440) (lf 12752224440)) (node (lf 15101321435) (lf 9371981940512506298464) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 693629111150755848) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 1144040758518464614) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 126450682921012) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526567) (lf 1103490769752735756) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 828743704692031500) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205138888510980100) (lf 3441023) (lf 6493992585651732906004) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 9150620972045170425880) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1116994970222952506) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 1103473179177041956) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 1035922479140667399) (lf 6493992588950267789338) (lf 11879456905)) (node (lf 32439015923739) (lf 868428) (lf 32439015923739) (lf 32439015923739)) (node (lf 9150593986187708924056) (lf 119853881704524) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 69826438225983) (lf 1103492972534120516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981871590588432522) (lf 1144024265844047944) (lf 1071957877524906022) (lf 981871590588432522)) (node (lf 13624729795) (lf 1035922479140929580) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 138002266234954) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 693629116385280008) (lf 3260711) (lf 3260711))) (node (node (lf 125355869642884) (lf 126454038577176) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270217) (lf 1117015860944044084) (lf 14564270217) (lf 14564270217)) (node (lf 1621353597059760200) (lf 1103478675661520916) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539285) (lf 6493947545257412608012) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 7453232280287582666764) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1035911484024455192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124504285601153092) (lf 8412616117599299239990) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429720636300764741676) (lf 137999849668630) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 24740152582149) (lf 1008889888475185176) (lf 7969903248337021779988) (lf 24740152582149)) (node (lf 1466419) (lf 622644) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 981894675969966152) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040055) (lf 1130507971215212582) (lf 2040055) (lf 2040055))) (node (node (lf 5704687637) (lf 126452897726516) (lf 891803990382395424) (lf 5704687637)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 8486484175180238897236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 138003205652568) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 1008926169741606923) (lf 909828291610361904) (lf 2080595991)) (node (lf 125908377215173) (lf 1026915280154820652) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 138001058430984) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 7969759126551875895304) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 891789699013197836) (lf 4630585349)) (node (lf 59926672416805) (lf 8412616101106624823320) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972619) (lf 954863183674900534) (lf 14966972619) (lf 14966972619)) (node (lf 1144045712428351662) (lf 1130494776270176282) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 647199) (lf 12482723851) (lf 792723697592205334) (lf 647199)) (node (lf 1387172460461588500) (lf 126456051843126) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287332425) (lf 8486484168583169130568) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531563521802424) (lf 1130525563669954602) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13745439023113) (lf 981884780365135883) (lf 999910174259494944) (lf 13745439023113)) (node (lf 17114325151) (lf 1035922479140732972) (lf 17114325151) (lf 17114325151)) (node (lf 15101305051) (lf 1008926170412744794) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 7969624018563054534664) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 1035953267681312868) (lf 7969885260326791331908) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 954873077803057204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65428391796839) (lf 666609718919331852) (lf 65428391796839) (lf 65428391796839)) (node (lf 3277119) (lf 7969885227341442498568) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 8781343814799604269076) (lf 7231862348606289805445)) (node (lf 1433647) (lf 9150539907251877609496) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 7822320309438543102010) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 138000118136864) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 1138794) (lf 972888576092618774) (lf 1695919)) (node (lf 1107989974287311026) (lf 119860189937736) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101272265) (lf 1144024264971468872) (lf 15101272265) (lf 15101272265)) (node (lf 2056381) (lf 16443179112) (lf 2056381) (lf 2056381))) (node (node (lf 972878684850651272) (lf 1144016569262653498) (lf 8781623046772594769956) (lf 972878684850651272)) (node (lf 1597507) (lf 7822320301741961707564) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 9371981942711529554020) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 891787497707847688) (lf 3490077) (lf 3490077))) (node (node (lf 55528894275619) (lf 1144050653854679160) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259970569) (lf 981901273039798324) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143297191) (lf 1130525561656688652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 7453151215494289850380) (lf 3342667) (lf 3342667)))) (node (node (node (lf 110511187435657) (lf 10201653272) (lf 828753600833699860) (lf 110511187435657)) (node (lf 12819226795) (lf 11543150636) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 954865382698156090) (lf 48933972254741) (lf 48933972254741)) (node (lf 991349) (lf 134702523777060) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 1116987273641295883) (lf 7453232287984164061210) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 123159530176596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909905947) (lf 1035951066443415628) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544365527102) (lf 1130525565414785092) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214813717) (lf 125353386082380) (lf 891803992664358950) (lf 2214813717)) (node (lf 15235375299) (lf 8043735273822407524396) (lf 15235375299) (lf 15235375299)) (node (lf 15101321437) (lf 1103463281693196296) (lf 15101321437) (lf 15101321437)) (node (lf 3195179) (lf 909801896485847048) (lf 3195179) (lf 3195179))) (node (node (lf 10847144912193109417990) (lf 774702702281457688) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829174317131) (lf 1144039658134208564) (lf 58829174317131) (lf 58829174317131)) (node (lf 59930564976683) (lf 1103489670777962516) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359067) (lf 7453178237092054122508) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p39925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c2e00383b8a5f7023c0488e40a5ef072497ac05503d902d614186d10d9a02d497a52b39c82067c7104e7d812a4a526f7c85f0e8502d697b8283012a4acc10a80c9032a06bc0d592fb012209b405a806d1cfa387471e8e5b1d1e03bc21992cf027604f40a18def1b1e014c04040b5842a0a0c04a92b325ee4bec1368091035e065406486df0db6095405a8e611c463b4421993051b364c2602580aea59f0194967530782760202982c065007a03ac0a1930180e64a5e06192970e4902d610a8283012a4acc97b92fb037a06ac0d7819501ba1b7c36d825500da08c497e9301012a1b3c05a80ef25f24c0e20a8e6aa60309b404893010f261c3439b8e251dba019421980c2a60309b414652ff850601b497ec2d3040d4bee141806d040e0b4c75952f78dbe1b6c14180952566095400e92f7019202aa97cc26d01221b3c21686031722086c3bf87110e72030c0778e3b0a0239ba97bc2830da21b3497ac34b05a64ba2979c02f258e00cc36780dd035e10647118e1d1c2a38bc71982310c0614045c852e98dbe0d72743ce871b1e0f4c7444ad38da21b341098ad90c522b4a96cc26d01223b347458e6b1e2a08c4077843325314ace36892f2842b1b7c36d86d1042a4b6404a92e903ee0a0c959825525e7074411652d387ca0eaa0fbc1f725a54bc616092dea5a74b4c9598ed4a5a74ba475792d9012a085411786df0db61b44144825504fe08b401792c71cae023c96992ef01de39d2969c6d104fe4b6404a822d004a4b4c213929301c206bc79352ef84c6019c94c52ed85060d2c975c2d306b94ba696c805525a64b9e04a80aca5734ae43b852e5833e04c2971c28305c14b86386874302654b7e145922303f54b7642f8770a5b701ac04052d9842a4acc96a52d790c21d3a96ac6df0db61b4412c825d013209fc96452d3842a1b7c36d86d1018a032c14b80f504b24b4612e92c9839608b2960c85f0f9d3b864308738842b0854770527d8dbe49f2709ce13030202546f2529d8cea19a403682e1251d085610a83511da908569588ec3042a08c474a82331bca015404a82610da21b3c73a929d259236e405580c9251205e416082d31cae38e47578103037e4b02967c103259b030c39d92cb8e261d1c09952c980aa025407880aaa58f06ac93852c580aa02aa961c15101014b060338143026207ec95fc749107e1dda95ec13100e64aee3a192b990be1c9295bc3ed09614ad64398846a5670d4477052b18da24a8e04c92a2a41f026c90752af8e321de2956d22909754aae0258080a55321d4952c867106108567708a930da22a0c45892a51d86085445688af0d9e2a2c0fb83511cea3b540779299084e101420a8f18a54f1de406187190e7d4a9636892a384fe08a20fbd29d1ce907be0f7801d03ed4a8636886cf253f025c0bc529d833238e294dc1bf03f54a6614580c30f264a5e42f87369c2705fc0c08e131bca4a5602980aaa5271b3c217842b25233c449148f18a51f1b4436680d501ae0d2a946d2831d294a2e36786cd0ce619a454b8a8b13ca152c54684e309694a2636886cd250f0324065834aa50b01b414192838392081a940c06b010d49fe24b812aa4fb03dc1ae527b803e49e601981eca4ef01448fd52758d2a49ce37d872390e21c8c431c8630db149c636886cf24df025c0be51df8d1e477a936c6730cd20f2c22184b4a4d719cc33484b6a4d318cc38247ad8d5a0b9c15782de8e431c843d65255a4aa1eba933c1d303aa19f238fc71f10b5494629b9250a4cb1a442f986b0a4c705ac0c652618d1e495a92fc8530f3b219c3ce525d839e00d292dc6970df91e9e43987a6a4b31fbc4338812a4af1b1437e525590e61e6a908c2bb0f3f1b64908879ea4a719fc35a5251836a15ea425c84b0cb91fc642b87f0a49f01640f8524d8fda1ffe43987fea4971ba41ac46bb8d0e1aea924c6d106220c4c1598226a48f48fc33e52458eb6490e42b879ea4830a7414a80e0a47f00bc0188598a47b07641408226a47709fc112523984fa089a385c45b08c60e4c00a87c710be1c2a91bc579246b215442b8814a4671a242d886e7093548c600d8031075148be04c81cb04fe089a124c1cb04920892916c335062148ae03580f7010148a604d843d06ee1062913c125005e07ca912c28d24471dc442f8792862b1b4418d8314a4431b4418a47bb90be1eea90fc6cd243b0c74376521b80de1aa41e552198faa485e41f8748a42b034c06c8034a4271b6440f921190ae21a20e7c1cd039e19f2259c6a9096601bc21e83caa41f10fc20c520d8d3e1aea905c44701c14826335867709691b0634386c0a40f01ac07b8084897312e433684b2a40b15fc37652039b5614046d95201896a12cc35491fca3ff026c1b88410a3fb10dc03783e506de0f2a8fdc06b01f20fcc04251f9887215ca8fbc06b086e0fb41e551f580d603e41f98082882310d420851f38d26133c35a51f18a5e1b24201861523df141436c87ff23db21cc43151eb850208a28f4c6c90c2a100c30551e78cfe1acc2d191e590a62076433881ca3c71b643c6884510d54786364852f0806142a8eac5df23a9114629585068893112422880e0a3bf1acc37d91dd90a2476e4398870a3b304440bb51d78cee19b42f485e3050a081a235c67f0d261ad2234c46908d600d28eac1d104fa083a358c67f0d61) (ReplayFast.packedGroup 6 0x1ec49d24d75827a39144568df88f5f1b3c58886cd16621b743d78b2f24c2151c2a58b1b09c616123d7c6610cd213a435f47ab8da22b549d287af0f5621cc597879b05da27e4555813d11bb1a1415182ba8f5719fc3d58aaa90f71b4456a86df0d8635d47328e2727920d5c46e82ed15562cbc3d582a305f51eae3668b310da22b5433886690d861ebc3d987b910e6215c3e288510f5621ec9e58ac1054e1a5c16581f927461bec2e186270bca2ca246ec8dd13f2050c09e8da11bfa03dc99253cb85d20b9c59789f90d1e051435a53c98dbe0d629d2c6d115aa1b0c9d253c788323ba29e2c22d1d694f0e0df9353a6a64a6a9e0c3511c894efe10f877f10c21e5414853bd85460ae29ddcee9085a3bca9dbc0970da24eda9dcc1ab06954ede1158229005e036c93853b587be00fc03b53b38b124ec62f791e6a75f025c9d6c6cf0da24ea29d5c0970d9e1b4401d8dfd275304240bd53a7854e0c8c17d53a585f60a8c555487190e621c493053a38cfe0a8c17d87af10e6214435952e99c82180c7274551a406361a0b6c16d0aa2394a37fc6ff05124ba29d0c43b01c14e6e13082631d2d4e0e2238572a6ef019475f92d9034e04e2977c0651b2e3b0475c814307b201ea963c42f08564dda389c5df09751bfe389828925de021c14386cd0da2279437f938303564b1c1a5801b05a64e7470f8e5d0286364a9c1c6cf15161b44541816b269a4e0c9c2c0f126111bfe38989e50d9e2a2c3688a83115a1bfc026816b2707361c71d81431c2922b608492c68dff0a2497780870e264e749b38115115a22bc3678a8b0da22a0c3668a970c4e0c7c3618a7f0d0a0a8c15d87a50f361f14439887b0f5e0be417d826102da4a642a786fe8e270a249778087050e1b349cf80dd035606bc389863ea51707240f6471382761c4c94a9383270a06049458e6ea70b4a2c7295383a516377a94ac0c9019e4a52389c6690ce612ec2ef8e5d0e2638fa9a6d383269a37040bf8dc4a69b061c0c08de8a5df1b743308673272a0a1c9cd934d270a055c0a8849d273e032498492ef01d203bc6e3539f8d9a1b449d053758d0a4dd2977d2b1115e2a249778a7f023e37d29c2d34d27364e5495886dd0cc219cc9ce801b009a01449c292c7094203bc4f292fb25624bbc544811b1be94e7603580f901014d36958939527360a1c36686d1269a4e74963813b25f64e7c9d0c2e706954e7e9b381af25624bbc9458ebea73b4ac49a692c725f64e549b3939b25de365c72f8e2102862792977c28704c6019c36692ef084e18fc2dd922526714d360188029272a0a1c9b3939b04c607e403392b10d9e1b345458a93115e4a6421384050c7e10642dd934d1d754e6e36786d1032a4a7c9b1537585464dd29b1d3631c2a065c70c53998bda48a49a64ee181863b843bf539790be1df29cac28926c14e4e3678ebb24523ae29c8c06704ce1c3606187370e1a4e3e3c98290a71b024c21680c30e6e1c343c99388a717026413f86d1045208bc977538984ce0a429c3c84f0ee94e1600d804b009a4b1c9c1cdc71bd6061471d53818eca4dfe4278728a6bf1b3c6d592291b514cc6033935e8e2705fc6f94087816a4cc43898e1f010e066472e53318da2022c04780911c7e3a5c0d593308e2703bc72e4087816a387c032821526f2099c061873b0e261d1c3e980871cb94df61609316810f01949bc937d0276050c09e81451b2637cc754806b009a021c1f783f51d463a8475683610b820efa9bed36f26f7019409953798d9e10b421893779d4a48a4751531780ca4c5a9b7c0fd02064dba9bac2b924aa0bea9b9c8730f5d4dc62e185cd1e1d4dbe9638e3ea6db03741a5536b8d9e4da604d8414a6cf03bc0768d8aa6cb1a1415c925f0d654d8e0cc819f1c754c9e3bf932705194d8636d8646a6bf00ec039535d9d4a1734783473390c21cca9adc2c1253547b63678e3f1c9e17349148e4c8e47197436c91ed108d1bf639186fca6b319fc3919260a56b197495a881aa6af03d49624711845e024c03386d10d9a1ce439d87110e261f743ba81ff03fa0b0400992890696102406880a5016237329aac09100ce06fc99c935384361dcc9a8c8610efd4c7e98f8774a69f019c99c534d9d4a36ac99c80ed24494d2e39b885f0e614d2611e828ca61302549845337886a4cda9a3c42d08623c1a38ec7d901861c743a047198ee21de438687190e4a1f5c98553458e76030a9a1c0c30e6e1cec38687130e4a1f4c985d30b00ed4d0642787d2a67f1de440687d6a67b019c0348ea2a67706e41165339837e07f299bc095266b1b3c20a533386ca0efa998d27104fe4cbe017822ca65b1b3c216843126573b349148ecaa5b303f408192c71c8102d610a80b525b24ba2994c073000604c2993c8610f294c960268080a5e7026c21a80e0a5b34b54958828300da1b4436786cd05a60d2c10380cf01ba06540d781ab006606e40e4841925e64b647308e4325f306046e752d980ca4c9496c92f9046208cc6e452d980ca4b62992cdcd1c824bf60c08e5ea5e7033c95892f31c4102d6141806d016a072497e92e8a6434c84061531da63a030a991c84f0e8d4c863a3931f909e1cea98ec73d242e04c298dc6710cd24c6621b85e2a62f030c39d93158e261d1c09c5313851e4c4638c8798a61f4c3472981a71c294c360cf81a31c65)) (q (ReplayFast.packedGroup 6 0x6ac0ca80dd01b6035406780630d9e1b440bd802f006203f420c81310e9220fc39e87d5018609ac13682091dd23bcc2dd85df26663b9a9f3c07101d64d9c07293e71cc14fce13582611d8d4eae3e7930b032a018c9d5873aa7cf05940bc80eb1b8e4cdc9f38e6aa757213c3a381369cf750243e7930b035a06ac0ca80631dda39bc75f80eb012209ac73d80c30e76213c3a393f29cf706b406e80cf0d9e1b44a1e93ab1e291f3e9858deb035a06ac0ca80dd01b6035406780630d9e0b0473d8eab1dda39bca0480eb02863afc048826b286e3a3c01e930500e61c9442f87cf287a3c5491484191e1600cc1af8371041e3bfc2dd83d3077550f606e80db0d9a10a42168f0b1e4e50d62ef863ea81b180c78a4e7b9bd6036c06786cf0da239ec9d6d3ad27f23a5a9d6cdeb275a4a0c9858e5d028606ac74f940d032a018c048826b26014eb601d93af1be54b1e031803f07be01d2941c6cf258d39ee06e80db019e1b3c36686d11cf610ac219842f252618fc2ef93ab1e0d39ee98592830faa20fc3a493ad1cf600f494187cf10be1c94a04930b00c650d472f80eb028601caa1dc2731d8550d673d92830fa6213c39d816502f206540318071012209ac06180eb26ce3984a1a93e78c064f9a73dd2830fa6213c39d82c10356065403194371cf63a0c72d809104d603ac061528da8121b6c32385df1d723b2c773826b01da0a42941c2c101b60354946943b25063a1e06e80cf00c601c43678e8b24521064744835f06e23a1c1db4e7ba81250dc73d543ba51a50d6a0482c1261606ac0ca80dd01b6035406786cf040e00cc20c8e6b1dd23aec0489434a51b5024160930b02ca05e40d5819501264a343018eb51cbe09cca1b9439a60a39eaa1bc0db01aa4a0a946c2c101b603540319437287216ec999928d0bbe4a0c744528d8582036c06a928ca873037406d80d50d9a083c31f81c91d2950de0499409261606ac0ca80dd01b61b34a1b863f0126502403185bb2666177c7738e69286a3ae2a1bcef31cea3b0ca1ac26b26094c2e0d68e33284206ac7138deb1c3e5024710826b1c3203ac0ca80630122030c39f880d10821cec42787d30e6e217c392816502f2037406d80d5019e1b3c9858e390c0638bc20c8033283e50962dd8208a617037406d80630d9a18fc2ef85bb1c5a38dc1ec930aa83f1bdc31853ab883200c40bd4deb9bd650929d4c0db019e1b4494d81fb267638826f5c0711bd64ea407593671cc14ea6a0f8195019e1b3c36893ab04de4af49f68143275150ce06d80cf0da24a6c0fd942da676397a95ec063265220343bc81fb001e001495e4deba83e06b40ca80db019e018c36893ab04de37aca168e6f02864ca44068779253607ec99d8ebea653018c396874b265137ae9d5826f283e065406d806301d603946e393af282637ac72f813f01fe4a6c95f8130a85b4eac137941f032a037406d80630d9a50b441f873d0eee07ec0ff800b0b76030c31f943188664a4aa16d3ab283e06ac33a866903f20b94366942d28622b1298fd31f03fd50c637b93e78c8639d29d5d41f0356065403193ab1cca03ac0a193e700e550be73592291cd150b63a481952857018c0a18136a85320fc3df53f3832a033c03186cf0da2050c9f98130a83f507ca12c1ab0dbe50941ac54278c8638e2a12c1ad1c6650840d58e2704de3864075819500c6036ca1280c30e6e217c39293af1bce00ec0a48072a84b02440468e212847504c6e154218d9e10ac2178e2f245238b2a0fc1ab00c60b1c9d58e6501d6050c039872510be1d0c9d653f9a7f208b29d6c1ab1cca050c0ca8063275a37f407f8132a75b033c9d6541d9d8e0b1c711541b8d9a1b4413c93b88ea34c8c3a852c981324b22a03c1cb280d506620c8ecc8f97213c3e5541783960962a0ac2751d2d1f663e187d8a8270254368824704514d2e9a580c2a823015412581cb03d9503e39c80c2a81b03ac72e540b9d620bd4763540981324f7a6e8c18127c23742a03c6d10132091411553ed827e4fb2a02c1c925fd38c67368e30a80705ac531540180b24a2a9ffc1811b854ff60818130a7f70bd410c53a380da4e8a9fcc02f02f54fde0488218a59719fc965531b8c6a4c6a9e8c0970d9e1b449e853f584ea08b29efc6d127bd4ea69d48dea8e271c4c31f53f381fa05ea3d8c8670f614fc69918764a7df20fc3c153ed829238629f5d3af1bd52156334867310a94fa614c81eca7cf1c9442f8743026d4f9602c8124a7c708bc14753e1812a03cc12792c4a7bf074413e822ca7bb046460353db82ae12d23c2c785002a1c5e4068716a7b309dc10353d78d664f5636c885310ce21929e9c08127a3006c0bd53cf812e4ea2736ce6d1c32053c6c24e6d828e05146c54e319c6239b40a18daea79b19a433984b4a7971b7c0a88356a64b032406a9324a74b190c1ac471f8e3e1fd29d1c27725054b2e34786b29bf3086c6bad2cb0f0121ee0438e989003219c40048558a8e12d23f7c6270c8d1eae42b88548d6b1cfc06141798da22b543668b310dbe05e418f832315820d5c17482e7165e2aac4fc867f0d1e0a8c3d582bb0f4a1f1442e86b5099e134458d844f15cd1eae08c89f882f31b4446f86cf10f61eac0bc8e3a8f571eac43d88df0d9e1b4470a8179835605e23d7c8670fdd1eae43d87ab1aea27e43d7887510ce) (q (ReplayFast.packedGroup 6 0x4d0c2149302a687018c9a152f7a5c2021c06e80db0d9a18fc2ef85bb015e1c4ca0492fb032a018c9d58e5f1ce639a4737826107b210bc38ec71d07794b8604380b527910b26118828a858b0b241628722a54f48a478a4235846a1c8a949c08728123ad438992fb01ba033c03186cf007a06f400a821b06be180c9e340af8db602bc3234e3782864ff26f1d3471e2210a478c40afa52608bc71b82310466378c0574f0f8e6e030a6f1d2e1010d02be9498e37046608bc04380dd01b61b3431f85df0e26502497d819500c64bdc0578f0f254e378c21493371e2d4bde71b82610e531ca442792ef8f2e0a42970c1431b864bdc70e40af8192033c031807b00e60f6401b80af1bb138de04380dd01b61b3431f85df1c6e50240388ebf035e4b647108291278a4bba949c6db010e037406d86cd0c7e177c71b871328124bec0ca80630dbe4a4c12c933725c23afc75c8ebb035e10a496c9298a5c31b6c04386df28124a4c12c93371c6e098497081af27914b8604380dd01b61b3431f85df0e26502497d819500c63c2c78a842925314a4e36f86ff06b138de04380dd01b61b3471b8433085610bc949863f0bbe4dac7834e378db6191c389808728124bec0ca80631c6e1c3496cd3f304ca3ad271bc08701ba036c366863f0bbe1c4ca0492fb032a018c71b80872812065403180711c424b640a192e125dd4a9ea048ec11c6f09843864e2ba5f639040df8d6c9c2b03b43218e609bd348a477346f18de209c41398e9e8de33abc1378ef286db1c949b7436b8c06321a043cde9010e1c4c0ca80db00c6385470f8e33011e4fb4a10836b1c420db471c82710de235b407680e52846388a378c5c31c6d0db604387131c2a37a471980dd01b6387ca1093ed011e065403186cd0c7e16ec3788d6d04c60db26b6d2a703f90dae0438de91c66508470f93ed0e263854047819501ba036c03186cd04d20dac71c863f0b7607f43bc880d0e7e030c378c0ed06db190c711436b810e387c1348de91c6650849f687131c2a023c6b6819500c61b3c36186cd0da238ac71785010c06353464386f105ee386407580c30e7221843bf87dd04361034207861d06d60db40c187229c571c4c70a808f032a037406780630d9e48a420c8e2d06be0dc42e68e2b07a60ee43e9884f0e76030c0758e189bd3021c70f93ed0e26385404781af1c4e09bc70c80eb032a037406d80630d9e1b346f481fd0b764ffc31f8e231c72173471692291c5e10b4061873910c21dfc9d48e2105ea180c10f53ff8dbe0a241ac53ed81b6033c36881b9037e08b47104de980c6021c0d78e270e26385470f8e1901d637a4137877110be1e4c9f6829128394fb60438e1901d61c4c70a808f1c3e06bc713826f032a018c3bc880d0e7e030c3ba884f0f7a1e049d48e21037e0bd4194821f0c56509a9d4c7131c2a386406d941327fd37a6047826f032a037406d80cf0d9e1b449d487790ee21dd4406885f109e1cfc3c987bd01860c9c17a8e21045a08a4019822f08320a2c7178e23085a509a6e7c6cf085a10c4a174087810e373c9f6826f058e37a43898e3aa7db4fb40438e64a867180c75a5223a4460a429f6c087275639bc6e793ed04c609a47308e5f285b0a6495853ed8e2638ec047819501ba036c06780630d9a1b4473183511cc203b49f68e750c7e16ec1488797109e1dd40fe933928594fb6730843327214eae0d78e64a6df0f2c1e680769093219c424865c9d031de4406874b0271394611782189bd3040c0ca806302721d2441f87772865373e72e8087a756373c04383511d39021e9d58dcf26de050c075819501ba036c03186710cd21b3474c80870c7e3ab42f492e100f601cc96383cd07c200dc01d8ea11d5237cc6e8c36f092e0ea26e7c14301d6018c6e78765109e1ca43a380730286065403180030265373e6e8814301d6018c6f4874310be1c943c98073006e00e46e782630521373e06480cf015a373a6f4c19501d6050c0db93ed0dbe37441ae81af0e26018c7408e3d1ca615dc728813301fa03fc6f48059286f055409253ed8da237440a180eb0e26036c0678063275a1c94394885f109e1d0c3cb8e811c86098c145822f046208a47204e81832a040c0994dd1828603ac389819500c60d4472281031ba23a0497093ac9ba31c4c6e88e44a7834f0472153ad80c600f403953aba61606549d593ad028603ac13792bca7cf0a641ac53ada7561c4c0a180eb032a036c0318e3f1d3e4ff49d687471b9605fc4278df30f7a4a549f38e9704d64fae17a8326a7571c4c0a180eb032a036c03193ab1c7e3a7c0478103275a372c0bf8df3252a08bc9f38e9704d60bd49e493e11cf206f46ba8218a7cf08bc031941304963a6473c8265007a0a2c03993c5a6fe1e5a9d6c713030238fa9d5c2c726154b869708724a74b036c06786d1037206fc9e2530b8e26391c06480cf02fe06046fe8dd300a602b2956c14301d6098c95e4e7b830237326f5cec3280e3a523e7c63f1da91c4e06d80cf0d9e1b440d68deb0e264eb47554713835a06ac36f94091cf61f3c3898433274a4a4a3e7c6cf0cd219cc0488093255a3aea389d409035a06ac0ca80630f9e3ad472f80eb0e264c2c0614713a812037406d86690d9a19cc13987131d854c2e98594091cbe050c9d547cfa6161f3c9f6814327d51f3e9f387cf2616) (ReplayFast.packedGroup 6 0x3b40758e61010e02be1a88e62810f02b407580e51b8e4cdc73580872812397c0578e750c061b3c3688e651bce0bd4643840118e9379e05680eb01ca371c99b8e6b010e502472f80af1cea180c0768e6101721c4c97d8e6505ea38640818de71cb6072412792f49bcf018c01e81bd0f0a087a057c0ad01d63852056c0870e26037406d86cf015a02bc726922925ee509a1ffc2f502dd02be76e8e25035e379c05680dd0d9e1b343688e87015e380c91493bb05ea322c643862b25220ffc6374e03a6d6378a057ce871dba036c06e8087015a38940d78e051bce02bc389940925f6065406480630d9e030c39c88610e9e1dfc3ee8e131c0648a4949810302de0bd49858e64a527389c7178edba5c2508a701cee705ea380a743cedd01b6037404380ad1c4a06bc70294091bfa3a1a712c0872812389476e80db01ba02b4702821504da02bc1a88eb29c4b3b7404380af015a4a4c38981b106a20854389808728124bec0ca806301861ce443087dd1bce1b3ca0c8edb245238940088103284638ba712ce630e26021ca0492fb032a018c061873b109e1d1c7124edb815a3b6aa0cc08728123acaa06c6f72819384e73a8ef31c260bd4117816f001e08623a0c74101854c0e29882f50d861b3436886030a02140c9708c99043a087c2058d790de64c0a9d4ce330a0238ba99ace39085a38ba94ad4091d724bdc6fe4e059c0a09ac1368ee725ee3bca702d4091d6a3ae497b94189bcf379c76e8e051b9e39d2702c087281202b46fe80c102d205ac057871325f6065406e817f03024cd4216936b1c5e38146ee93e1252a3a2c11781bd04324d1e3c0884f0e8e37d299ac16b0da24a44705c40507fa31d26fed393085a3b0a6f3cdfd035e021ca048e0b1bce3946a0c943e9bcf37f40d78e0b02d602b40578713010e502497d81950192033c03186cf01861ce439d8861109e1d3c3bf87dd0e8e3a1c70192291bce39d49d58e6b25c2180c205821d014a08bc0588dc69bcf05a40b580af0e26021ca0492fb032a05fc0c08df51bce370c9f093349c0739a40bf81811c0637649f092951ca23a22743c713010e502497d8195015e397c710942127c250e2705c0ad015e1c4c043940925f6065406e80db25ee39a47168eb91dce06041358dd927c24c147444dfd8e26021ca0492fb015e02b4949819500c637f40d89347042a09b4061873910c21dfc367816b1d0e382c7854e8782d61c4c043940925f602bc0569293032a018c6fe81b1268e085413680c30e76213c3a387d30e7221843bf86cf0a024ea49148e6b02fe06047028ddd27c23a1c94a53a982d206547348df51c594d1e05780870e2606c41a880ad01ba036c97b8edaa5271b3c32194311e1650f49534e0b9cde48a40bf81811e2a382c6ef8603252a08bc10e52918d9e4a4275bc6cf1dce3bb491485011dd137f69c985011d7d02b6389808728124bec0ca80631dba4d1c0568e571c8250bc13680c2815b02b476e808728121b3c368943b1bfa321c9f681af1d6a3bcc9d486031dd137f69a38edd02d237f40d78eb7252550fe75a826d1de53ade04394090e26065406e80cf00c61b3c0d8821504da397c7108ebf0a0237d475d8749083220fc1af83710faa0edc1e98eb6a7531c4c043940925f64d1c0ca8063015a3b747798eb504da030c06e80db01aa033c367841927520dc4772543b82ce37f40d793eca52737f4057808706a24d1c389940925f6065403180c30e76213c3a38e631c4b37d47124dfd815a4d1c76e80af0e26021ca0492fb032a018c75a8ef31cca09b40bf8181018637f46e9873927c24a544308e83045e1c3c3bf92929d2b1bdc2aa4e87845e1c4c043940925f6086410e81bd1d2a180c743542fa68e3b74043871301ba036c06a80cf0d9e509c20c93a906e2392a99ace211b86387494a8e51837a39426fac063028604ca056c08728123b7499a9427285e397ca108087281205fc6fa8053015950be76e9335284e0bd4389808728124bec9a3819500c65064061873d107e1efc1d980db01aa19c433485e3285d50d603180c30e7a20fc3df873b109e1f4c1e98361077216eca17c20d05820c9aa13c08728121c4ca12c17925d2395aa11c603081d02b606480cf0159508604394091cbe1c4c73d8e40a83309aca1d533581ba033c99a53ff8a8e4fb61d993c78cd24f1633984baa7531cec42787d306be00cc03183d3284a0ee29b7c2c1040d4d1e76e83b30e2610c46f18e57266e4be66f281811ce93b7632180ae8f9f0d4476e40af810e1c4c0ca80dd01b6018c36680af1c861f3c76381af016a39847118ed10c7e4bdc0a181030b763b4c76583d9085e04cc90c83bc8f9f021c05787131c86037406d87cf265a3b5497b8ecb08523b3499b92f91cc11f3e0439409015e3ac413587131c860bd46b992fb032a037406d80630d9e1b0c36686d101861ce4430874f0efe1f743e78ecb24523b3497092f71daa180c64c8c87043e087420586f309fa140c981c1c7038a187439152f78d9a50d2970c26b05ea0044009816f080e087a3e7c713010e502497d80af1d6209ac0ca806301861cec42787d301ba033c3678ed307b21f3c1dc835f06ca50623e7c0dd01b61b342dd85c10f9d39ce1ec9342815f4bdc13280dd0d9a036c97080870c7e177c2dd80af0e26502497d8195019e1b3c7398e6907b2)))) (q (q (ReplayFast.packedGroup 6 0x1cec42787750fa60ecc1618ea526ba07f400983be8587023c03180c30e76213c3e980870d9e1b341b282c30802037c2b983b707ae37662c08ea88803026439c88610e1e1cdc42f8725011e018c368822d003a00bc0dc81cb1cf200f400a807300ee040409d83d707a637cc754927f1d410b0e1b2806301861cec42787d3058505a604c808f00c6030c0b680870da209d4a038235045208b41178025037205a46e484011e0d3726221873181f60382200c73910c21c3c39b885f0e62023c0318e891bb200f42004169811e018c061873910c21c3c6e4803d1af23a941b281689af3018c6bc4dc98e722184387808f00c63a2c6e48365007205a2986c273011e0684986531b82da379c18f86750cd21b447618f1901324f7c757931b080a0b9471c82c702d6304298dcec301324f7c757831f0de206840478eff1c71488e21c85810ae537ae39d884f0eea3b0c04c93df1d5e0c7c37880631bd606ec0fd82c71c71379e0d0808f00c6111c98d9409050a4bdc75c8f2524461f4c427873b1bce030a98dc087088e068432193b526363c9425393031d2e3af47108147278b0b1c95e4f259e4a389475c4f25876610a479253b584ca09bc74c531b810e190c22381a1011e4c0c986ce971dfe3882981c2811cc5488e36786cd010e111c2b9806324460d941df83b70b760f5c31f828125eb160475e522387663c967128eba9dff040c747c2c7262d05b63e7816c8b973c9c2e5826d0862023c03181bf1af317346b647cf8d9e0ca604d8435082905b6194816d01d639ba39fc5c1192908fe2e68c94846b09d4a09416d846a0ca47938f15085a08fc77685c91d7e180c0b685cb9d561f3c05a416d846a0ca4793808f02ca1b3436887cf1da22cc49c8816d15a91726047808700c61b34368809927be09fc755822d069609c40dc82c103f61de4406873f0186065c737423f846a0ca4793842d011e018c0d0827301861ce4430874f0efe1f7411f940926063afa11fc23506523c9c216808f0342018c13980c30e7221843bf8eab047e3afc30182f5037e087a11fc3291d5608d4793842d011e06840318273018613f42818eff047e3b42161c5cd077d08fe04c827301861cec42787751af21b0c3689299045e08ac0dc81cb1ada07ec74785cb0b920b0c11f87229dff026439c88610e1e1cdc42f87310652023c03186d104ea504c114822d1bbe08bc0dc803908030db420081689de709dc6ee4edd807a01da75bcea30b823ab26eec09b0d9e10d407d8edd08311efe10a8ef28f331d1c04386cd0da20d2c16093771c410ca633486cf065248a49e2436d8072029a194c501046a50c40d1808f1e320db41948ee9050609e477f8eb6865314043cc8ebb06da097c11a8f192862068c047806305ea1bdc6ee82771d9a03b4061873d107e1efc1944ddd846a140478c86f70f323aec17a836d04be068c75281bf1bba0b1c9d44ddd80c60cb43de884f0eea07ea3ccc2352862023c0d1836d04be018c28082751d9a03b406893df1d4a3c6413f8ee90dee1e642e18f168f33030c39f880d108218c21b6c2350a023c64a1881a3011e021c03186cd0da20db475d826d1bba2574774834b05823bfc061873b109e1d1c3cc495d9d761b3436882f50dee257c4ae80e101f64bd26eec2350a023c641b68ebb04da50c40d1808f00c637740618eff81d639aa64bc4371e0e1b34368931b1e2e170464b4ddd846a14041b68ebb0346021c03186cd0da21cec42787470efa3ba41a582c10f311df639f880d10823c6413694310dee10dc7838f190c62170478b436d846a140478c94310346023c6ee877d06d9377607680e51d9a504c6ee4eb79d4a4e447664799a75238dc735436d80c61b4404c93df045a3a9401280330372072c1388e8b018600f439b8d6d10be16ec1b6935c8efb034c11a85011e3250c40d1808f010e018c36686d127be08b475281b904e2030c39d884f0eea07ec160834b27520b1c77442358b7a08d22e2d37f0f0116f6220936a846b08d40b5808f00c63c542de825f04f60a1414382811da23aac7768ebf01da06fc0d085c51e161df420293be8efb018c0618d6d0e6e16ec42f91fd0e4a3bfc9da8f248b8b10a46b685c71e4916f621d82351e2a05ac04780870c863b447318f251d7e4c3413080ed0d9a18fc2dd806309fe3c2c97b8eab037e4ce46b68775080a213c3c0821e89ff03b42148e7289f7488c94d416982d2005211ac08f03461e6412f827b050a0a1c11a8eb71d8e3a7ca108ef0846b1e6406f80d109f613fc28081a302d6023c367841505020a1413d825f00c61b0c6bb8ebb1d9a3a9407681bf0c6e3c5ca108f0723fa3be401f83df00ee1c9442f87710efa4ce40fd82190b8a16f41618234a84303b421785c71ce51e6628081a3011e021c03186cd087618fc32185bb1cc64dac75d8ecd01da098414887970f32213c40687750e7e4ce40618ea5085e4bdc78354199bba0604735530b8c864bd2731c6d1013208b40128e62a5eb0c7c9e44e638dbe1b6c3688099045208b407081cb1cc54a4e00883b69dbb009c0704e8784621bfa731c0f504b9396e3688099050208b401986cf088210626f3c2651bcd389621d86710cd21b3404c93df0e270a04056c5e90c7d021e38980ad01da03940438e431b8a4cdc32194269c2b4bdc3218eca9bcf190c7584087815a) (q (ReplayFast.packedGroup 6 0x23c03180c30e7221843ee877f0e9e05a436786c30d9a1b447938d7b1bd610d43be82f525b34b846438c8b02de10242ff86050dea14f408381050e454a763e8929390c21f7293fc09904ea0382775d29302dd3b7636786cd0da23c2c78886f7191626b417a8eb91b9f09d436880990452372e14d80e09b8f3aac74a8eae911f05a436786cd1e163c4437b8b1490f73a5c11a8dca838f0ecc1db83bd06be0d94789935d1e3105b66e982351d6905a6043816d02d2071c07180eb01da03947328e611b8e09e404a835108723b720e3c0870dbe1b34368887b111e4bb4447887b281249fc0e381690d9e3b9c76392291ad24b649dd8eea911f21ec367816d0d9a021c0e3857300e21b446e783510b0203ec71881610b9e05ac4474dcf8512071c93f887b04ee38540438ef302d24eec97a487b8d9e05b43668087038e15cc2ba816500e24bf4313929d273e39ac2c0926b24524d8c718887b2722373c99a81031bea1d0ca09c85f0ec606da9c8c08f00c6030c39d884f0e8e4e447308e2327bf040c6fa539fa53a4dae36680870cea19a4368931b84f20d2c986c35105c14a7697e862724fe05a43678ee7253a48a49dd52fd82da071c0b487bf0c864bf4985c7bf0d9a0a1c31f80870d9e15cc03886df0ce219a42c0845506ba17a49cf806f1c62220c07052fd82d2071c36780870c8649fc0478e9f1dce3b1c732922926064e6c0cb8ee91c4e3ad47758405020606fc6fa8749107e1e0c0b5821ea5eb3814775529d8de23bae93f816d02d2023c0318ee7094e389c7758103033e051c966528d81861cdc39d885f109e1c943e98075000e0eda93fc3b302da021c0e38f1ea4db05949b151ef81f6173a78fc6cf0d9a15cc33486730b0212da6ecc43107661b3c36680870ae6018c6ec835f06ca3c4c9ae840b07793c4e3678eff8136106276ed29d01c1376621886cf0d9a021c2b98063076e0efc1eb85cd1bb139ae13382711d3120c636884159d760a64114416982da021c33a86690da20c7c0b480e301d603b40728e6106ce0bd46e38095082a10e42e7936b1cd639a472e806f10620b9470c8e751c170b1c6bbc603182110560b480eb01ca371c04a80ed1cc20d9c17a80e3010e071c2e793370829173e036827701c110561d986710cd21b4405685ed1cd639d472e8603047d0d9e72f82351b8d02b633886690d9a02b20e2c74f0efe1f740e2416982da05a404d86cf082905a60d0816d010e018c36786cd06ce109c2b985750b9e05a478384a71c5e3c4c081814702661d0c42f8763036e39aa6b4c28525ed05a60b4836705ea1b4470548318ce219a4366827b0c7e37242f445cf8d9e1b3404384270ae615d40d080630852102c2c08e6b1e26053c03d9381036d0d9e0b4826b034205b4047806301861ce439d8861109e1d3c3bf87dd0e8e0d9c2e781c51e0e38bc08184a70266051c78945cf86ce05a4135808f0342018c061873b109e1d1c39b885f0f260c7c0b685cf1ade20c436682850c7e35a49464d6f80c63c4471c84a7020604cc0a38f209ad309dc1448e14906305b40b4826b011e068403180c30e76213c3a382f5063e1b7c70e89571c720d6413d883092af06840478efe90630c7c04386750cd21b443218f1100de37241728e39058e24ca2e7c443088e3c421b3c16904d6023c0d0806301861cec42787d30e7221843ee877f0e9e0bd40b68547010e1b3c36186cd0b9e07146bb81c70ae6102c1b383b688170f5c2c08f1286cf1dfc047801306ce087c29885fd23dd071e21c816c838b0bd413581a1011e1b0c36686d10a0613f497086030816087c4ab821d193218740de81c7038a08bc37980a50e4635a49ab8d6e8b9f173c418930b1e3120c60b4826b011e068403180c30e76213c3e9873910c21dfc3a7816d010e1b3c36692e124da037c1428edd0ae5173e0b4826b011e068403180c30e76213c3ba873910c21dfc17a816d0a8e1b0c36686d11e3e3a940df821f04324ce430b858d0c0e173c418886710ea1be456c4f1f82d209ac04781a100c6030c39d884f0fa61ce4430877f0e9e05b404386cf0d9a4b8421c8573076e0f641eb85811e3d49b60b4826b011e068403180c30e76213c3e9873910c21dfc3a7816d25c23a82056c27b01593b761db85811d7b0f5c7904ea1810e018c36786cd087215cc1db83bf07ae16ec31f85811e4105a60b686cf02d239e604d8415887e10526f3d2fd1b9905a60d0816d010e379c98d81690862378c2168dfd00de02649ef933526f20b1c73592ad1d9a09d46e44169a63609cc0d0816d011e018c061873b109e1f4c3a3816928123aec1618df39d72388408184a70266051c75e42c3a8120d9421c808700c61b3c3668573076e0f5c97a4169a63609cc0d0816d261a05a4161816d034209cc047806301861cec42787471be638760318ea31c3e040c2538133028e3aa26f9c09904e6018c061873b109e1d1c39b885f0f260c7c3688df301ae39e42538e891c3a4f8c1154e1d8e76213c3ba873710be1c9403180330372072c0fe81fb0b760b1c9368e1d079a3b72744c063283a3b3c7118147026d39e604c873b109e1dd439b885f0f2609cc03186d11d9639e4117822b037207ec1638e2c9cf309cc1464df38132021c3688229045e37cc2218e629be71cdc42f879304e60a3476542c384e6023c0d080630186) (ReplayFast.packedGroup 6 0x1df62058087020a18ac143843b0dea1b3431f85bb0da20d2c1608627063e023c0b280631d2e4c2c9cd930f134d18ae08293c88803037c21a840106ca3a92302c1a1032e3992205c10502d2021c367840b0c0a3b543158ecb0efa10dc37a8eb10e9f180c58846f584fe398a315c0b51d323b5436786710cd20ecc2e685ed161d1816205831f020a023c04380630d9a1b44313843b050e398c1a5863f1d620b042dd86051c2a3a6498582691da2068c4d34605810e0a1c21d86cd0c7e1b441a586710cd20ecc2f482d31d89102e0828169011e018c76381a1111e3b5413980c30e721cec39e8861109e20fc3a7877f0fba1d1c405840b1d961df430294091db63ac2302cec71daa06840b48e990dea3a54768440b820a3b1c0d0808f00c6223c76a827301861cec42787d30e7221843ee8169010e1b3c366862b28123ac4302840b07ae1f3c9118ece8c573b5431584391bb1223e0828ec7034210ec4479409050a3854758860507b23b4a447c10508763b1c0d08d7302d2023c04380630d9e1b0c36686d1276a3a6406187390e762184427874f0efe1f743a3888f1d961df498186f51d62502c96c8ed0911f041476381a102d2023c1d98e25281605bc0818e228efb1b3c99546f5894e3a22315c3b30cd219c42f686cf0d9a3b1c74c8ed51da21bdc2e68d488c0b023c031810527e6030c39d884f0fa61ce4430874f042205a4a058eea8b973aec710836526ee1d343ec83b688173b1c1ff8ed483ef1bc473581f6838f037c06986d1045a08a40dc822f25bd04160b480870d9e1b3414481c700da502413b8105084e102c94a8e150b961efc07d80e1135e18ac4d445cba86205a404386cf0da20dac17a89ad12a63722205c277076637743218de2820b49b40e38277281201b41448169010e1b3c36686d1020a102c1a582c10b96385410a860501f6377407080951352180ca0c4605810e397c07d80e1012a39ea2e5c08f00c6041c161826d01861cec4278747086e37a2205c105038e09dca04806d051205a4047808700c6102c70a8e0501861cec42787470dea35bc30285ca8deb1efc07d8ddd111e0382302c6cf0da218122e5c6cf0d9a3b0c75a86f701f626bc070440b887210ec08382c308160ffc1b5440b886e3b9a1ffc6cf0d9a1b4417a86f719150b0e21d84371e21041e21b8eb8820b071ca04808707660414083864327fe3c7c2e54107820a071ca04810727fe10e42e54107876619a43398c84820b071c13b940902d2023c04380630d9e1b3408286431ca2030c39c873b10c2213c3ee87d3020e1bd41ff87cf0ae63bcc161840b06ca371c75046f5811e018c0e3940904ee04143218e51018601b40b480870d9e1b44623860585ea254c3984105838e50240478063020a10ec72880c30e7221843ee843b038e502421c87ce820b071c13b940902d2023c043806308763944061873910c21f7408281079d6a1efc6ee8dc71dd10416047806301861ce443087dd0efe1d3c0e3827700da05a436786c30d9a1b4462382f5190e322ca1a816f0dee1bd47828011001e041c0828d7b23fe08643be86170c0a2694204488f911e3ba26b7c277281201b40b480870d9e1b441b58d6f1de637ac17a8c8712a6180c6e48f069bd7018c6f9436b8d9e1b447858ebf1e4e48a417a836b1e290ffe39d884f0fa61ce443087dd0e9e071ca048169011e021c03187cf1de60edc161801107fd1f3e0b4808f1e4e3afc3e78dc71e2937a67168e371cd1371e1b294228b97172c75f4c85888e12ea161c73b109e1f4ca0482c31d75311e39e883f101605a474a8dea838f021c33a86690d9a1b4498d81c6971f180c75945c98b923afa4d3d31f01851cde134929a838f05a404386cf038e03ec4d384270c864eec39b8de8934f071c04780631cca065c32186f101861cec4278e270e8e4f7a4d2c53d0e45223e3678099286626a239bc7bf1d3e1b3c33886690da20ecc2e685ed134a269c6a38c8501c209d475a829304262e3a0e3c169010e1b3c33a86690d9a06840e384270e6e15cc3218575111e26b491484a705ca4cd46e39379058e31243158c469b8f01c46b78f210e8639b4a098e74935b109c701488f8d9e109c1d993691bc51cde21386cf0c8650c47938431085a4a9c76e41c78342023c031888f0872190c37880c30e76213c3e98747038e376470e888f087206840478063010e190c37880c30e6e217c3b186cf0d9a15cc2ba807112ae160470c8e31036d071e36786cd010e15cc0318d6f0b023af40e3488f82d2021c36786cd0da2223c3218dc71d563abc37b80fb191626b44d780e105ea50526e3c1a1011e018c44786430de2030c39e883f101605a436786cd0da2371c1d992292522384c17a8c87281a322a709c06f010e4b8470952ed81f649fa970c1a102d23a52948c1a1011e018c061873910c21f743bf874f02d21b3c3688deb252203ec17a81bf25c210244a98219014a08bc0588de49b8f1bc40b480870d9e19c433486cd0da217b476e8dc70b9a26946428d4905ea1bdc709cdcf1d7d371e39c88610efe1d3c0d08169011e37ac07d8e12911f10ec3788dc7086e223a6e3c1a1011e018c061873d107e202c0b486710cd20ecc2f68dc70342023c03180c30e76213c3ba80df01a605a436786cd0da24bb42e68c851a920bd419186f71d7e4cec10052ed8342))) (q (ReplayFast.packedGroup 6 0x3ec082c43901c102f69a580a6813f027c30281051c8d027e97d80870c8650940e380bd013e368407b80af810e368403783ed010a0134025934c813f19d433482e5015e1b3436882f5013e3a947178f1900ce06fc08182c7182a30443148e810401027e17a86750cd20b9405786cf0da207dc07b809f0266321c0be8603058e3aba099c2f503ee03dc04f8219094e0d9c7578e1f26f23aa40e28065020621843a28133028a39721b3c0f700de019c1638e39266a07144308739018638641f680e7010a012c6e142198a024ea41638eaa813f0bd436786d1125e24cc6068c11080a05f4301840702063abc0df895702721d2441f87150f06005410c8037013e08bc0558de4817b071c32194250cd219c436885ed06ce02f477443678cd2190c33885ed038e509433a82e50da20bd41b38ea51c5e3c649ae82c7181d0d9e0e38643284a0bd433a866905ca4f1c0fb843901ee01ac36786690d9a19cc2b984b709c6137c044423f8da20b1c7168e3902fa08fa0fbc0870da2364c6c28e0b1b71071e32194250cea19a417280af010e365c75a8ebb1d2e3884761806b01ee0b1c216810712ae0fb472f80e71b9a068e0258084820f3b0c6b886cf0ce219a436186cd0da23ae42f68401181e311462b8c5505e6140c27e86f30c0217ec39140bd9d3e3b9c3df85cd0c0602d61b3816b192902be057826b04d23a7a057c1f71d69021e2e480b50dea1724083809b0816068c05b80bd016a02bc04386cf0d9a1b4471f8e430822390413f834b045a0b0401981c70831104620580af1c8638fc367810724520fec05a81790ce219a420882150bda47b45698a91266e4b52208c1a3016e02f405a80870d9a1f3a083c5c90816068c05b80bd016a02bc04380630d9a1b4471f8e43020e0264958827f045a08bc1a581b925e1041e05781a3016e02f405a80870d9a1b44083877d1c81068e04392a1010e02d427d862b0b92104420586cf245202d405780630ce219a471f8e4d1c86098c0d182150bda10c42e68e2b11b24e2a208c087254202d420886f5810e18ae36686d105060d2c16980af1c89104620884fb8b9213ea2e5d30d283513ee07580af1c7510460438411254202d40578e3f04c64f02208c5c9081602d418f80af1c86393c71f8411084e10ac216930b1ca510460578e4f012602d404380630d9a1b44061938b0e76041c720884f050e1dd49ad834a88174dac05a42c380c6030c031873b109e1d1c9b7813083471b3c91480af010e018c2208e5b1e2600c41b892711c96390c7268e3f1c8200fc1e980ed00ee1c9442f877103464ce20bec40b1c7104160cd8e3a816b4f240578179010e1b3c3688643016a391c3df809702fa00c4082860308223ba2082c0b5020a09d475a40b58c86021c05a940904ee4a8427d40b5816a02bc04386cf0da20b0c2e5809b24521064726803102f9172e1618643016a021c95080af010e3934083806f1b9d0b0e32186f1016a02bc04380630d9e1b4416183fb01361064019803106be49c472b8e3f23da10c41df87d7101a1de49fa80af00c64ce472042c3810e190c37892a10585172604392a085870ecc6f180af00c6395c71f8e4f020e17341b29407077e38f43eb81bb101a1de40fe4107815e509205ac0af02f2021c06f80b52812172408382c28b93037c06c8643281213ec36786d101a6021c0be802f041219c433483b30bc516f6048931689f702bc0bc80871cae377497440b5815e10e406f80d302f2021c36786d1016a0b0c27d817d005e08b4083c1070c06377421b8f0689f710dc72640b581be021c6ee80b50c861bc404392a1084e037c06980af02f21b4472b8e3f1c9e4ba40498235045a37140dc80e51af1102e3018e2088033b0c2e68e9683ef09bc74b41a38b8e39520b4d2c10e49041605780870d9e1b447238eb5012e4cbc0be40b5834a06a471940af816a03ac0768e61020a02d407580ae820b068c0b480b501ca041436781f71ba61efc99b874f1dd10d9e74f87bf0d9e19c433485ed1dce17346a341f78da21b3c0b485cb034702d407680eb1cc202d407280eb06cd041605a80ed02d2021c36786d10876190c0fb85cb1d8d02d60b48087020a068c21380c10c56102c10a80b50b9210c437a84011bf9102e31581a3020a021c36f86cd0da2189c143834b0582102c2de92eb063e0304213930b0e1a13ec9418eaa8e1b3b342158ed08817189c18f8427010e102c2de8f251d7635a4215930b1d7d172e17a8acc8b934cb476a440b884e4c0a0fbd3031d61068e0828169081618ac2e58215016a07dc0d1840180c601c436786710cd21b343688acd162a2c4431482130c064e6458741a3820a18ac2e580b503ee08542058169011e059404380630d9e19c433486cd03461bd474b8b15162218a458785ed07664e4c95980c30e224a620d1c62b020a172c05a81f7042a023c03184390802030c0d185c88803021c366862b0da2037c1a582c1081610dc21c81050b9602d40fb873b109e1e640e384011d45071e03181c68b9718ac08280870dbe1b34368828706964bac31581050816172c13087d30876189c18f808f00c64c2c75581a30e191f4e20585cb04c2021c366862b0f9f1b443bec28706960b0427dc06309f5172e04386cd0c561b44143834b05820414031843b0b7a1bd4760877d25ee3c7c75c83d90b95) (q (ReplayFast.packedGroup 6 0x153c3a5840b065913f613784fd058e42b48658f612192023c07682f5037e4efa27ec4fd1ee6441485681a5255a43c220ac5fb0a0610548b391631f2243fc80f826501220bd40768233043a1dfc430879504ca0a3a20ac2c7082a42b2281c5fb0a0617ec04781a109fa459c8b18f91218a407c13282f500c6040c1198601043913f60d0808f00ce09bc27e918721960bd40df862b8206181610f8601a62a1e0227ec26f00ce023c27e82f5037e087c3c0884f0eea4a6a27ec1a1219213f47ce45fba2f2468488791911f6a40d4131808f037e03b42e5c2330b934c9c10d4503a1fe44147ff910100ce09bc0468233278510660b78419043d13f6956912689f715cc236852488334fbc3a94415811e09bc16390cb1ec243247f780ed05ea06fc1199327043d1046994840b901a1f0210ac26f00ce06849f58215253508d63758354842b1dd442787bc82db020433a86690b960204a16823502da02041a882790d9a1b441a580b5009606bc9479289010a0fdc9e6416d842a020413c86cd0da208d41a581af0cd219cc205816c842b02041a88643171e0852205d34d264a054c25a42358cea19a411a82e0880f1f0c3ef4401809e48aa1b5c0b5046b0d44040416d810e362c0b68178815f005438b877881031b7c0408358813f03fc09e8130810302bc04f82351dae021c6d093d100da03dc040827702ae07dc42a8eec846b1b7c1ab80af00da027c0b286690ce608d40bc93d9003a00bc93880c9035a0dac9ed808086d702bca0480871b56365c32186031b7108d60578277046a03dc04f93d100da02040ab86690ce607dc25a4235815e09dca04806d013e021c6d58d970c8636e40fb8db30dee180c0438d851b161b341738a7d027a4ebc6c041f7812e06b409941c58da24fd205ac0871b3d02be04f80af1dd2025c36786d1016a05940bc8eb50c06190c3df40b584ea4fe2057c09f0cea19a417286df06ae02bc05a81570cd219cc95081ad096902d607b806b012e1b3c36893d2815f05940bc8097010e1b3c36686d11b2636ac6c58d8500ce09bc049819b058e190c6dc842d0c06365c9db9407046a09d4116822f1b1e35f401780e7008202f49388403035a312437b8db2813f4f24057809f2812190ca1240af8dbe0d6404f940900da021c33086710cd21b6c13b80af0c8602d46d08ee91d6a1efc30181c51dce178c77882090b8200740e491fb1d0616cc772859f1ab902d632180af013e09dca04806d010e198433886690db61b4405a8dab1d763c6417a81c51e0e178c78b82090b8200740e491fb1d1616cc77c859f191d02d632180af013e09dc03686710cd219cc05a80f7038a178c104801d03ee02120e2c43901ee0fb404280191b92157c22b417d878a12da05ad4091ca209dc03680870cc21b3c33886db0da236e46cb842d0c060bd464381c510c220f405a8da90c5e36dc2dd820923fa07246d285b11b1e167c64840b5885a021c31785c11b6d02be04380b51b4203dc05793ed1dcd02d604f8277281202d478a8ebb05ea05f478c86f7192e06c44ae417d8cd219cc1b584ba816b027c321817d01ee09dca04806d0dbe19c43348357080202d41d985e30412083400e82e70101100607b827700da19c4334804b2556021417383ed0bc608321ffcee1043d0dae2228d6886cf02648f5423f80a247d210cc2810c7d068e03581a283ef0fdc25b41a3809e0212083c0990dbe1b6c36892d10451030e39e80c2813f027c9e440ad845e4c2204fc6d1013e033c06d8195015a391c7278e3f0126019c1378643284a395ca038235045208b42168e3d1b8a08bc00e8041020e02f40738e3a820f021c6c3841b23f6392a056c09f01b6033c04386710cd21b4405681071b42190c0d18eb5045a00cc10c41a3820e190c9dd87bf0de2027c74f93a51dd2021c6d080ad032a032406a860303624eac1f681a300ce021c6d0808f1ba6039c061873910c21dfc042821b009e08dc7414107813e036c06786750cd2190c0838ea505ca38bc16388311e3219c433486cd0da20bd460a8c110c52179460741078c8602b404f80db019e19c433486d103ee08d411680330432041a0fbc09f0cea19a41728643015a032406a81f707da068c33a866905ca07dc9a693cb264908662f291f6816b379c05a836b07fe4be205ac501016905f60438db90aa236cc6c583ff1b2e08d40b6c1811af9041e0438d7d0302362a05acddf030239ba056c08f013e037499e80ad1bc6041c7748e9f0f7e3b9c9d283650b9a389c08180b50c063ad40b694071d0601040be40b58cd23a7c06e80ad0f7e3b9c2e686710bda1b4405a41078cd2027c06e80ad0ce217b406d80cf0cea1b440838ea51e324d7411f4107813e037405686f10cd219c42f68de3267a023c0ca80db019e19d436882e50802041c1088235045a06e410c83671cba060443d4367858e38b470c8dc30b9a039c6b6421984323adc9b882198d9e1b441b341078cd219c42f686d1020e08647518e971d5a0bd4301873e880319a433885ed0d9e1b447578e391e220b1c79485c706cf303c0b58c44847f0b9471782c7181e0bd420a4219858e08fc17a8e20820f1b4408382f51aed07de0438d9705ea07da0bec0150e1e21843e89332813f1b4404f809904ea08b4012817d038f03ec21b80e082fb1b4404f809904ea08b401293c70267) (ReplayFast.packedGroup 6 0x4e2642c1431349312611780b285c71ab417242db85b619bc1714c47a67e0ee2622c10302710b0e03682c2865b06a41964c158866507a2e4c2610b9102f604680bc934f019c6b6470b80ce269a37ec6c50df91186230870a89ff024c27f4c1184c6508238cc0690e31303e0cc9304896712cc25a4c0d81224fea5c7c09328452b4e0498dc692af09bc4ab487388564cca437c6c526b121b636291de90d71a1c906486980b2489a04fc199013d219e07b92aa838f01bc0e34861833237d242fc19925590db6046836c90af09a49aa484f8d964dd2426c6cb274d15460438550909701640f648458d8a496a421c6d124592106043920280ef018c03b407380c601ca03cc06300f101d6031807480f7018c03d460f8d8e183a305c6c70c151836363860c8c131b1c30446078d8e181a284c6c90a11141636485048b4b1a042d245a78d02169a0fdc06703f5029e04680a68437024410d416f811e05ba1ddc06907750ee603483b8876f01a41db43bf80d20efa1dec06907790806033820083fb019c0fe41ff80ce07fa09cc065027104d60328134826f019409b413180ca04c2204c09308111036049840c857b1a1415e42bb8d0a0aea15fc685057d12263418488890f1a0c24344858d06121215cc6850571087e048821e881f024c20746b38cfe1aca37cc6c50df10be636582f88a171b2428545078d92141a228c6c908a10bfe36582fe85fb1b2c17e42fb8d960bea35bc67f0d6d120e34184828df71b1437d45a98d0216a22d0c6810b41168e34085a28e231a1c388483b90ae212a414c8571051207e42b881e906b219c42647e390ce1f8a3c5c8670f151d6643387588ff7213c3fd476f909e1dba40cc85f1e1d1f1642f883a8f731f143dc47a58f8a1e923c8c7c50f211d863e28760902f206440b48079032201a3fac8190fe91fa640c87e88fb720643ed475f90321d7a417c84510691f9e42287e690432114410471b90e61c6a413c873105d1f0e43988268c3f1f0c30f483f8f86210a416c7c31059203e3e1880e8f9b1f0c3e6480d901a2102415c80d10551ff641f87fc8ecf20fc3b3470f90c21c3a3e4c8610f911db6430876c8db321bc36c486590da1b62426c8650db1211e43586d8907321a436c465d909a197238dc8470cb9187e41c861e802b1c6c00a470f8e1e00524d6c2f5034209ac19349a984fe0cd4116473780ce1cda4d2c10300ca4b924aec0f100964b6a4a9c06d27b124ce34293bc925f1b34934488f813248f243dc0992471215604c923a8493026412440b3812a02ca2d9c6890b6520f603691d4840f01b410344138136104a20bc09b082d083e036820e841701b4105420980da0822106c06d041908b604c822c844b026411242278132089a114c099045108ae04c822a8e131b3438447058d9a1c12188c6d106211c0e36687028e0f1b34383449d8d161272290c6cf0a41148e36785228a4b1b3c292451f8d9e147a1e5c06f0795020e0358082811301ac04440ab812a02aa058c095016116c634485b08b731a242dc45b58d1216d22dbc6890b6d128e34584a2893f1a2c24f449b8d16126a250c68b0941021603580848d7b1a1c35e46bf8d0e1afa18bc6d1062d0c4e3688312861f1b441874831812e47620bbc09702ed05d604b817482f7025c0bd45278d9e149a0b6c3fb02d9071604c81c49017021c9af47df8d3a1aea3eec04f240d1f4e0438db28f9f021c6d747c1810e36aa3dfc0871b511ef60438da48f33021c6cd478d810e365a3c1c0871b251dfe0438d8e8efb021c6c54779810e36123bac0871b011dc60438d7c8ea7021c6c3474f810e36823a4c0871b6d17ee035842701c20a1c8c184310bf51d1e7bf874383023cf239fc8450f191cf613282908e7703b49984739863a095238bc18122551c560c090228e231394906470da05e1bd60c0912e8de71bcc0c0817f1fbd1bce807818520d91bc60bf908c8c5703bc14544158302407a10ec21d082a45e48d0910f2322435c89b862b030240d2315d10f0206067c04780ad009603c403593070c5502b607880ac8c5706fc13180671bf1105620a910522ce461c8658605811e068417a810300ce09bc0df82c70c09105620a86c30c5644048118181224d18ae1328091037e18ac8568fef05ea087c3bf88610f2a08cc074828a8c570b1c0df809100ce09943158fff04664d4a315c2c7034a06fc048806704ca0bd431546c3a1fe407c0c091208c0310bc2fdc3ed22f5105603580f1009610542fd910121924c1c07882650a061d0c42f8793224e03bc9f193088bf717ec30090ac8cc3012c078806b260d180616381a5037e012c078826521e219844278601220d198604880f10f0202b410d460180ce01ac3a3809f258641622fdc1bf0122099417a821f0f02213c3a3804b01e201ac983804b01e201ac28190cf216e05fc96190488a07068403382c727f9105620a90fe89fb01946ba4415809603c40359307218a040c03281a122c60bd407882651aea140a10ec415043a45e48d0910f23223ed407681bf011e098c27e454f8206067c392885f0e8637d227ec5c9012a08bc118935722ad10660478418843b105427e916722c63e4487f90c505ea0684081912102fe42049a380530122099410f821d037206f411781ed228d140e0488095043e08740de822f258a451a196d3170272))))) (q (q (q (ReplayFast.packedGroup 6 0x4e5c39b8321043d1716079826927c243e42e2822f016132461a986ec876b1a942ae8706849f0a2c36180ad049e03cc6488dd104d206fc17a821f04d20244033878126a24dfc9c3940f00e601ec9a78427007e00e41e683b50b7640ec6d2903c849f02b4361824f051532466489034849f374413481bf049e435c17a821f0f024dfc85b93ad030243049f08fee849f09a495e82c7226e05fc8498181206a39f4117824f0b8a455a145c6c3015a373414586f49893061c7ff474781ee312237ac351220d0a2e14580f701e61d1a145c28b06a23eba145c28b0dea02746cb428b851640bc6cbc6f318930134624428b86a2374c13481bf051608bc10d87812646365c8674dd3832e067c85b4dcd815a373407b80f30e8e3dca6e6c6c3015a37348878f73215a374c7ff90f11bba061c82c4ddd858e374c7ff90f10336377487c840102a2441a6eec269037e08dc10d87811bb34c8c09b4dd3a1e209a40df9385045e086c3c09323215a019c163809f20b237648834dcd8d86373413481bf0302140e89b82f5043e1e049918503216d37363618269037e374c13481bf1bb637326ecc06b1bb1376e02592e69bb305444334dd39f6a0bd410f87812646140c7b04dcd9b9a40d26e8c1a1032e44da6e6c2f5043e3fbc3c093230a050a2e9c280ab1efe014c1454d8b8c8a1bb26bec5890b4d35e613693449ae3037c22b46c38d8602b487f912101e605fc840885780a64b9a38bc279035e04ca2e5c1af020102be1b083b6815b02b4057919e8a9f01741d440af815a02bc8c6421d84c6170c3174101850e482a057c0ad220e02bc0c08100815f02b488380ad205e040410e80ad0de203d46b840ad815a02bc8828717205102be056821d0b9602bc8808fff037e08cc6be40af815e153c38a474385460be22a7c18102fe3f7c2a78155208203bc7f7810302863734821454f81de3fbc0818743007e40ec0bf8fdf0286362c80b80591bb6021c821854f00f60f341f083d9208240f424b843706de486c09583ad094a042c2d6867c8e87050c6bc8072815f1c5442b80af0e8600dc09d939c815f060479e80af1fdd373e1fa9280815f098c0df8181027a3f7c02681452082040c09d808f00ce4a0482183f507de40ec057903c90af060479e86f302a227e22e5d0f10202449a10ed0ff043a458a056c0ad0b96459c88291871f4a215c8954db9875600cc0f948579b7203ac0cb808f10ae432c0818d6890af03d413481bf00ce00dc01f91a5015608bc10d88570f024d442dd937f281e47f403d83b5234d36e60a190ca9b6f073c0f94d8f886e115a2e5c0ad0b9644047ce8d8f210a43240cf8103224e050c8cd90c901da3574029807b258e0f341f083d9232a46646e891969b1f44046c3c17f224d360607a92e68b9703d46dc80ad1b0e172c7b98d8f20b235c60298d808b97361c6dc85cb1b6e014c6b84db79b6e05240a190489b6f36dc02a8d7181ea35c26e6c3e100f635e66bc87249b930dbc1d44dc780660eaa6c7c1bf04c2052439d8d8b0e4a43e49cb80551b1d36de6c5817f20f5361e08090f0815b36dc02580f1015a440489392db02a2361a6e2d3f126f5370e13185c3244a07f227ec77b0fb20eea056c04b01e209846dc81bf1b8643c496d813b02a2416405690ad01fe086c0cc84fc9b8701c42e54db9843a43fa6dbd10512ba0544895817f2111361e0bf90849b0336840778d809afb03bc6be45cb81ea087408085cb1b6e03bc6c38daf1f1136de0298c4982a24b6a2e5cc490b960a2c09d81bf04c2012c6c781970f024c8c0bf8d9720913126078828a8b972574145c17f1e9d040610e81bf020203b4145900f04c202442e5428b820203b410e828b189241b46c0822f1ae936ce98882909ae303b40df8261015608bc6b84c49827e42da145c101189203b41458d749b5f01549734c498202362c88d8055043a06fc130906d0e761c949cb8c49043536ae0e781f49b534ae439b4da586de0f2a145c22f0515363e6d0821a9b1703b413082310b89172638d879a820308740df80910202403c11980e90b91040608086611efd02be2e38361015e4d3a080cd8f01d2403c6c780b701c608741308f7f0202446c6c5934f0eee485c6cb90b69b1745042e38d8a820306fc130823104361e04897932312ba05448368101216d368611780aa9b3f1a94381410182024dea6c7c21d037e02446c7900f046617226cdc19f1b2f040c9bd4d93850e095e22280e084a7095c37482529b1f08740df8f7f015a35f26c5d13907da068a6c3c1bf04c208c46b84d85a42e4dea6c0c1bf1afb09846b849a5a426169a300c7ff0a0910566f789a4843b448410e8f910c021052145c26101220a2c2e48797000a35ee9bf80728c0305fc8408601218935e66f788608c03014c62486009aef0dbc1d64d7580a602ca300c0ef028602443008073000a1722300c26101de17ee989872c8b8b06f401e821b0b8a01ca10ed121043a1054890809501e2257409d80ef032e098404890c500ca040c3009147034617ec966460184c208c40de84fd043517ee2fd81af0c0246026b9c091046206f42e44d71a64e086a1bac37506e619f26b7c073257626926b6c6a50aba1c0a6b4c0731abb1c946a4cdef26f5351e0f1876f0f01325e02692da992b219440b85789923060489b4c8f8fd22192645c777242e) (ReplayFast.packedGroup 6 0x232a832d0d9200d40ee2c585a2a00f026481d9007030206148325007a076025404c8fd302fe401a7fbc0950132025c0b580a5211a3fdc1188ff4a1b3084c46f4e458a6619fc260886510721fd472250d78806181a867c4c32197116c242508989b621aa44bc09b012e15048444887a196221c08f8896a197046c08c8916a1931a7c27086baa18b084c201919121920b1c8b150c18b16084c85bc4030c1942b6242909385761fde3d287f6a11b025404c80971fe643d411990f6a113119c2925085803200ac0f650818c46096283dc61704260bfc3049051905e1ed2820c4e905da1b0281ec8471042168281dc0950132025c7fa90e9030e414281ac82f0c1137962148de4a05f163c33e5029803200ac0f9501f8136025c23685670a4d404636588349e3f1b2c78f47218d261c827bfc7a51efd1c8616692530e422172807c029003204b27f7c55d0b093ed615192109f5f11b4292471f8e3e12127d2c31d05320d72725ce4b10713e7675084829f231bac1ae4f898d3e13a435f4f7f90ba1aca7b9c18520213d8613e81d104113cf69638f29a57604c2793c2771e2d3c965808aed07162b72790c6c50c2e18a493a4f1f8c2e084c431937305f1075e0eb81d90cf93c6604882610d693c5e0e48208881f10a41b283bf253a103a78ac42d06ca17341df4f11812610ac40c4f0f84de06a49a24f0b828e04da783c1ab1e0b0c2c0ba4ef98d2a1bea779c275048a072c1124ef1809e020a776c6a90b2a1792438c87110a13bae8f286b29dd3162c2d34ee78cfe4f5423547158e2a0eda772cfe1028e3f22770c06f09713b7622287029bbf377c1de4edb902e219276bc09904fe038276ac0ff02063f2a769c06525993b4611981bf27ed3b3e02e80349d9b06f411b93f69d971654355867c9d8f10c42e083b89d6310f47584ec583324c8409b4ec3861621523aec53d014a10943ae81909d83182418f8211061d3afe26b84df07513af619782ad061d3aee191846b23ba495a75cc5890b453ade2a186ec9d6b150c24d412f821205d2094c12f003604a2759c46709353ac61bb83ca9d5f1d840c84ead903e20ca1d8c6210dd90e9e1d3801f07613aae1b883a89d531aec33585b29d4b0a843d282b89d471b14750c7f510c93a7e2a5852b0af53a662a0846709393a5e3098e189d2b1ebc40e85a10cae120a745c46509ae1272744c46709413a0e30b860b90c6209c3054e818d5a12ea73ec39f1cf7119424f4e75908e20bc30643738cee16cc2d8805d06e60ea2737c46509391e2641387889cdb0c640ba4e6b8f66490c46e4e698d5a0b7a732c31f0621398e2c885b08fc3209c3f04e618706126a72fc6ad09ba12d272ec39f2465395614f82ba9ca7152c2844e51811e024c6fe845b1006392e3f884849c8f1a3c9294e458f56121432692529c87164c2c880349c7b119c28f4e3b88da14826e5c2931b9538e618d86ec9bfb14b46fe4e378c760382719c4d70b0938be08f81909c5b20bc4234e2b8db219249294e278d4a0cd4712c5670e0d388e9ea86b09c430a8c17f4e1f850238760e582269c33024c0488e029c2b1eac4194e13a7aa494a705c8030f56494a702c43908aa0382701c58b0c1937f622d850a9bf309fc18593b88ebb1f9c3ae4df580ce1f5c9a092af268a002c0fe4df3812610b440c4deb803607b26f4c05725cd379e02c81f29bcb0d941ec8de38772377e0b4807690e7019443992190271377634481f29ba700fc07683df00ed37461328dcd8d6a365e205832690cf03a420d8043014d02f6074841b008602f238ac16900e91b0e01181768cc311b428f46418a3220c2302c6a50e090a2e0d282c70261087e236853f0aae147a0d0c175253e044428f40ad815a068410f828b1f3a449c0a190c885174404893813b00d6219c38a421f815a1b0c10f828b01d644bc87890b70c0a0d4489b45db87ee0222190c6410dd9087e0d0828b043e43c40a190ac843f0a2c0d080ad0bb602b40d086c30516087c190432d839e212a190cdd1037e019c6e98321065a050c6e6432d85ea09a40df8067012242dc196913e843f374405681a10d860a2c0df80671ba60c8410f814f0286437c25390d9086219822edcd9702860d4486743ff8baa176c33e421f837e09a417a821f0f024c8c1ff90b69ba744dc0a190d69b9b438421986618c86438a20cc5990cf90ffe08182c702710a2e36180ad05163ebc7b983ff0c0a3d821ffc3511f690dee16389ac851702b40d0837b02760a2a1bdc37b21e2416409e90ac86f71984379432d82060b1c196841886f30dec1bc867c8643024413582f507fd0a2e07b8c968343068414583211f3a03ac8934503a57207f2190c28b064202b2145c1a1051603ac87881a1051603ac0568d9703420a2c07586c3037e02e42814d9786a244ba6c3c37507511c3621b83ca8deb119424d425184a202aa127c83b100614120d0c0ad049e06841a8918c8de318e438141a1849e1b0c378919104de44040d093c521911bc612780ad1f3a0c868c691010e8e361c842424f8d8602b4145824f0dea0c841a8870c8b8b1e7c15e432184d20c8439281bf272e086c1178351225e1bc40798e7c86434eb41a893e122a5093e14586c3015a093c88785c51b2e373419087249b9b3ffc6d2c03900e5365e145824f0d86443c13493c521590c8613481bf25ba)) (q (ReplayFast.packedGroup 6 0x22961e6806f23920f748e0909b0b09089643892ca80234ce47a48ee100de01b403580111f5a3e2c7d8816125e20f542ae9137115622a434792cb098a214444991db26761be42e688a480234ce40e18f491dc20f34037806b004e005c112801107aa0f6c7db935f07564c7c79d910500d601bc6d392051efa235c06a806f00d60094425831b025e06047b848d78b663aa4470858f0be6235a008c01100d64d7c7a0401180da01ac7ca822500de01ac47c8fc1011a01ac0308f651f0605140cc80e71f26190c7e38271086217340084f9380d63e0c0738f65028a03540118fa90aae05dc8ff926a91f301bc03583059f820f3c7dd40119da64d5c00883be844b01bc0358fbf044a3ee41e88fc4844b01ac1e6935f1e7e009c00b83ab1f8a44142bf936300d63e0406a8225063604bc995422580d644142bf93630dd23e046d68fa700da01ac7c9806f1f7e171c06b802511f208cc7cf8225060a4cae0c08f7491f34cac47c536380d636b40378fbf079a1bb47e2931f07a23ee29afc0c7002e4b9a9adc4651d694d562ab8176a59f1a6c35d526b80da01ac1ea8f651f2a3e0c7e18f7704c606640498429259d4416037926a9f4f01bc0359057240a0d4c7d48fa307aa3e9a82bc06b20ae1e62865c145033206da852c027002e1a2c34483aca137009c00b849907513a1e743878ca0af0364036806b004e3c4c7d5c16d0f813d4e29690ca9e934ce47a481c29e97441446e4f4989ae43ba4dccfb307a23eaa4d9c64f057526c682b906b03023f720e1d355038601ac0378f4d213642741f090990b024ba44dc85f31361070e1e680d9018e070c1ec83d7214642942c08456838701ac0e192e909c23d441e7935b1e95070e035806d1e923d4c9aa81c326be26e47aa85c7136317d44d9932b13614d7e035935d89c6056a0e1c06b03860f3c7a5935b113e13444dc535b879a009c00b93599d160ea20e1c06b1ea2160499c41c18386070438d53578faa4d0490b934500124dea9aac575267117ae313806f00da17042f54fbd9f8e0f447de53538b16184c2d1534d8b1e16ca9a5c6770cd612da3edc7db10b54d1e0aa9312a67f16242d0533d84de4f1299dc6a925ed4ce61e692e4a66b1e7415f45eb91ae179e2f5866b0bcd4cc699883e126670f5c8d95331a3620f648db532fa65e0f7c1e991b2a65f46b41ec91aea1df008c00b812c9b4336841464ffd9ffa43bc0c2900c9ffb061c0bf8ffc87631a241d8532d80de42d409f906aa6571aa496653278d1e1be2992c34d0dd94c860bf8f70a63f009c00b862107554c6e0aa849709ed4bae35192eaa62b03640138412a627008c00b812488130d94204530d833e4b3a361c0d50d854c2e35292f6a237214c7b3c79d05713d1688d86b69e633cbc7a38f2b03023d12797cf2f1e6206147b34f2f830e05fc79745a983c2186c2d44de3802600146f153098c4216c2983c3950f921c9a4b3c11f12cd4c1639292c1076d4c0e35082e90d794bf631286ec8b93172415c52f9a1d20ae297ac0d901aa01bc97a8572a5ef01bc23284b6a5eb11b425b52f1a5e201ac7adcfb1028a3d6a978c06b1ef1322e6458200a5d701bc03686330bd54ba638892e581b2031c22b52e1866a488e18c8358a41b483491152df8fee2372866c06f00d643347d6814322594b6634d86bca5a3004c1df52cd80de01b4962c58f0bd14b0e036833b05b54af63568378a5734aec09b52b384c6269a38cc71903f94ab61168227055a4aae18d8310a54f06ec950c27103f94a6e02580f10105373e0288dcea52b11141e55291819a032c380863ea51f1a9c382528384ce03a49a245198a3249ba93ad267040d31160cf8c44a4db11bc1bf867ca4d30074092525b84d2080292bc1a5027148f60788084a477086c3c3883f0c5d48e61d280590b6d48ce220837f082544be26b912ea45b211c4178606a44f20bc4024ebd86323af2912d2250232047c52c5225943a046c5f152239126047c442520d82360464489520b90a620742d052078b16163468352038da20c6437651fb8c661a8c38151f58d221ac28f6c46523d71ab433e51a58c3246928f2c04d2501477e2c585a0a3b3193432790aca3ab1a9c19d8706a34f11b428f8eb1097546961c585f50b41468634786b0a33f163c2d851998fd2208a755c5b30b62017475551978c3a02948c8c8470fce10928c6c6ad0961461e295854b0a09460e1cd83a30069460602b80b28f3f1a143cf517b9f1645ac1e9916ca2f3163c1e285e8a2cf20e492182b88a07140c03b51638d3e1af28abc6990b1a1c8a8a9c31f125f1a8c4975147863e1c12860c615218144fe2c486810e4544e601582068af73b6c2bd513789c21b02897c4650aba1a9425a49798a7a25e2895c7f50905449e31386faa243185c46f506789ce12d2829d06720a606047eb511b90a61e7446e510f9b8a06da7facff5210222c2883c2bb220b1e9442e9252a203185447e50ff8a7a14c44bd50f9812a006404c802b03e6096a87bc095013209641298625205113ae275849aa1eb1a4c8f350e990421e82840c31d012a026414c9080a1c70a8408c82baa1c30a8415d4ff59fea230286cc6a902f93a2e2a18e8aa01f41840c08fce9feb025404c809721b2401c8078897119623140b580a51fe93abe75786d88f3f1e7c49950df90a61e74499508d912e) (q (ReplayFast.packedGroup 6 0x25ce290867b24411e3e3c486e70c22024c046809121e618844e281e104821e3c3f4842307060e3c1c5899312e644b626c86f4a253023c0488e20a24b032c06682270066104a891c4470502038288fc8d303c222ba887c5cd0bda2362882d245057543ce31188faa1cb1b1442350dd8cde0c3a86dc1e1048138b63d586b29c33072410349858d0a38b2478c8470fce10823c4c6211302188c308808d012223c40f0898504821e2470c50d5855a0b72490c6e70c22023c049808d0c422484488891d1c3220dc3f4880721aa108c1c1838b071e243448a90dd1232142c22c90daa1bb1b9c30889210c42247470c88370fd2024c046891121aa108c1c5890d071e24541c1846721b7136424d50d58a7a2442866c33b251d42d627384b8a14b00bc00d81f28e2b4a34000800d0e2942760e4820aa13719e42f4509782864cf284ac0ed0e3140e695d8074a01b0d841dd4de381ea02c238ccde30e31400622381af0e0215ca7f8c1bf24b53ef6352846d0ace12c27ddc5671c753ea602c812c9ee70e3c7744f2f9e5e3dcc8794fa38a8612726edc53114a914661c7838d15b50406088851881e301ac0788100972b03c46ed4b81972a0e3c5c04fa1839607c27cfc4670a413e6e0d6812e9f1f14c49314f8d8b2e00d27bec34b0632488243dc1d110f53dee21f851b0ae53d7e00f81249ebb1aa42f14f4d84ee08223a8c75102dd3cb630c85a09deb1a442c4920b0d65212630c91e6848f16242f786b310a6207442486d30b4101862e692a0802301ac030824700223d641ec90ba8023018412380111dea0184008806b26be061c7964ef587b2061c9af8ff080c30f3406c80c708ae018400881151d163bd279fc52d08b6120a77ad20d00213b6e0dd92b29b430454745489f9db615f244cc51b02ed0c06332865f09750926180824890fb06646d046c383da16da0e0c199221d018603083cd09c64b92030c89f00221b0c09f824707a600ec1eb80ff022a01b4035806102b621f47ca8ef51d1615742ab889311562264341845b0d8a14b424187ed0ffe1414283842906ca067c9bd87450e9a1c3c3ec83bf0d2a07040bf91229e5f061c0bf90009deb091c1ec83d723a1227e44f86c3002204fc08a806b25d2056c454489f9dea01ac00881150d8604fc0ad889e9deb091c36183d700220f6435b885b102e4d7c82281871da314dc2be4ebf80de12e406c80d51d324c2c2b946c380223afc0a0811500de01ac0ad84b91dea155c9af86c31da13bd644f92e9099622a2768c06b1e5d3afe03580111f024d7c0c38f3e9b4303bc7694d97833235ee07f937a9373069c9bd473ba6b2115a181c3df1de9091e123801100de0c0c896873b22524d7c03790b501fe01b488f8115265a03540118ffd02ea0bc41a89135034a09bc163828b1b2e1d2a39dc01100de0c0c85a80ff00da447c08a8247265a0354011873b04c61c949cb8def051644d44dc900d1ffa3c1c0ba912505e23b424dcc011048e0c0c0378115265a01b488f873b0e5a4c4413180ed018e005c6d0430381aa01bc0118d7b0332065c0cd90ab21aa0c0c4dc93389af70f3406c80c708ae3afc1238011029203ac01d8d7b0ec93afe2ba8247002205246ebc0eb036d26e606a802300de0044123935f1ffa05dc29f8187079a26e498f903907be40fa4dcc06f1bae01ac3df86ec8c57087c0bb424780d601bc0088f7d030e3cec035806f1ebe066407f813d26f61d2c98880c7002e02ac117862b048e3e6a315c06b00de3d7c0cc80ff027a4dec3a2935100da3e3c06a802304d206fc9fb82f102ea4c82123c0c7002e02ac117806d00de01ac7c782471f46098c3154303860605d22f5c67709410046037806b00223e7c75f8fa913723d34036806b085e42547c68f5d1f76069c7bd90971f42190c2f58fbca12f171c13180ef1bea0efc0068013256542560358023002e0f44a1b8f5493733ea475f806f00d626e47d64f4da68e3d327dbc26304d23e5a7d4cfb707be3ea475f8f9f00de4cbc037934721393f1e163885e9f831aa425d40a7847a029a7dbc06f1d7e3ea48d68f9f268e42527d4cebf00de4cbc7cf8ebf07a60f647d48155212d3ea675f83d307b24c4c84b4ebf9f3e0f34013801701b2031c75f84569f4f1e9415f4f9f80223e562a38ee09e931acc754d25f0575235e40c8ed30e4a000c03948a587aa0f6c7db424d849a46fc1f091c2849b0f741ef91ca83870f4c1ec83d7238d00461e681c326723d2400888a507a60f5c7ca88d7079a0f4c1eb8f951d520f6404391c7263e1bb40368025049a45748a1918521ca00f4075814300e61c9496e864323a617349534f95a13615fc8e24f93837e269a46bcf49002222941eb88d707b201bc03693312286461487291ab01d6050c0cc8263278a0d348de48d7879a0f4c1eb88d71d53429477d48d787ae0f641e98087079a1bb498f91c6914b070c99c8f490022229404383cd00de01b42bf88d72362436c8be913b1e1203ac0a1819923960f7c8df931f0dda3aa48d48263278a0d348dc4ea980de00941269159007a01bc036917d00e61c9496e8643239a170c95348f984d24d3a126c24d1095235e7a4806b11ae0584866887e91af00441f083dd2672070c7a488a50afe021c1e6806f227a470c786931f0dda235c1a691ba91af01bc86e8199028603ac036933d22fd) (ReplayFast.packedGroup 6 0x6a43d1c435230e104a389c47502e614820d4c22304420c6c368829923da1c4c1fd87a303520c6c8f692a10d0a0a644e08d391a6e33ac362868f0c324f4436c88350f4a214c43c8c3f05421acc2cf82b893831a1410883fb20ad1e8e18d91ed0532088c11086d10f461c4e8e8851526261c4c9e947a383520c6c14c91ed25420fec21e821122fa2bdc30c838f0d0a047c43c93c70f46359c62c86c50542219415e87e927bd1e8e342838f0c32047c9e390e118b61b1475f886518aa1fd424487a3090d21e618d91c88f47116425e934683530c6c8f692a1053210f43688879138634b46b18d09138a270408f81a918a61a5c7088d6123a2144487087a30fea447c902c69f2409447e2448389251a3342708c11f21c21e9442e9253098a1304668844f1aa121e618d91ed25421a1414c821107f621e467386150fde182a43cc31b23da4a8414c822304421b441fd8e1123a21454989871326ea34346178d070d2e21e2389c43d0e25384618d91ed25420a641119375277506a61118221063608bc04d832f255a0d5428a82e71c7204a49128e091c0237ec6fb8e11085e06a413292990882038c88f53758c2a1b1c342829907f621943f484350842104c04e9374a777342c686868f023e472461782a105761e9442e9253098a4eec9f5c44f19454726197835890f3084431491c9105e21e437d93cb863e0d628f6c6d1066a47b438385150f7f19bc3df52a184220fec60393ca8e271a7438992a0a7c710d420953df8846077404e825ca7b317bc3594713888248cc1038712a7a7191c21a8218a797461434193cb22fe2f641c793d18c324f3643287e9083d4f2e341829917f61fbc9d553c9871e3afa9e3c7a30f4a1fd436c8653090d4f0e30c8ebea7830d0c3538706a77f2f545fd927117f14ef668a84c11a014eee68584c119f94ee608f932aa76f1a1470952718c2a49c2750cea109114cae8ec932a9d971b441568ecaa7574eac305443d86ee10f420953b59cea4eae30a917f17a9437686e8706a753189c91653a78d8e162c30993a5a426168a9cfc2a1223548b6363858b0c2648b29cec58f27371aa433e4e398da238e29c5c6cd27154e662f98b20a72f49ac9295393836a227a9c8c4cb099e28fa9c5c6a50cf94e167568e3e9cc312f4730537d821204929bcc67f0d022ff24bac01112e94dde0b58e20a6eb47cc12e537181f202129b7c11505754dae18f82caa6c70a8415e535f88de00d26a7cd4f097a1aa425886771eb9380e3098e02a6b3196c15c534f8d261aca9a3c6a909614cf635485eca6771a7c2584fb58d961a147da53398fea208a92fc8dd24be4b2a8e0d2270a15461e1bf83710b6107660ec81cb0b65457613a915c9c171a3c2608e0b230d21de8e08876a66311c401a532f89c612c2996c6770cd612c2995d2532643214c3ce87af221d42b625e90aca35b1b148d65313865e4ab2985c31f0df538b63478e2d106526ce41a883910a6490c4d986b2a5f7163c94152f189d204a2974cea1090d4a8698182070bcd4a3634f84e509614a0e34e85e2a4e3163473a526ba66a214a8c3c45b230d498e01a82b524b711c433e524d8d361bc26fec45b1bfa49342415255863e089291ec677022548d62388112a41701740f95205897a12c2408c7ff102147ce00f81f2a3db1c1c32f86eca3a7130424451d18d0e1bb28e6d2350d6d472e7109255126521c64389252a3931634314860ea38f1e9415d51c58542047c754846aa38707ac2db51c18f564b2a8dfc6d91cea1e9432c82baa377490c15d4e119c1237ec37b8e10a37320ec41951ad906a214c9654ec580ca3b1273ac6c71ce946ae362883510a64682485c0111215385670a91f4a35312fc2608cd2a32f214c358518597c62f9c8bfc68120ad45f634290569f7b12f47de515d8502191a8acc1d104fa08b289ec3eb0bcd44ee34d8706a26f0424096511f844205c407050578d8e184c82b510f890a433e32d82baa0af162c73a4eaf8d06047c7574f7b8d8a1a3c7094f73a7aa1ada305c6c70c153c3e25f84c11795301e36286c7180d3bd626084c314413ba629e91969d771a5c75d4ebf8bde3bd272dc08d2505395e0338f0e8ebb18743ae4873834e21ca126c6131ee503c604a80f0814f010405341c383860932729c52d219d394634591ec9c9f14ac7294c0d84d6303239ec0ef0e792b4e2148ad290db19fc43644eb8a8613aa726c1ad1ef522660d688989c833a2c75f4e3f8c263ba2421c52d1ca1094607a8250813f019404f436d81ca0db23dfc3191085035e04786cf0126393c9148e4d01223904a048e3f1cb6395c3388669221d009e36786d102f600c494f80dd1dfe06ac04040258da2009406b822d0046035493892fb00d61de43a9810300de1efc01386cf01b23bfc3e0842920ae01b43c182630d9a067c040936726fa0d2a880c67f23e504060d68100849309fc12450f38c3a440280bc04b247919060d686409243014c6c047898f1e248429e8788a027449489a80aa8f1f43cc3c7808d0126188c3108921202607bc80b50138c42188c88f478f8f1e43cc04680911242188c31081ef223e404a89ac01d003e261611380df08251e3e490862310f61e3c89a80df0502104c1bb8984a26b21ec11380330826110421e89858d8e184404980910bce23644c2858d0c1943ce07a86230161)))) (q (q (ReplayFast.packedGroup 6 0x1b1c29d86830486219441a87e910a626144b9cbd717aa144634893d884872cf459b93c9167d06a69ef81a912e6090c5c38ceb014a34e45f383fb0c3a1b141bfc68511e1090e0d48d6b12e614440d4824285130154059424387f610f48938e090d8e461434290130db2219442387910fd220bc6a3837f1d7a46fc0f0922d0c4e191c21a82890826090c01980a512a6179c67451bf87f62614673437f887a0fec5c18b89170a48b434e862706fe178a8c2ce090d8e2ce45e78be3014a1a0447851279c122a24839c6c70cfe21943f4898515d9404e3638e0910ca1fa4677898517153e9e0f08e0185420ae2688c38f0c2a1a0c432883920ae1fa440f8423046e09324b9c1a91ad606a428889731a2210f41fd8e009cab1a0c0f0838f278e108c15e87e70caa211a700cd4f023e1a0c5a88e01014a395436286d910ca3abc3d287e902ca4384211838f18a60ab491086eb1c75395608f86831ac607841c793c7057d38066a78d091a2e078468cc6c516f33e9c36c4b519a9e047c3418b79173e2ea41c786c5278e219487087f516a2122424384bd08b24632688c3fb180e35ac9fa4973835235ac4b94bb58d8e2dec68c8d110c2e2e06423882f1a8d25ce5da8511035225ca3f5c11f08461f943f587f10ec2121c717845902ca14824b9ce09023e1b1c34186d90f4a2e044b986eb0a2a395491049739c021b1c704811f202602947578165063225ca809c6830d8e3824423882f10ca1fd436c87a507f63a0c6a38ea51e43342c4e18d069d071b1c70486d90f4a3c82700c11f0d061b1c7048847105e21943fa86d90f4a0fec7418e0117462e846a389c3173938063418e009d071b1c7048847105e10f41fd8b7516fa2dec9168d470c4e2ddc941837f86fe4f8a5c0c6830d8e382443287e90db21e9408f83fb21c22e04375851524420ab47418ea5130a30ba741ce090d063a0a5c0ce0907f62e0434186c70db21e9443287e907f6404c3478e03014a21e643c8eae9c071a0c36c87a5023e380c9db82bf098a07849f55013823e2614790cd0d1d4b078415f4e03823e4fc415f81e119f92e065c08e029d072d347008b4897031a3c36386831c1220d442988650fea1b643d2811f17023a0c751c68310ca1fd436c87a5276e0aec262865b090e113c1c78b649d072dd496582bf0576167c8394b819c122e049f88b7297031a0c36388650fea1b643d2811f27e20aec5c090729c13184c9fd4e038d062e8c5be86131c012ed60d48bb51ad74f8c361c033003e1b0a6a3c58d0c52181a62cc6170c2a2cda5dac511087a06a41fd8d471ad61bac28a831324420c7c3378679055a4a843418bb518b238061c78e00976b1b1c5ff8bfd167a2ed47908697106a2fe443a91272505380636393cc9b9b02942114d478a2210f40d482f107f635ac37585150626488418f866f0cf24a846e68c590d06351c82b4dcd8d8e1a0c5ff8b3d0d1e20d4790887517f2380437d4d6b887a06a417883fb1b9a480c6b586630cbe4a846a38c598d062f7462c922d1c03189c2f14d6ba5421b1c3418d6a9a8f0e3c363868310ca20e491687e9103e09b4211824d014a028c0de8d471d99373695086c70d06415c6b5c86517aa2cf43f48985814a1082288c1a907f608444c292150a2214a46278d6b0dae14f49f693d116de2f3c6738ced0b16380c0f08833103e168c2fa93749ad714ec2884c4f8d0e480a288c5110352261490a82111b9a1a146b5868510f6084421e83fb189d37361fd81a90422261490a8511230935ae5c38d3919d634b46a781e123c5313e363917f19ce2e0c9388e831a56189c2f3460b9d4a1b62288c1a9130a485489a8211025a182c6278d6b1a9e047c18c8683087a1b441fd93f927fe474428885151be237ec1c793c71b9a1b1443287f5240a12226e6cba91b9a316a6fdcb791a2e30cc0f086c5054217126b5c21107f635aa6e6c1e126c535ae363811f0d06415c9fd91be989f0fec60393f50d0610f41fd93ab276a415c3138587277e4a0c5fe460b90f6084421e83fb267a182c6a7811f0d06404c43d843d07f64ffc6b5853f0a2a37341c793c721c237c46278c5b1d46474a6f8c319055a0cbc1884dcd8d5e4ef49954d6b85e2480c3328d6b1c0237c47048dbd0a421b64034842f011a059418587610f4a06346fd90e1033a039c1378dcca7ff353c5cf8d631a121b149fec0a511e1353e6a7861b0c322de26a7cb9f0c3a3422305c11f04221b1c341905727f6219473a860b0fea195c2c68627090a12f42608d4f0a7e16129fdc6170c2a2dd299ecc0727ea1a0c9d593b520ae189c2c3933d277d45768ae8226a7f32e9c6b38d151ac2078430e91e38d8a0294120d1e304814fd634193f4930b00bc0188984a7eb2d045fd8bd90c3a0e3c9f9c0a510ca1fa42115215a26a485401986c386fe0dc436152158826076490a53f189824ee29f7c53b27db14dc29e8ce4835306a49efc53b27754f4e29e8ceca7a314f467553bb8a7a2bb29bac44f19393ef67de932aa68f189c6cf531389824caa8fac5ef23e94a8630a861317a906a618d81a905324a3612a825922fb01546c0511f890a0e0c32d82bd03ba16e2887c865278e0aec3fa90738cb6121a82fc6150c2633f2708c6150c26342a62ccbd517ae3156314922c93871f7c25e910e9383417c83981811fcd21e60b28e3a8353) (q (ReplayFast.packedGroup 6 0x454870482b8a82119c41583710756016c745482b8a7a126c25084bd022a494c429879d105530b66868b7d195630dc2c581e10bea43d25a6c6110a82119c9038e03185a2d346838b7703c232942fa91e6969b18441fd8d4710661eac5a68d2b86e24f8a5a6c49b09d612f45a69265194530b670192071a1a2df468981e1276125ce29b853d12e634123c2c3350f0925ce62a85370a7a2dcc0f0868b07f61a3c4b98cff0a3a30b415082b91a661e84429882124a612f469549738bde25cc6a34e55a76e20e432791ba9c2b18848cf4e038d1e1a446894d6b8b2607a42d94d338a82119c6994d37a40a38fa699c81d0f3a38fc67e82be9a232194052875f0fd23442695c54108ce126c1c18e3f1a3f07845464d19814a3446211819119fb0e0c08a84a099e314dc5fb4ce78a7a14dc6814c558a6e14f467e4c3f822a12f424e4c358a6e14f46824bd38a6e14f45e94c018a7a2f525fdc05d00b212825fcd26102ca3992361c6210d85182e342860a97cf347c2978ce8979318543098ce6974718845cf4b4b8a962d2a5cfd187082d2e1691b91a097070ab418b4b518c263bac8ef4b4d8c26351c2f78e149697351c95488f6967f186c41a4b37a256208a534d21323bd270e40687d6930b047424247898f4a1e2247bc6290d2a1be243cc45b1f391e2632782b88d2f14b429c853319e1117e08e932a86ff00bc11340a381460ca2121c11b144506a633786790bc5028e1fd81a90c221b8437386230c42028c12191fb2782117c1bf8b8717ce34b46998c3f1a6e078434c93b286ff47ec363837f0d2e33b48cc8d2e8d2f1b1c8fd91850d2e14f48398b8520262d2a34bcb6f19d230a434c88f686ff2f3c5f18be517622fa429e90128487028c0d486230c220fec12186971a7233ac9e886c5170e02941bf46978f12090c36386850352188c05186210c220fec43c8697224e2bb234bc6c70d0a10f431086230dd218441fd8b8b16de2e2429e883520ae48b462a87a90422189c94185e7267a19e40fc8b4b061e0a8434b936a90f31b1c3428d3119ce34bc29e883910c6490c4138d471a561a7435e936305da30ec91290e08f13090c05181a90d8e1a1431086230c220fec43c91270f120fec677868f11ed25ce419881f1d7123de0f0858b23ce17d464e9073089e4fb243cc62315111e261fd8ce7170614f483942438352188c0518b39180e2f3c29e80a50c422f8c3408bcf0c221172051c1a9087a188431186e70dc218441fd80a323f6117c1218bc917f234546b08789174d1e1698a86230dd2026c38490dd088218ec89280e088bf1b4434d913b249a1c0c209923306fa1484184867c848714ec36381a901464f0434186210c4618441fd8243023e20e4921878508be20ae7528c008fd70a8461a4785823e14ec9e08683169a4d1c91642438a761b1c8fd86830c42188c3088243106a214c3c28d1112e62cda3c2c53b0d06261459f42438a7647ec34186210c4618441218b430d361c0c31392148487188c31091fb0c22090a051c1a9087a0fec05186210c461b9c30887848f1314ec6b547858a761a0c3c28789023e1fac0f0882b1a32345a415c11f0a7639523f5c53b16a11e2629d8c0727e91e1629d8d091ac62fec5cf80a50d8a21e20efd0930911028e0ef80a30352184422f462d90561f5a22fc0a50a721b1c341845d87f623c20efd135014606a4310861103be11740f0811f0a761b1c3418b7888bb047c29d86c70d060fec4238865107220bc3fa92431a8e3c843478e0283bf1884311811f0a761a0c74140a383be028c0d491350c22047c1c785390d8e1a0c88740a38352188c89a80a3262a1b9c3708611023e14ec36386830e2620e4921851d21c22d220efc1a90c4644d405186c70c4218445d18b750d0614e441c924310ca1fd408f81df13862e820efc11f0d0614e441c9243169a29a43478ea281471e241fd8ecb25420e3c29c86230dce184417883fb023e1fac05193ab071e14e43638683245a211c82b88650c5a18a441087f511ee093424381df1d9a117422f8784a757188c54b5363855a3af419786a105d221ec16e52a18d06188c5bb8b7d0c5214ec9164ecb8d8e1a0c31086230c222dd45d18ecb173944d636381a90c4218441fd92a1226a4d8c54f53a9803a254a89acbd5014a14e434188f09d9714e45c0451d8d561b4404d8df11d7a147489a81d71d9600d2950d2a103514e7e3f987e7083d4dd62f3859712a54d8e29c8d10a67b10f431185e710f63af2950c62314fd49c615086990e3548569168b3e967b184c30b8b3c97eb13045fa4c55970631545c25205a1d20afa817c6ad205d3e763418f9ca3db0784235d39f08d512069298853103a1e7471f8481057d478e23691d18d5a12d28dfc2bf0576196c32784870b3e1aca534c11f0a764fc499584c509923314534846d0d5a419a5ebc69b0e0506a65eb81a8a33314f43638685245a20e431392430e061a6c6208fa71711461670486c70d0a339c5c191278a7a4ff2809c6990d0217bc9eb4fbd884646642d34e55814a39526b5c38f014a1faa5a6d0e1169930068708c2e97f3047c29d8fbc97af0c648f64bc98a762f645a08d4f17f630041c780a50b12108c3f2881f1e5a17bc2f88c050e222f2259fc6c717f22ff42c688470d3620bc38186270c0d2cde5ed8bd50d364ea438149859c12) (ReplayFast.packedGroup 6 0x169c73092529c7f4be471f53cd8d0207849d988388e07151c38153b3903e490c15f82b9022a19649d984a0a79313647374dab80ba36aa9e0c61b0c262e9a69bc63323f61c5c32344818bde2c6223dc48108f611f469b53bf9c7e11fc15f47f78fee121a300c6011035172615085c8a77b078454b53b589b639ba9d9c3830b4d4ec62c5860894d31b1c53453ab897e0e3479f503b83c24be481d53a78d921b1c6a15035908e162c81a5339a44e181a12bc06f04ad459e243933923bd38260f09166883f100c20f4d4f9c12353a9cfc681274d4e2e25a84b7088615ca9b7c28524e94dae08e81dea6c716c402e81eca1eb1b4487a51dda4a6477437d5347899a32da99ec0dd08ad2f5e313854717ad4cee237938aa62b19fc7bd52a988de19f2849c7ff0a0d394e08e90931ca54a862a386070c4e2f5a35fd1830b610bae17586bea507017493cd279075149ae43d924d85a60c3a37cc83510ea1be2887c335221d359e36286c71acd492621f8412a46f151c91b51bb8b1e46ea381c6270e0548de43191db264d48561428206a4270a8489552118992117a903c58f0b69474e1738e68a3770f147ae502f8c424d32765c1dd19cb18842d946978d2e3392715c6a520e5120e22d8403097e0e249cf848298b3151c8fd4bd9a46e494a5b7cb6f0c3a18545c34b6f99d6185c5b74b4198b22f645a04e139d7a21ec1978eca9a37007401983a899cb339429a852b19c53396672852f1a35382e344902e9a13100c7054d018d8e34225cbce2b0f4a0ae432a864f1c252dce5cb86150c2e2dca5cbcd010c3a2e5a8cccb030be62b72665cccb14dd463626084c5099228f28c3c6c90d8e3482787c6930d2230f2665c4c3098e332a694cd29099632e2628cd29099e29825fbcc51097e30925f0c2a10d260b2a5e5cbe117962fdc25f8be897c32f8478784cb177d2f865e184c517c130e661c84c5183929be5378a45097e297a8c2c53323a537f62968dfc98af0ad418748118d1e1a4c3488c568af314ac2bc88110a113dce33f8f7297b318745ec5135812e026418942b585660ad401a510f86260c4404c866f221d44ae34292108f7f1efc8394e2b90ba38aa893c275044d443e19a9249062644161408704a1eb0c3c447867ca0e70cd4383505790c61ffc8f04fbd86e2104a5d4c6890da20acc2c9867c96fb2ea430a861716f92ea65d4861d1a2d3b062c686291d823be2790cf210c2a185c5bd4f21974e187468a4ecb8d5a43526fdc4590cb637ea732c4651cc937ee9b784a09a23073c0f64d098d8a1b246a64cfd855a0d0c1874c2d8d264eda43cc6c910f12d3e0da857a8fd733f43248655220d1e169658713a3ce214c32c8f668a3b193c97c40a381460ca222ec115097a05c693586b68147028c34585410fd605c2211c1b5031905c6051817108ce3b2a0b8c0a30a82119c290817102ca117434583fb2406184431186210f0a108c5ec8bd316824de46038d1088471a142a084670a4205c434592030f0a188c308816507f62d3c2118d151ace2e9c67386c51a21108e342854108ce14840b8868b24061e1431086230c2210f40b2871307f614dc28e84bd1d32126c08a8383185a108c36293cc985b1a14684918d1bf51476342868b0a82480c31093150c46184423383fb0a3a3dec211c6851752358c05281e1185a0454250838308463ef43f38651108d30b634281910eb61d8492186d90caa0af228ec6850a82119c3458d091a2e1b148d58c2d0bde30cc28e8d0e9dd7188c71c4b4f9ab234045cb86c5169d3b3631085b89d07186c305482b8da220aa22ec45d01463b34914841706fa3a0a766c0a308ce1174765c43d1d053a8e26d87de9d07136c99d4e6589b6126a72ac2770c8d38b617783568c1707843054e238d56351e2cb867c9a33078454a445d88ba0ca2683d221062209fc1134bed8a6e14c45f64cfd8cfe3952618cc310a5614d467d4c3f8cfe384a618cd050a5e35025dac61717192e7633f8e2296eb12f437a482b855a394222ec6c701461a2c1fd84670a8214840b292030c22188c310882b08ba4de45ed8b43169f14f468847eba40618845a7445d9056028c2a0868b2406188c54a80a310561504389868b2406184431184670a4205c43c2845d16ea1a1498a83fb03c22d342c586850a82119c363868b07f620e45da8b9d0a3a1faa5ced243103e0af467e85a688bb2dd434285410d16480c31086230c221b1c5d08d0b014a11746854b7785420464882819096eb1a2c2a092030c42339c5a7c44f09ae2d22415cb4f0146150434592030c4629fc1fd80a30d8e119c2a0852102ca1a2c9018611105619fc42386d90fce1d8468c8a9e969f20ac0518b750cfe1a2c2a09203262a188c30884670a42059438986c707f630b45a7851d156a2d345404b4f8d8e1a2c9018611185a19fc423882f1a8e1b643b087e71072490c3108623173a45fc1088ebd16ee2d345a74c2d8cfe20e4921868f21c230fc7094b7798623e9c5bb4b9d9a0e34645ce4b7588ce150429081710d16480c3c286230c2219fc1fd8afb152e2d3636393fc905714f44158a9e96931504233849b1d320dc402d83aa92e717cc7168d469057028c23385410a4205c434592030f0a188498a86230c221c4c29e8973089e2d3428e8c2d0d1e20ac5ba8b5d169217d49658b5110a60e0c3ce84a11a67))) (q (ReplayFast.packedGroup 6 0x27c01d903891531cac03a48938a664c4a446c5351069222608f90e089870a8c17d445fa70201d206cc39f2611009634f845f004a249434f86ad12960a8446686a513be1b1406c80d512ea13647708e41130e15cc08a85351d660e7c4e386192255009622f86a50d521ab433688cd01b203542618011004a27544a489710d8a136477089830ae614d47598541073e26fc30c93d8804b117c35486a509864b9446686a50d5a036406a84d91dc239042b981151d660e0c1cf8889054200944bf8ea90a2100962a0865f0cda009429a93c313961b149ec86110c3a487447a4889926e4f0c4a244c381b2035448f84c309ba3b842b98eb30706242c1cf890f2786246a261c023002e242c26c81251c81117e22f88cd098622a477085470d4a1ab434f868d1272222444988ab098221c49298323111a0c64716493980d6008c00b8913825a056a454c8cd0986117c0358023002e04ec267888582563d8a261c45f0d3e2334035899721de221445484c31ec52216035815a88bf1a9435486ad0d3e117c4e88925129623344ef899700de01b4011801712ea139c454812b023a43840da879b208e41ac83191db0b9a0b1c77c445f897a1a3422f92531216216c2738817110a23344898533126b06d42be445f919a12f4356801112ce24d449c84e70a66117c44449678d1a12f492988530f3a0044870920d09ce259aa46c46d0ace12eaa45c53b09113e0e09f813d1f0537ee3ce86cb05461c6c41a85291bf51c7e38f86b0a9134ec40ee821104a9521e31182990c8d52163558c39290719e417245eb8bd616daa40c62128ff0e7c8cf547d8bbe47726cbc13d1b2d4fe630993f8a763184c9d851df8c26477a078c1af01e1029e07480a6a31314fc8c44d6b8c4a35aa640c6c519013ace2a08eb2a6f31a149bc51578d8e455a60ac2731829091e3408246a63b019498e4dd1833637429abc06526ad311e2e68c4700c151ee3bb872b00e600140fe530d811e4c3259fc681167d51e62978838824f48c4093463d8d4618f43825477876a1154a3754758c4234dc4975473823e2372a38c05b075144163828281220a0c4c08781769f4713bc7d14e378546046488346398c7238da2b0c5610de151be19f833d01c151b62778584a8d7152c42254699d7a0cbc12283589f7f01449404fb983863ee47df8fc4a8cf503ca0c54658cf639a2a31c3c90c6a3d72a30c2850c8d044e336866f0225517e2c8839d0b6151762dc85b30b220ea243cc52d10f1516e33c866b05bd51662ee867c98731aac2f44bf798722fdaa2bd281016907660ec822ca8ab18dc11654539ae208b2a28d3690101513e2c98ce4a5531ab4954544d84b60974149822ca4b707b40e48c40a313155c71d5155a2aa40cc11b918e8ee32a742658aa48dff1e6437f877099031b2c3638c9898e34624640852f18e146ae30e861718e94626295853518dd453e354925aa297025c04c9220a057026c8d54311835e0c42812d025231240ac11b914ea04b452c118823d2049452e80c823322953a1e3cc80811d0e1dfa755c4130b223aaaa25c5f31659512613a8228a3d711b48f544fb89f6148aa23c6c30825511610982f8a67b032499e5443a8265106a0a8646a87f01742d852b1a33213042628ae08dff4ac437f82330f1950f60e5822aa6c719e40e693629ae3032c6b8543b835649baa0ec213239537ae0178deaa3570dc401a4c7ba356318c2628c7aa3571304a0e504b8cfe46aa7b1cf6320de3d440a1904aa1730a6412e4f639f023d8c0a490b89f0304f409f8f80a8730a64a1bc255286b0d64a19c27f045950866028b429d0f4a8c7434f139e26020261ccc390996508297ad2f51dc150c66208e69285f0a0c104542d850e18faa13c4430795509627b84b89f7f0f447df5423a4921492966c66f259a0ad2a10cc19183a13046125413a826191a25fcae9160e12fc58e541f8d56503c33e541d8996317aa0dcb091e7e2c52602cbbb04263012a0cc6ad24b5503e157940ea82b032c066863ea82710ec22b540f856200d29a3c43908ad230e00888c2a3bb0a1410451bda37a28e42678caea37b13242608a3ca33b1a3c8ee4d27a33a46f417a9116999714d42be4a6f999629bc9a38d269a8334142018d4089071854241540d8d5a11c4158867c9a5317cc54e4ce199c250346944d5ba3a212e423783ca9a7740041714c418d5a0b825fbcbf7188133866708d3b097e356aa06c4c509823332a05c2b706e91c560348714a80f042c086867c870311bc1c053ffa1be4b2a9fec55f097521de43b932694bb11cc2094a0394ba13142648a0294bb2d7c2688a069487297426284c91485297665a84d114b9172634985c8a7f71aa42f2515f8b1646923c2c1e10f09456e8a5915b0c06457a9fcc58b0c0d34e636286c71a714fb61c793eca7eb15748fd5093a126218a9f6c38d195144161a29105061d4f6615093d918594fae920835ca7b312f49ec849c9c131a0470452278c0e489c28450578d8e14bc82b53d9822a44aa28ec51d0b453e36354867d0b2a3e329dfc6130d8e1a040f088392486207c9df53cd83c211ea97cc65b0a0d3dee30d93cc9cc317bc75c4bf990a6214440091db17f2141a716c85123b6498418f8e2c90e31a3c438485d8c261a047bd45c983c2186c34085c908b2078434982a105721e843d2882110ba) (q (ReplayFast.packedGroup 6 0x285c77a8a1d143611fc23c847d098a3fbc50a8a2309621a3c2a385571432465c50f92cb044a091c4298bf91002284c1798506a627047c34589ee8963197c3329313096105a60b48924a7874f5428850ed8c3643b27f7c6e31fdd4ad695a85a0a70306ec13181fca6fb1c94039535582d201e298fc0f51bd14c4e1f28f00a60f1b8c945c55f0b0929a63098a68a44f15bc37851a9998a46a4658520d93062d7a8f4c6890d1635da692cd25099e296a8e0c6870d162fa408c8a5e94d713042648a6aa27312f489c91c1098a44e434491e9023e2a9c8cb85ef155147a608f8a9ca38312f489c8687023e2ab28cbc65f078a199425b51478c6e191a89cc6890cbe1a1c345866516022c1c2fa85ef15ba05f458151178d560b9288ad113080647a432b91c0a2271854201852f244d43d625d84b509b24a52320c2a304260bfa186c30d0c8243d2888c1091131443629d912a8a2f0a0c93a437d86fa145c77f51039f36147a87ec627228d43b60f0851c9d2b3a548cb50eb8c4e43326e3c01d1b8d3dd67ba8e6ea1a3434425385e6a1a30a0c1699274a1970cec49750b18c4a49ea857c6250b6542aea338034a1531a942b88706862306b418850a78dbe1b6c12a8e86a0df07246f345fb8bf64eb23c2c68f0c361e1282ec33b06b5416e23290398d5a12da805c68b0d9e150437650098a964c9a7fdc6e70dd609627fccf1306e2020272fc4651cbd1806296845b0b160e3c79684030c013dde745854309ae3dd602d849a9b730c8c15382f89b173dd46c58db89eeb061c6dc4f71807e0d8c20d93071edf039403b4f6d850208b27b5d46f0e0d3da6341853b10693d6e2e385cd214d3d5e7ab818502fe402a7abcffb030e43b2719c01f010938b67f0905b030241ba6e2cfdb1fa23f7421881bb06c20f3c6234db9a01205fc7fc4d8b830a43aa5a4d0711fca060482e49df964a346455649c9809e344248bc9c91202078449447fb922e23cc0f089908ed344e407047659eb6053c0a190d085af083410482d724cd18ae01683aa8383073c6f341899d16070493b818108be06242a1868b092e16140d7862b1692480c198876502124d523b2c3cd263e06bc073857513be1fec0cc81b70eca1da49bf93111b4a3dac6c58f69013238126c5c23304c20a3a5a4c543031249dc0e084970b0a15d45a4834d1f36016c0c0809d02c204947b68e2d0ff60f8485880fd01ce06646e290ca9693150c24b85851f361a2c0c480e724ee060422f81c100b602342ba86ed0ff6277c0cc81b70eca1d8c9918065035e0f347f7855723fe04dc160834b04be0a1c40c862120720eac1b7911322220f847b849dfa15e3d5c1f090b08ff74a2c7ba8143215d18ae1a78d8a838349dc2a181c106b63a2c02d84970b0a10e42af8161024a00a401192408383150c7198e8b0d16150c93b818108be18ac1ac83191f361a2c2a18189079a49dc0c0845f087218ac1ac805b09220c743748581002215d43fd839d1692277c6f585b30382163c8fe49df863a1ba422f89df0b2616cca0081cf24363dc48559103221a3f1c87e41c181fa07024efc3191fea00d23fdc05b079a039c1d5803106de049409d87fb033206dc3b2937f13be2d265a483d707aa3dda5a4cf7507b2445a0e0c7fb0382050c0a28f748383039c0e087fa93bf36947b847fb9eae42bc1eb90aa8c570d4c6c5445f804e1d4a0c4ce8b092e016c0c080e724ee15d423b845f0c5606247ab90af258642a43954449969214920c4c9df0dd21fec1ae8e8b06b2150c24b8585035e0c7c02d86110a8e062404e8097021204bc783812506620cd41768f6f089244543128db904a5445688a886f24193dbe227931e8ff7277c37486db0a861a2c6c5462b82764df47b7445f9d16125c93b857508ee117c08485430b0a22640d6862a88bf06640c080e71ede1fec22f49df8a863a2c24b858524ee15d434592031f363dbc4ef50a98ffa134a7b7c1812516117a4efc54301ce49dc0c08e8b092e161434592031f361d4c376857508ee3dbc961872b0ece1ff40db819b033242a426989dea1530d348544f6f8a86039c93b81811d16125c2c2868b24063e6c3a986ed0aea11dc7ba8f6f03361fee0db87650ff6134a972c36508520ee27b7cf6f069a3db2961c03900e94a2e0a781451ead117e0738f75215e00e40cc814308be06da906cb6b014a32a2507c0a5141d44565b680a5195543be00d90eea2130a9c17d50ef80620eaa84ac0330062502a847c13d1fad418e1308290a07310a421891148bb703e42ed5035809e07cc0f686250b6140c60e8827d040d3eee07d8f9f87da0212770cdf507723aa600689c38026269a317c9c30c5d1ce631187388a4314fc2ac85209c830a141064e2da06244c44efc1870302423c7cd91088e2715047dd451d8e26192c28e47138e261aca4eac9c7281e31024e8c3c50d52163c70a902f07464a2c2f4457b8a6e15ea4e5c53b023612224e3c595078e17a24dfc33906b5265e23884b6930f19fc29e91ac9307162c410882f2912168a4bfc31d27cd25d602e902a92e31a0481a496784c642524a5cd610c3234524a4c099012a094c4584945834e35ea49cc0f900d606bc0824937813209f4070492588520d941db491f886a4b9c00f84129237069c09c490f85ce4b0a485c5411f3d23d619d82ee9157188c90f409f81d6) (ReplayFast.packedGroup 6 0x4e0098d8b81de3f32009c27125de17342189341270e0ee4009806099d3055c7eb4c4981de06741244b8380d603e45a6c5cb14df00847f2493988523f7c04d893894af146c9144a079f9a21560cc8fc88493170c1248091011e002c7e98fcb1b860c2c13f822f045109261318067134e3b6c94c81b9037e3f3c1178fd304923b0c42a83071a0d140e000800b0a0527fe7e48ee52789273e380942c938310c49198fe6936f0d447ec49a18b9a0d8421883be932b06f411881e327ee39ac26148f38d8e23ca4c6ca6f237a463426884cb14ad25f623290f492f313242678d2292a3362c829493d8956129433e44af895a12bc9334147a2623de40a390b2829b051c0a6814f208d0c5618d8314925b24b411b82311fd924b67f48233217d248e1218a609213503c73448fd91fa046408d8b3891fb281c08f89fe91e71b243658c8691db0d8476348df809a04b246dc199026d235602d812c91972b742608ae09193279c08f89ee918b36b41128d7e917b0f7c76f48b78866303a18ac31503560c3a458c1ad0a1e4a7a121c11f0485229e9b181ee914703d49a344fb8ae613ec07045db82ae176a44ec10f02e922462cf8cb0910f1a1477447fb9786237463146f381ee055c044448780a2021211dc53b0a7a33a2069c0190056394a010d0810476008400c802b03da40bc46d40218476188400c802b2102008479a8b4c8043008484088b111be034c46284030c2a1634379867f090e2302305c465273517fe1f285b084774204458823b01a6235437990810bfe1b2400c8099005622dc0f081f511be1fec3058ebd229223023fdc2e70c17182c45e46f389f243fa2ffc6130c3623f2069c0290032034c846812c81a7232c010889706da221c0698923200e1bcc2ff86030ff6407c49647fb8d8e19fc347908111da084c41a890910ea4c2c3fd40d3a102188444b836d004219fc80386f301a6224436385ff185a219441c87f52486227408f911f1d41227604c88f3127a084c75e89509123225c01093b91329034e04b889706da008433f889101a626542609189136d221e44b8887116e224608f88c8910f237c3799007112e0db401085ff0c062324363867f0136025c7b4886510ea1fd480f846d2312149c2a39327131a273c4de838f23091fee04d8099012e0c4c18b86eb0cf6149239ac11f2219187e83288b0890f084c73a423b847622da20ecf2f1c590db629d8978847708ec04b852901363ebc87f423b805200642438897024a1bcc3fd8019090e00a40928e8b023200842438019005204943798887200e031404a8891136e06d43f58fcd0476107444e861f0e6a0db496d8f46913b0064015859b0b3a07cc83048918232439c0104887912e00843fd84cf1d1626844db840312f91fee44e88910806229a379c09b012a025c379909b189243c2243c019005204ac4e08887004219fc803909b21e6228c24386c70bfe20d4432912b1072214c3fa82a30542490c8df8951127a0afc7c387fa938343cc0108019005204ac443867f01a6121e4ca84c9114d034e84d90070c42034c0688095012e1b1c30185ff10ca270489588390fea196c15182a124860afc0ee902f0b7218fc1c1848712a22e0c49e50f38042221c879932b132943ce00c80290256221c873d09b200e17fc3f5509b8136025404b86f320b1264608c87ea9147228c2648990a0ef133c98a497ba0ee25f4295897aa0ef14bc29a89a09ca707b4817499ba24243cc543402180422392475c0d3018a115a468c39f2259220e20186152672141227dc6cf01a6033c04d809709f50086010899b0136026404b904111d621ac7fa9221094a129c26d829f0a4e22dc46888831192394c46549ab846e08cc83b499ba192262c4cd89aa969b0c648a5499b8a7214bc4cd49aba10224044c589db012e46244d584030c2a24a43428b4ca09f0cec1da500f8d0248b2802c0390bf23dbc416872e935f029421248eb86323fd2010c02111c91da6807904e830b4014873818520c100867fa8021019e034c06280d126061da404a80290032026404b8f85066a3df433789af0d7a0bb431f812511be23ac46d88b7110618a408c89c09ffb0ab48a54f878132025c15683149e6f00ac84081ec9e6b07b433c85b293633ff44d84f339e6a3e1c79982311e6d3e1e11982371f0d3fde3108646935f19bc84d495f9f9e167c7ed490392be26bc4c68ff71205266e8cb899aa293084c8a442bd830a0af25c1c099012e0d0c5c14f97892e0eb27c2c099012e0c641894f359e6a3e1411e8f96a32f225c4d55139806600c415b4fef824213740af4f7f8d8e185429e88349a8f1b343518d469ecf477c5a888250c9e471a77ac6cd0dd9378631283a52385375612d80f325cd0a962b38d9e822f0a9408b82ba9a3f14dc41a4a25871e477a508ca11023e28925fcc3351fe9287633386e522963fd22d2c81d1ece19642d243c3878612da50dc5cf0bc928663498f7f1c01285e68f8b1685e7196415c4225897a089408a82f302b504ce13d813294270fa425b47f9830e3752179d1391ce244e425e865f0cca12dc1f6901705e512c6344804f03e6072c0f786e50dc2405c3ee825888fb4b043fc42f3830e3782112c22505e61324345811915410bce08d91c0844b0894343868b048f297c08f8a20844b44e425e86890cce1b94343868b2626)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc40683699ca63f620e9c0c9003a074a0d8cfc9032a3cac6078fcd01d606c47f08f0b03ab485c395807b07c23f92003cfc903aa001c162893d1e550b167e48fcd028a423c148c5db1fc10756064801d03aa074e96d8ce903a507567e68f2b1f92050c6b441b19e5603ac0a181d51fce001c0e48fcf007a01cc3928def06fa06540d842399daa4dea0eacf2b028603ac0ca8db3116e07540008003007a4c747e7826704da0df47ea909b1fa507560a188b701d606540ea807300123ca20eacc0f00c6065407588b71ade4c047e5827303563f620e9c13b1f92060c1608fcd032a05741698fd903a63de40038fe71d8e09cc7ea80ef052237643cb41d382ba04ec7e4818305823f3446d874b081612e40c182d30582036c0d681d303a24ab20e9c1ad1f963f644d68fd283073f340ca80c901b637046dd8dbf1b7a083410390311c3216ec00e81b903aa074c7bc8fd31f9e4b6c0428fdd02760f347e483bd035e06b47ec8fcb1daa0c5c17a937b15621d143a681830c1615a49a887d915962b3460683bb08b608e41b482c4877b036c10380c9003a4b6c7bc90b5010906c69bd81ab1da9001e06d82091fca51f47ee8207058216ec0ca80c91bca001c6e78f2b07b206c47f1842f1f9243fc1de41b1835e3f240d88fcc9b9f3f9496d8dcf009e481c4af89f4800f036c1038fc91fca0b0410485bb032a04dc3a692170fb21cac6748f2b07b201e400383ba9bcb036c1048fe528fa3f7410382c10b7606547f083d51f9204dc3a692170fb21cac1dd900d000e3f6c03c92771e5535a6795819503923f3c01e8de51fb206ac7e68fc91daa03ac6b44de59f9a0c7c7f281b11f9136ce21884331fba129c7f14c0f9f9224f60a18fcc916f189c16080c901b6081c818820d03923f4c7e7809104da303c45b893d1e55303e16080db040e0754106862706fa3de47ae480d832a09cc21893571d8a02442eec00d1fa60efc2dd8f6086fb3f940d8c80d03623f9c79580eb1fb2065406e80db00c637046de8c0f05824e8c7e7803d1c82081c81880730b7617742ef8fd326fe499c7ee90071bca10bc7ef837d1fc5303e79580eb032a303c7e7803d216601ca607c1b11fce3cac0758fd91e7a3f741ec8e7300f63f8c39281ad1bde32147e5480d9e5603ac7ec819501b63f5413285fb058236cc99445fb9e563f6413280eb1c323f3c2fd822f04623f4c0e8822683633cac0758fd9032a036c8c281b11f9606b47f186f7101a3f54208873d05821e5c70c937f275a3f3a406cf2b01d606c47e581ad230a3f8c219880d05824e8c7e78c0f182b40c40488fd2901b3f647f186f70866189c07581952652203460a85bb0e123c9c4748c0f1f9d1046075841106553cf606d85df1e2d39ce075819507b210bc38a827304ca3f9c161c6431fa906c68c281951e56023c0d88fdd0b8210c473941b182ca06c46e08dbd095e040c8c280db1e560b0c2168fdf22960ddc0ca80db01aa00847958dc11b7a38641608f3d1fb601748fe902b281e1764a0c42c38206023c0ca80db0585461606d8f2b017209b413982671fa63f647ea81d103563f347e48fcb0286426c8a5cfcf007a35bc8a4c2c1040d426e9d183411de5087603182710b86269c40c800526f90806037802101c23b5c12f828304f23f4c7e88fd5037e08040fe877b107e0874301909a916f06bc7e688b71fc524f60e881c903a6165c00e8dc11b7a4b6c04291491fba24f41f48fe50b6a257c0ae83511e6945262cb83b31eb944c622585cea243098488fc0fb1fa939ae010910d1fb2447c7358fd2a21b0994139910ca23f0984136910d9faa3f9c07d843b0b9d43d68188fd29d8f3f2413b820921ea3b1a87fc7d5242e04da763c0f7010a0f3496d813b1f9a3f9416092771f76190c7ed8fdd1fce0d8446d92191d8d43d67e48fd700a23f6c2dd8fcd01ee3f9416085db1fc20f6c0a282e701120fb47ee88db24324032316cfdb06c218b26c9c3ed1c6647da645c3cd07be0f2c1b78fda840300842e385c31fba364c7f3400b834a0194163800b268a4c5c9c3800f0401002e004800b19151c762dd83cd078a3f74034871ca1e7097c13b82791fa23f640df82c721e3080495f8c44a1cf3f9c218842d1fba426e21e8fde836f426c0db50bfa17e03e479550bf8bbe3f747f280e3007a0f6403b872d01f64c447ea82c984c20b22859d2bb2855426e0a18fc8a11b098411885faa0cb075c1164c479fae50147e7473b84e203e4623873b1fba10dc4ca90650b863f924cac06b0ee61ddc9a8876d242e04dc9bd82c70006040c76a8fd9012e068c0d58ed71f9e03847e98279132a3f52832d2a703463f3a39dcc4701f209c42e6843120ca3c544d083bf1fbe3f6c1af843500a21cea832c7d50fae485c957937b20c3003c0fe4c47879a0fb41f98fdd1fb60d8421889a1188e1f540078d84a0a701ac07b80e0a08f066c1328818a03f3f2c1788174a00f024413593449fdb098c1348fd525da3f4a767c3751d9d3fa63798fd69f27171c7f24f7981f200747cf4f359fa63f3c7ea825304622a3a49cc42f12723f8a797c2810882104c9b480330a2a08b477582268c5b17047ed895f07a23b1c31685f69db74ea40424ec39c323f3a750c26d247539ae8188e5385a63f5a716c36506c63f747ed83e9090d370e0488f92802703e400983cd0345) (ReplayFast.packedGroup 6 0x3f442e68fc9033e023c03283690d6a1d0495787d900c121ce7eb87bb858e26da1ddc00107763f722fbc0011fba3f2407e80230052001407180e1087210d47f188731fbd001e01780070bee362c7a68fd48bef059400385f7005e1eec09a45f780023f7401784311fce0a143aa820e800f00bc00385038506394c1034007800e3f921ddc431026b3f24047819f018303f41b49316800f05940008fdd1f92008c0148005000e0a142ea80c1084e03841dd80fb01f23f343928fd51e5637bc6428143058217ea060c00102ca001c14285d51f92067c047806506d2030c90b88b71889001e08981a9247a178a000cfc90e1603047e88fc9026a0b1c7ec8fd706fa3f240038f2b000216ec1b480fd1b163f340a18d8528f50a2e13c827f1faa3f4c6c58dc281830a2c09a82c11f92019401789532062081c7ea8fd30506362c7ec81a51e324c44831400780020f140038031003603040429281019a486c2388ce909690a2e281828b1fb1140e00081351f920b1c7e885df21cd0a2e1458f2b084e008c014800501f2038414390e6800f3f2400d813b000e4a02145cfc9127a0a2c05d80bf000216ec7e4836901fa01ec9bd921728f63f442ef8fe71fca36cc2fb428b817e3f2407e8d5c83ab3f240118029000a0752000cfc901fa00c421b83cb07d60fb47958ee5000202fc05d937b25762652000c031086e0f2c1f68f2b07ca3f6c01f83eb1dca0f347e480fd00023f8c0d3937b242e1cac03c4001886e04d47e48023005200140008fd503ab1c5c07d8fd90b9e0b1c7e84001806210dc1e583ed1e563f246c5870b006210dc1e583cd1f920da407e8c0f26f63b4c90b8001115104d621b801b0a0604d49b88f2a826b0a2c7ea80310a0611c41e58fc901fa04d42538fe3034e04e490b893d1b1616ec7e483691b8236f4a3d8fd109fa177c0878fe71f9610cc986413585163f546c580310a0611c490d8fe1096a3b940ea81348c5b03040a28fcc8a070f3428192170e560fb4795828b1faa2b3477283e70c5a3f6a566cd8b00f526561f583e51dca3f949638fda8a073f24281870b83323f3209acfc901fa129c77281348a073f2407e813887df140c385400787de001c7e6428b9f9203f4018899504f609dc13c82751fce3f447ec8fd3159a0fac7f285c31fe24abc1f6874b1e563b941454acd879616ec92b89a7a57e3fc24cac029000a071a45bc02f229120361b480fd005e4c5c3ddc2c104151d5615892348e773cac316cdd31fc90dee3aa840b06f5018696880608bef0f847f045e182de10a427c85d79dfe3f7a2eac0230052001407193a089fb17642f0867c877703e47e68f2b02860f6403d43698776097c0178207077613f47f3827306d113f621d83bb04be008c014802f000a038427e822d1fa609ac7ec8209217e311a27ec02904be008c1dd8031003600bc6e08dbd056a11c410484118bae51621ded2ab10f60c5a1ddcfd1004609c47f3800508763fb21bec3511fa90cae3778fcd03320b04062800502863f5c1698fd9221a1042162c445000a09ec5379052852309ec9d0421d81d6053c03a41ff843a07fa11cc5db1fad087607c843901823f747e6806b000a3f9401083d501c208747ea80ef04720a141408fd11fa6171c47c93870f2e418a11ccfe501f23f747f39277034618b210ec06b087203e40028fe5004203847ee85cf04f63f447ad85e715c9030606080f91c6503062219427018208747e84137800a097c1338136843b3f94010806b000a03e493b81a3126e173c903895f1e6904de8298fd481833f342218fc90332509c2dd806b000a03e40608fe717063f947ec8021058e038409b82810e963f4c0c1d2af1fe103067e68fc903321cea003c1451fc100167e680051fc208743a68fc9028a001c7e888db030608e2002c0c11faa001479583f71fd108763ec821d1fca001479580071fa2032493b8085058a007c14842c5800a3cac0608fd50fb208743ee882d1fca3f6c4af83db0bed08767f280051e56001c7e883cd07da0fcc7ee8fdb0b8e4032060cfe5000a3cac7e680071fa2065413180ef043a0f341f683f31fba3f6c2e383611dc213f406042918b76171c8fb8fdc843b001c7e882631fca0014795819501ba032493b8089010a068c7ed895f0276007c7e781bb1d9a2b8c1e88fdd23ee3f242dd899503f907fe1488fd683a7485c43040059fca001406ac0eb1f9900160ff80071fa206540028fdd0b8e0f64770826f1fb2303c0c192bb00f5001660782c51fbe024c0038fd103a63f8c0ff819501aa033c6e08dbd043a3f9c1be8fe106564b1c9d680731fb63f3c01b800506de47f435484a50b76175433e89a725660ad41348fd51de63f4a195c0071fa2019c0ca872506563c421bec0071fa2074c7f183e100f61c949bf8def1cae060c7ec432b84c60b0a162c37701ba104a0ffc0dd0176074c7f1842f08563f747ef83770825074e0038fd1032a06bc0e940c18182001c7e885c7085e07fc7f181af1f9208e61638fd883a73f647e481b1a12e3f320c1c195035608e47e440079f92001c7f381831e5606c460788b71f99060e0c18fdd058a074a0c1c183000e036c7bc82091d8e1aac2ec8fd51fae3f9c1338fcd058206546e08dbd05a60b447ec867d0e7a1e4c3dd832b0dee12b47f141d383060b047e680071fce3f240e98ec71faa)) (q (ReplayFast.packedGroup 6 0x3de409b8fe301f20fb4044813b03fd04de7f28021026e3f3409c85031fb104e621986f70e7a18c43e28792826b3f9401081371f9a04d47f1819d02de3f640c18fd51b1604e439e4183826a3f8c0b78fd90dee10cc7f28021026e01ac00280f724fe3f4c47c877b107e18c20b7c4331fca00847e6800518923f5413c9052826b281c7f28021026e3f3409a8fd51b1604e439e8fd91f9209246d98fe107da18b209cc0671fca008403580010f2e1e4c9c38df303fa4a9c7ef81b91f9e0ddc0278034826b3f94010813700d6001407b927f20a63f4c13c8fd9026a0b1c7e4413591f21ddca148773252603dc0008005042a0c9c7e582f124de13e428d8fdf085a38b45c74133834e3f22089c00523dd04168468fd281833f240d289fe8177035479540b7a5822492030c00500da1cb4988802101c2173c1428fd51fce362c9c44011833a3c42006c0fb0521001e7e68f2b001a001c161400d94de0014099800c800f001c0a180bb017e0004002806d00de3f447ee885f1f8e10a400882c11fb23f7c03d87010e5622641a587671daa3f2c17881b70aea0182006cfcd1e563f540038427000a03840068fd1016e3f64082832b1c0a0b047e68f2b000e02fc21380051b8236f42b980c10d5a13e42368ed51f9650ac93387450e964b5c205816f135a0bc41168fd2820b3cac00381430bf503066e08dbd020902de7e68f2b001a3f440038dc11b7a1c0405b80c1020b39347ef84291fba177c25782088183001438080071daa3f2c03082f11ca60d2a05bc0051c090036003800510be3f1c1608fd90e020d2c178800d1daa3f2c7028061817e400427c875110c10036213800501c200046e08dbd061222647ef84291fba12b41ff9290800f0a141438fd11f8e3f62000c03100023f740038fcb001a109c21784291fc63f7c28d8efe801b001c7e58fc906d203f40118029000a00347f180b700c23f9c060844701c207dc07c8fcd1faa3cac0a1887c80c300047ee81131fa217340068fe3016e04147e483690e16018205bc1131fa200047ee8fc906d204d405b820b1fce17340058fd904fe3f4c47c877b0fb23c544d08fdf23fe3f6a05bc0df02263f440068fe300023f747e480fd016e362c7ea81d504f609d409c8fe71fa61d2c2e681828417044c7e88fc906d203f414382811fb23f4c0d282c70b7904d60898fd1001a3f8c0038fcb1f920da407e851b1fbe024c09a820b1fce0a1c7ec81a51d1d082e09a80071f9600347f1851b1fbe13e40898fd100023f747e483690b9a002c2078fd90c0609fc7e9413581be00347f18fc901fa02dc6c58fd503aa09ec13a81391fce3f4c3a292930415044e7e68113026a09f47e9809106d209dc7ea8d8b1f9201941418fd9034a4d1499180fd00363b4c430813b1e561c74940420b800e3f2c0008fdd09f2146c5698fde826b044c13b8fd51b163f241418fd9034a09f47e980911019044e0068fe3020a3f240118029000a10e47e680e1033203e47958143001a3f8c0038fcb00023f747e4836901fa3b4c38a809307a63f7c7ed851b23fd04160118029000a038c082400d805e044c7e8800d050645240898fd1001a0a0c7e481a7000e3f2c1b480fd026a4c5c0488fd30616456209ac02f041500360898fd1005e04d40068d8b1faa09dc105c5f70b760822006cfd9041600047ee80fd1f9204d448d874d0fb24c8c0898fd1034e001c7e5810f00ca0da40179317200e00347e983bf04fa16ec734820e841700047ee80fd1f9204d448d874d0fb24c8c0898fd1034e01941b4820b262e401c2ee420b800e3f2c0888dc11b7a362c7ea827705ae16ec2fb413582263f4416080010a8e001c7e58111005e3f041054113826a3f540008fdd05163f9c2e681131f9203f413a82791fa63f6416389a71235044e7e4811310e617da145c1351faa09ec060828b1f9903060038fcb006200bc04880931fa603047ef428b826a3f5413d85d51f92069c1b480fd1da64c5c3dd908e833f173403041359b16044e7e481a700023f741b48f9300c10306220822d02e63bfa030cdf51d520efa003c0011fba3f240328369011e067c0038fd10aaa3f5409a8d8b0b7601847f1842f0e821f644e183be80c3155409a800702ca044c0008fdd00c210a47ef89c10bd101860308fe706f63f6438080290aaa3f541458023000a0594018801b01820b041a582b5246903060478fc9033e15547ea8d8b01810dee2aa837b1fa915560308fe7004600a4002827b0e6201841ddc43b1fcd04d60308fe708763f2400280611fce3f541458135000e3f441638fd9139e3f8c014802301c2362c0cf8369011e01941dd8741101e00c4a0a86ef0aaa13e428085d687773f240038fd1026a0b1c7ec8fd5051601847f380011fba008c0148005084e10bc07092911fc504d67ea828b000e3f440008fdd1f920dec7ec813512723cac42f8fcc826b3f546c5813486f70a2c6c580071fa23f244ab8fc9004600a4002842701c203e47958fc71f990a2e6c580611fce001c7e88fc9033e00047ee80fd0062037c14382811fb23f4c16382f506f6178409a4061800e3f447e4819f00023f741b485cd086201844548fd51b160eec163828b1fb122a603080011fba001c7e885cd1f9209d48798fd280c300047ee80071fa217347e480611b1617dc4398fd480c300047ee8431000e) (q (ReplayFast.packedGroup 6 0xf47ee80e300e601840018fdb23fa16ec0e9947a80db01b400580cb1d863f240098f2b028600247ea800b01c64eb4082872d262200247ea806d000a00f47ee800b01c620f49c48fe680db0014160806d1fa23f2400580131e5603ec7e6885f1fa901b616080bf1f92002c07180131e5601b47e78fcd02864ae49d6406d8016032c01e8fdd1fca07240098f2b0412177c7f38db31fc23b940ad83e108a627aa01ecfc9002610c42178007800e3f9a002cfc900263cac49e8005007a0004048808f1f963c1c7e9403d9f92002c7e6819901c6004c795806311ad002607d800a800b002c07180131e56018c7e48fd9034a00249a29387264600147e882c700da003c92b4005800a004c795806f007a3f3c0e4800b0196081a037cfc91fb206940098f2b00c6002c0718009181e4c02030c0131e5600fc030406d858e07ea030c00b01c6004c7958c0f00e500260028fc91fb200247e882c71175002660a80059f923f640d2800b01c6031c0098f2b00020b040308fd1000a024404980091fa63f7c0e8806d1fb625d47e78fcd028604c495d93ac80db002c88f800b01c61ca4009873a800b0b047e481a50016038c0098f2b00c64d149918fc90016038c0098f2b00c6000400280fb1f9a3f54642901f1ba101860058fc903f23f640718001000a1ab44ab82e51f960ab40ba400b817601b47ee806f016e01847e8826300263cac6c58063000a10dc0058fe5004203841408fd3012203049a28dc326fe16ec6e991fd1fb50306005806d1fba01bc21b80051fca008407082870181002e7f2800b1fbe3f9c0368fdd086e02ec05b80611fa2098c0098f2b1b16018c0028201271a03067ec81a51f91002e7f3806d1fba02dc0308fd104c6004c7958d8b02263f640058eb107d60302005c5bb00c202dc7f381131fb202ec7e882631b16002c7e4411380da3f7421b80bb000a08047f240bba1ce044c7f180b700c23f441318d8b00263cac05d80c11fb201b47ee806f1699044e05b80611fa2098c6c580131e5602ec0608fd900da3f740378005086610ac7f38fdf050e4bca05dc06d1fba01bc0028db31fce02ec7f1842b1fbe0fac97986371d6102ee03684a71fb901b605d80bf00d902ee0098f2b016e362c0308fd104c63e4c09c8fe480db02dc0308fd104c6004c7958d8b1f9201b42dd80bb1fce3f9409c842f000d02ee05b80611fa2098c6c580ba80db02dc0308fd104c6362c0368fe7017710c40cf406d9f9202dc0308fd100263cac7f285c707b223644b38c11000f001c7f14061817602dc030825f04fa3f4c1418fd91b1601b49c780911b16004c7958063208e3f32036c25f050a3f9c0098f2b1b1610c47ee83e51fca3f6c3948dd280c302ec13e8fd3050a3f9c05b8d8b00263cac7f280611f9e35cc16486030f2e3f7c9bf8d2b1ba63f6a030c0b701760a147f38fe500263cac0368d8b0002072403089751fb6374c3969311271101860e480b700263cac05d827d1fa60a147f380df01a201b40008fdf0c0601846e98fdb00ba00d41b78fdd07b22b9a06ac581268d02ee036800525e63f7c06a80bb1fb903560368005086e035205dc06d000a02ec7f1843901ab29bc07040bb80da3f9405b80131e56001401080e108763f9c2e08267026613fa05bcfd5016e3f9203bc16900ed02de0098f2b004202ec2dd80d51fa2044c79381371f9e00f421b8fdd0b820f647f3807708821c9405b8fde81ab02ec01080050b86171c7f38fdd04f6095a05dcfd701760d440098f2b00da3f4406a8fc91fb206940d840bb826a3f9c01080131e5600140b781b71fa2179c138818324fe03847e980bb04f2024447c8fd9270e4b7439281b900f63f2477281a5058e36cc1f741b980263cac1f08fe1094e36cc72b8fe2836f05bc01080050b9e109c1e48fdd086a10e47358fdf1fc6004c795809307b204cc06a934282df008400281b71fa2044c13b8f271f9e04dc0dc816e83ab499c10441b980263cac1ec803d084e377a0dbc1351fce004c795800504e2060c93f8fd3017623e496e8725036e3f742188138836f004c7958c8b00263cac03d8077007e3f6c772836f07ce0f2a0c1c2710042004c795800501be109c09b813902df071c7ee413987b21c6209bc013017504d601080050019004e07c8fe50272004c7f3802100d6001409a800d1fa904d67e880131fce3f94010806b000a4e847f281351fba171c0098fe71f9a0a041438fd31fb204dc47c413980263f9c7f2802100d6001414280f901c2004c1dd413581f2004c7f382c51faa11147f280211f9a01ac00280e104be0a1414082871fa23f4c7ec81bf026a16ec0fe8137a70e1e5c39e40139fca004c2dd85c11fba04d607c8d92802704d493b82391fc204e40098dc51f9d004e09a8fdd08623f9493b8fdb07a20d841dc87d7255e04dc09c8fd101f201ac00280131faa05bc47c8fd282df112c93f41398272236409b81351fba10c47f292771fb60f441b083b90fb203e403480211f9a00147b08fd304da21543a08d8b22623f5209cc1351fca189c010806b0002179c09c804f039200d42ca8f5c8273189c09a85e7026e49dc07c806b000a481c09c844b126d04e67f2927712be04dc07c8021000a44c479a4137826a08e407c8089027607fc25c4135886e3f940108005026a3f4409b8fd501ee173a09bc1351fa2) (ReplayFast.packedGroup 6 0x4d2a476c6e50dbe40bc2c7839d280e15aa473ce4303d616e235fcd6b0d7d083e0b58531041d235e068940f11ad04de271813691b748c446a48d78d5a4b8c48440e581ca369245dd2df1ea5091e123811b02322fa241fc4d7107d041608c853b020a196c89548b7a0e23e0c85d48a98cf20a0a451c89d248e05d2259c46d0965227e37286df09fa0b92259c4b30a3d09be87784a084d709bc1359160804b009497b44b388da12ca439c66f096d21861f891fd2695217e5e28cd30b9a331242ac5cd1a5920fe2ab8584907b11b42b386a50e3a205621e84ba901b19bc33386750cf6419217cd10905f2366c95f88f88adf15bc76e4201840214923ebc10f02f51f160908123006905f6354817c828f0ac40a347bb828a236a305c68b0c151dde36890a68bf717ec49747738a7638ba204c429081111f6278847c826b1aa409a476781ee3b6a3b2c57f11451bfe96a86fe8ea3138c983474181ca4b0a39cc2990e711cee01c8f6e8e63137482d472d8d52271a394c2e7137d1c7e26c8e7c8bbb188c2ee471d8a8238f20d2c3f703491c6635292268e2b11947bb4345868a4412385c62328711bde0e594528de31a145cb46ef8d064f1a34ec53b1d5d194618e94688c63185c81d462d8c36436a2fdd2eb1a6d05060a08f808bef1b4474345e18d9e47aa2eec31d2171175e35693fc8bab0c6488744838a5a120a2e7c2af1c45173629d93f08b7b17d49cc459583de07cc0e58ffa8afb19fc3428bf08af30f946c7456b80b249722aac15123c915360d58ed6869f0d3c376454987a223b228dc36f25a5140e29a838f09823a52279c4cf239a4942175c4f305d514061048f270b2616ca27fc56b0de109263118299049242e2257c69d25f64b149a682851c31122e0b2852488fb048c1d0849e888b1eb41738f4d05b5076e10181da887f14c40b59092820b1a0c082442182361c7a20ac67f2359103e34492fc881711046b643efa4023ad21f3c44d28ed0efe2a1946c87771a2c75b43b9968230fa05dc31d01750df608f948a86f73afc1c1851110a637ec42843698d5212da195c6810d0632c2129c25d04a60c6c7b643278c3a347a184c05b1f2d082e105892d1fd50bc689c8378824f016c24b812685bb1e9486742c9892e04a2141c2df05c20a0c0ea42c7a23a430c0a18f8a858b438459a42c38d06392a15ec32f055a39a2148c693051719fc9eb427d8ace478a099d27b0266503c92d427585b61eb48ee42718c36078440e879d05e6168a12fd0df1c8d095e00585e4849307bc0f98623282d090633c82b1055e460c9844239818e166491f9268846f132c2a68b84846351bc8548638842b17bc3489364841f498443a87b110024be417d4131887e04c2100c17502f606b428f41ff83fe0804579420b813a24b485e823d218d080679281ff07122b8a0ffc5191e4907f60fe811b023e287a0feca5b02322f920fdc42f0aee0edc23e84d283ef0e3c8b3410d821a4d7a0e9c60920a20be20e8c6190c2a358a0dcc31d0c46402a0dbd1031f5d028605084db166502862a0848b0a8614a436e84bd0142356468b8d4d09ba29f40da81b71026205426c881d0eb21eac66f910124ca316c6b281b919324f747c741b9855a20ac7058587234a358a0dbc4bd0af902862a084930a861b9c25e80a11a8206e467d84dd14a606d426c8cab036e1adc429885b0eb2205c92885010a52063408c8bdc836f17d40db8d0c8373150420181b9080618542a08529097a26445f940a18142074426c84dd148d07460e884d9097a14a430a89911799074626c8caa8143150468084930a8614a437384bd014234140e886131a1a38540db8e030d62216c40b84dd126a294a0e8c4930a5212f40e88d0d0bea12f47b941d18a8233ec33f85290dce06dc4328b9d100e19343498e030a1630dc2c7816b105631e20dbc5f30b62163c68940a18cfe15046808529097a18540db80a1113e06d40dcc4dd14cd06de2a18b1e8143150468084930a521b9c25e81b7014217d42c385b1164d02860db85f30c2a19fc4788615011a028444f88471cea06cc0c0882f0af2181c2a4826d0c6220fc4738740836f185433f81b7084206e43268b9c8373185444f818120ad06de30a867f191d05f6273817c836313045ce41a582a647920cfc04f2501060e3658c3e82df06bc497415f8c2625c20a3cebd065e3d8417241398ca2479a09bc6eb251504d62ca83c70bc504ce02c804f02bd04c61b88efe820b14ec082411390f6445a082c11b1c95031e0188f5e818329ac6924005800a40b480d8231204d02fe374835481770a641aa40b78eca051a03dc2a30c2607843208213057a436a039c4dd1cdd01be30e93f280db1874052853d0481018631285b6807b19ac3368e5c8027084c6dc400b8cf219ac16e4009804a4bd2003c10902ed0016002918b046e4542002c23d04664532000c001058200f47e880050016448487a40019f92004c7958fcd0286001400580e3000200247ea826104ca001c7e98fd91fba3f941ec807b1e0e1c9420a8fca807b3f5c002826f1fb2098c1be4007800a09947ec82611fa6099c7f382631fa2394c41e4005800a004c00580071fbe3f3401e8fdd1f923cac0368fd100c21c946f792dd08a63ac42dd906110c1001e7e48013085a10ac00340619f9a01b47e88fc900263cac0a1800b000a)))) (q (q (ReplayFast.packedGroup 6 0x15ee00a85590a7e47ec23145058c32184c65344638d4a469a1f3d47317850e460d0852284fb12f413e8bf6870f159c8ea43858a720e3c281864b0c9a2cdc79642f7998e432c60e42ab98b210fa154c22d1eda09fc382424f8bf632fa114c61b0c262da20d8c4df107215ec3d5854723ea21fa00acadb15ba005419581b115be1c8c57341b18a721a6c26f8cbd18ca334422d8615080608a42a3850510061fc4127858d0362220c8758c1e849f333c35e87df05da22e2114c4df23f647546678c1f0363163415386991076093c41992a0802b0cac1148c9d193e116c6518c5d09be00548fd8547194e184c21f40159952116c2968ca312c6258426f8ca50b1217bc3488ca70c264e7c534886510c644fc0d882f700920e1c40387c305560aa431380150a1617443ec892484530e9c19587f30c0e0e1431991fb125e433418f8e79045233046568c1b0a720a9ca438f1f16c108a6004892f067a0cfc18f8633219a14bc1148cb512d6306415387190462490478f8b5f0c460c7407a85dd25920962114c52f23f6151c319845b045233742018505100a521c41788c68453116c1c7852f125e0cf48fd85470c66433426f948704522b9c201858b0a0a46544018213168e0a9c349883a870b0024303838512da32b46618cbf0bde1a4428183e719750e16303832b0a5e16fc65a8cb7196617bc3488385219a30641538605063e3c7ca438b5e870b32d42c5840312ca25a430c862710f24fe41c283911066207c4148eb90ba2174c0dd860108c600543ec83b7085e1c6e0b591128c0314bc26f87ed110516fe26f845b11c2337466c858b0c021c6c31385bf219a521c6128b6b054e46e4860471b8b16100c29784df11064fe42a3883323aa30941538699107518062c5845b071e137c8ef860110361a34353871b054e3092470c65d08b62384352860091c30e3c30c84df19ae162434892b50a060a9c664904f184519762f78ae48c0f0cac65e8cb10a5e33443038ccf0c6624bc866831f183e0a9ca438c8a8c0f100c30a845b19a6137c2c686910c0e189c8668c1f054e1974417860d0426521c5b246078806185429784df1106181c2a3883323aa20ec1538c1e918f43045b548798806311a3f9cc6518d6318462f838f0a721864634840310f2231c80747ed9076151c15391d518311c8e201852f071e116c96784bd1e7e1fcc3f6882f0ffe4fe45eb850485ef162c26f81b10e46189c17b815e8c03100c1c786010e06311a463c627118d23360b580a51fe5231e6b68c7a8363137c0d88d6d1941230e18e835c91732f1425e8985147d22ce348828a89bf1b1426f86c719bd224e1d292390941221665b93ed19a5063608d818c89bf1b2426f86c71981137e2b38e2b09bd19b6839865f0cda0cd4384831921ba1efc29f8f2f0a3d21fe8fd8c668a67159c89d44df8d961b1c63440258a82265200bc30b253d002600487111185002600b88e10012139c46140098012113c4614009919a00244878d291172231c34984c10a663e545ec401791862384459887f002e1364463811d09be224c466401790fe113c46684cf004a005a439c54724a901ae33d8872804704747a54017827601ac0118017110934a626e80249a4b185486b4d17828604f46bf4d138d16150c77a4d0586760b9267dc5411d1133a636494788a0718642814cab83ba4e1264dc81b104a4dcc3c887a500f532665748b250be22caa647c6910d262afa0d4c6790cde19d433d85e926de06a2645ccd11e3e2d92377c6ef0576195432d92e885d71a841754ba98d121b445d49262990b13c473e4c5b8d16501c248856a9893164c0e485b286930d248544231846251bc3024c47a3be3ab49fc4a1781f2285c61bc04d010902fe05f8646942f30dc07c83c902ba138c22b4769942e2a920c2c769030a061c0bf8ff2986f4dc400e92ff05ce1d9c2ef8c15a496191a5cbc04f172e4dc2608c62504b1303e04680931ffd303635684b7269619cc33d8be9a55242aa5cbc3f724ee07241f68b8fa69640d25c2c7c5093d0e5e23f8047072d11ce23a8472970705f4237933088e711cc01a4b4da066061c84841f380aa07ca569c6c50d96326a134c1550591086e0df826904350c5e0bb8316888311042094acda4124fea53ec099224529be86f86b094d70c6418748f191e24822533c1e10f3d296e9de8aae94a714f46514a1f88da12d2503c53b27a526ae4d5800093870f4c4e149ff8dde0aea4e3cabb1586130455b421583c208524e1c0af007e4d52204c409253a2492473c62511ce35ac8c1410182023e6c458849c938319bc33c85e4937f4f045d086171ac126de30d89b38c322a1a4d6c7d7123504460bd929f022200c406e83cb0975269e3408a6888a31ec440082fb0cb611424d0c1ad253d265608a807292e3119426e89708adf1a941b7856f079525c624d873112e2397a46fc4e702ba237c0178471021605f4a1849758cfe26ca4b8c36f284d259e232807309ba1cc43e2836f0935257e26c81288faf05ec08880310fad227e6948aa88faf1ab43eb929f01ba06b474081ab113e0f2a315c0190c55255e25e8e6f131924f62a5820e84a74c7c12949398abe474249bc2050c6e4fea0a2c1451e8524d693b816091cf239c2d849238486248c08c8bea925b00c400f812c923719e491e48df82ba237c0b048f1a84e) (q (ReplayFast.packedGroup 6 0x86c13787a910a621d41658511108a1bec0fc82ab1965086e1538323097a1a4c260821b0f52214c43a82cb0a22211437d81f9198e0aae2a382aa84371e741f34167958e059c10d82cd8a7a14ec64e421b854e0c8c25e86930cfe086c1668cad0a7e09bc3d4885310ea0b2c28888450df607e465985470c4e3bb4259426f84de4042166c67f09be0bdc137c6191939086e33f84df0992086c3ce90111112184c555421b854e0c8c349867f0f52214c43a82cd0596144437d862705f2521c3dc89b70db1059e658848b109a1ecc9218562815b13fc55986931c8e214c42887b10f4e141419182a71d76467439082cb109a36e40b2816702d609bc2a980ad030714ec29b8cae815b06fc10881f90866069c2a3869309be060c59f86190c26086c75087810f0e16ec9918407081a02b49bd8eb1027650922a9c7b11b72137c6588f690bfa3342137ce4710a61ec46dc884d02d6059415388510f4e1a4c19182cb1d7646742198721034e151c2ba85a304de14fc71d426f8d26137c1378183167e184c10d8553101e1e1a2d1c79d1962158e4448bc48a0b2acc27f8e4710a61e7462f8889177113fe00a8aea8893119c224448b82ca46245a944618dce191a1dec3231c8e214c3d88bc104be47b43a181dd077a2d8221fc61313050ef610887388047132401143218646476c9b988450a8e44240b2890a85ef05ac29882f685f7047c7a442f790c64dcc42642ab8c4e2b32137c53b0a6232b2127c2ad035a0ef417241b18d0240f200ac0150362085e26d92ce83632ba400a868b03620c6419a824f042e1a9c8ea90cd1be20c3475e4217836200545c28335125e093c1378ae312da137c33f88390f561444320821684df1a2c2a1866d0baa0aac4188177000e09ba155c33506321b342b1870906420d62127c2150361085e33f84df2786308210ac33512fd06c617d850505f619fc26f8961042e085416091d50986093c29b8863108e20e49b9873f248606c41558567178201ec66042aba3aa159c5b041b18582093c29b894d18c213fc0d8424f98c62d8c17b8bc3199216242f781e11936168a10ac21712c20bec33f801509be093c21f82150a6e218c9b98461054e0aac7418bc108ce1504555858b042639d417f83fb09150aae5b085410555118626f8c1b175a2d1c23385411ef5085665d8215183910fe26f8c6118162ee44ea846706f715049ec41b18cfe318c51784cf036a06c2127cff5002a06e43118c6117820dec12742ab89be2cd45b0846727b108563898214842f0bec33f84df158e0aac19d91d5219a24bc2a38627098605ac2988863108e10fc3ff93731042195c32d850905fe024c10b907b1556335c0f08e60842f195c4778b6916ce085c88985ef267e118402485a289870cec4bf42ab958e0bec33f84df055605ac29884c310c64dcc884831f125e404c320c4df178e3a0c5b34215854e2d8c5e181e1042a454c42744c389be2eb45338b46842b2d8c663821517850aae56382fb0cfe005434584df115614a40b584c30d2619044558299063a188c36682aa8c83137c32e828a89870a6418e867f09be2eb443193732796130a155c6a323f624bc155833d08b21d944b5456d96ca185c66842fb970631944b7867f002a137c5e28961198a0bec5b2853710c64dcc5348641197a119c27f854127b2307a27fc6a723aa0b9c27f856d0a464172320c16b0c823342534ccc50a6e28fc534899085f70a8c00a868b09be06e418e8299115632f4294816b10c64dcc9e582fa970b14145c1cca30c2a33425b5c53705150dee2c4869106f52d7e1c181151cf50dee33f837a96a705ac65e4b378d4a3892572c213276117262c585c8801b0cec86682e7001a0d6a40dc81b104e4ec253ec465107529a66699391198929762a185590b0928de298853d193d1c4e0b28712942b14dc60e49d58a6e318a4cac53118c125b629e8537194125ae832825892d33fd438b4967a12a0eaa4b2cc0b16a647b45dc4963839e482a4b0d12f002b0054487c3351f0a0c6438c90a90a460d62118c719046119b62ac866c921303cc05840098012316a476c00914f9239e0048c0c88e7002423948e180122fa246bc0091709231e0048b82917300245d448a38012259a2b5c0090ad51f1600487c490ff002447648798012239a42fc00911ad1afe00486be82670024099454d80121532120c00904810436004810c907700247c6482980122752118c0090461205600492f2900f0024767400d80120032402c0091211200e004941e8fe7002472144fb801213ea3f6c00924c51f0e00494748e47002462b4717801251ba31cc0090c711a66004902a8c0f0024a07460580124faa15ac0090569180600491828ba7002476b45d18012372a2e5c0091c0916fe00485ca8af7002438b452380124902070c00901c100d6004803488d3002423445218012475a231c6230bf50cae08f811b1429057e1c78a36802b00540af869b0d0e1b342368567227647ec19588150a4d0cae0d5817508ea228a13ec5590a422974291415f80122b1c00a832b09be09f44b58cb1193a32dc30c853d108e32d435285670e320a947b591fb0c4e0a74659846302be17bc37386eb0426483213ec0150a7615ec42f856723f6137c195850510721eac13e832b110a337464c8a6884fb137c2df827d25620a422dfd1f515c9) (ReplayFast.packedGroup 6 0x521c86682e706a619140978c811a9e0614345900b065202043768529038e095c25e812f026e0ca40408d4f0cfe20d443a868b01b61ab423282d7096e474417283e50a8e0a7c24f81152256090c5554257963e133c4fe424391ee2aa20e3c67f262a2c7c9c989fc830b4fbc0c293150485061606085ef12f227d205fc12f017e0a5401082db041200740198804826f16f432e85bd15c504be010812f05ce071c0c28455089a10340708339026e0d5a0e3c2e70d5610820c2d0cb025e0b9c33f8c81030a071c31386430e52213c3d48fa506b61a3c18f8d4f27de49ca0e3d4871a9e04bc1738257066e0ce40e386ab0bc619dc8658021136e1ea418f83691d0110de0ae8161009a4dc21b4c5470891071e01081c7086e191c374860484af521c0c290cb0d56320409782e704ae0da43d4945b05be178c14f8a1702b20454228873f0d1e30fc883853b0aa51146347873f220e1e1a1b4c2e70d5623ba0c2d0cb190204bc173867f00420da418f89b70f521a3c0c286270df63e9441d8874830b0da419c812f05ce00840c2852311960d72224c80f10dd0da609782e7030a0da4321835a86d30b9c0108257040625843d988a28493115c07d835a830b04bc21c8e5e825f061409782491d7a113c22a844d08a221ec39685a3025109261248129030909268658c81025e06142278455089a1ea4228868f018e092425e859c825f0da40c28129025e258499e42499a9e031c5178413036f119c2a081b6825f06140948465109e09240c290cb0d5604bc3ff84bd08924e2a3ffc185018e4f8c09790cb109e1ea43478d4f19021ffc51784950a491ffe4278d4f219632043ff8184908b18d498c47ff945e04bc224c54108911e060108523228e03820c2c18506d3299c089421b90f60b920c2c369219600846408185089e115422687a908a2086c2af85cb0a460cdc422421b9a9e113c33f87810b0a086c294853f10c61c4c5218a03104e2b1c5718adf21822b6a3c0cd4f089e12f410d44518042521c31b80e1067225fa10dc7ff26290816a438627043646720c2d0cb19020da40c287a90e7e09243478d4f1175061610290cb0d5632041b4867f078a1e040f78d4f109e11449a584b90d2e178c2a381ad0c4e378c0c2896b106a130443a9327161122ee9f78c3e909f00844db844b0042253429188458c6e30523c0c021136e25fa102c36921961abc33f8021097a13dc1f583f7089626dc1f88205129a114434b8d0126d2521404091590f02151c4bf8d4f10ba325458f41859bc606123c0d48504061aac01084bb109e1e0433285e311c2190c42281ef1bc6017a228c46d0ad23a02102c2050c6e44f20c2cd4f0d2e22ec0f784510b3e0612121cb09163e090c72248bba44a4c545848d45192622ec5ff448f819203342b944519a021144326848e88a34c54228448f8d1e3e7458443699d160da4247824994d20a6418e8623003a092407a9412891f123c73d848f19f6353c86583690f521a3c36284bd022628ba4eac31d0491123e1b490cb0f5243bc2478e8b0872151c010933d0ae6148c23385411d3212f44388d2b063e14947368358891f3a2c2474113855a0cbc089448f86d2432c355933d146e2754737848f271529a614c9487063a188c0f9945514cf0cbc4bf49d586d2371c34584bd0926275414c94870c46211471c9454946f34ac38e4a2f987e28dc2fa8aa713ea38dc56849d59a9e432c3d4880f26290da61b4899588ca26521b4c3f107ca11941b4411382263af24dbc339066e2532228cb1f13fa2c9c2288aae932b136424f449d8d1619f436e849c93071a2c36784670cf925be7d586fe92d71da40c249658d1611a440142578d56095a4b0c46509b24362477d45b0bc60fb4477494d889624f622980e091df0fac0b048458c462112465c6e90c8d21766a79314909f19ec25d484d863a096a422c31d03e520ee6a78835101f31542fa896c8fff0b342fa87fb95e614e458047f78a522e1443147b38042118499e91ee83e709540f98258895b19dc25685e28f532bac2fa8b268f0f2cf455547818cee176425d459d8e2a16723a1c5df06d11cfe46587138bea131458047098d1e17f6295854b17b1168e38a84d70b3b0eac9ad45638ad612822a9cbbf0bea2f8a282cbcd0bea2ffa228c53708a113fe0d780e0891714f49db445ba3aa111c8664451823226442ce939688430ab419782de881b0cdc102835b0d5609e413d8256880f080c61c43ef89822c021f3c6c50d8e358a1dec33901c10be630388e085ef0f1439842c588de20ea15ac4c908410aae15a860a841f0c8ca35854b02d6114443a41f98a5a116c3fb88dc815b19fc26f8ab309fe02b40fc84bd041e2b1c15582c503720c8474c879b022a438417b88630a6e1fea17bc61b16690b1656f83230cfe137c49e82f70c323282155c323097a331449e8cbd178a0c8474c879b1a65083e55984ff015a07e42a18ac70556083c41f8a36841f12f433f84df041e06e41908e990f36218c08a861b0589083e56f8323041d0aae19182ab0597150c41f42ab997a083e107854702cd07e6723885310a21ec40fc832322120c840b583bd16a507e60fc8c6484df51ac10dc31f12fd07e60fc81b912c907e64ca885d18d1060e26b935a82cf119426b83ee815b13fc55980ad158e059c8d48183054e0c8c25e86930cfe))) (q (ReplayFast.packedGroup 6 0xa64a438637263e386412c872d03b2041c3f6469786ea1fb22fdc1ab1061153e241858f205e49ec2a7420f96622c6c56a820f16210b7e16f8254891b01dc5594483891a00542fa8483098a132c9fa8d2288c700842314483891a00542fa8077004217ec31993f50c220a9434b93a71dce30ec6298c4b185e120c621448d8f52123440686c500ee24e43898cb10f662f1249ccc1f098a30ea406c6c500ee17d454e8ab315ba1ece5c2870785421cd2246c2050919158e03b8abc8aa713442628a58891b1ea434786c5091a17d417c8aa716022c8c54782a10c2e1cd2246ca9d05f22b8c56e8a8515ce4f3474142f980ee2acc2fa8abc848305541ab40f381e6215a11dcf61127102fe2a992c480ef02fc12086cd0d4e01dc232868900421884a2f823b039e123434483a50b5a0be2246c0bf04821b3403b823b0d4e158c19d848c84771b34353856319ca19e42c9823a8ac7119434480210b1e173ca06856280ef2034120833b00ed123612086a7017e18843d985b080ef090456686a70e0e159c1da80770d2e123454e423b84764774866407780ee203612080210c770d2438c83471279175e238886e80ef2b3412086cd017e0084310807728be18ec1d286071ca2164c2eb463b817e2b34310807708ca090435386cd0d123b3498481cf0cf2175e355823b8d4e341203bc241209e2b34120823b0ade466438c834900420d1c07080e3017e188435792b11a360dcc75592311d0218ec672945d0cf200dc02d80510bae13dc401811d213e3d4484c83d900ed18ee12083470e320d2435386cd017e1a24010805d03da201c18e840f0ba20ab440687651ff508ee05f8241159a1c649848591079619dc8cc86a70c76157499788030476484231dc0bf159a4c242c885930cf219dc35785d709ee21ba2ebc2e728610d1e1a3863b251d158e2b1839d0bad158e2c792070b6242c42b14acd804209043e180be8cc3159c3304a6986ae15ec2c247ff80661ffa35fc6250d7d28de3638b3092cb2cb45948af5161e2c646848b028fff00c400f927b0c4a1ffa49cc20904ee095249bc6911749097e5e98c3104be31c22b1c689004216c436d86e70ac51bd626e86f48baf163c1d289648483090422780bf0482175c31089371271285e3e28fa29053006c1d28a17105128be66b861716cd285ea2f8689004216c433b86710cd6158a49cd45f08ca135c4374937889a1154010858f126e038423284d71271280e36388351efe185c54342539ad6094c2dc42cd8cfe17cc5488ee915e908ee16685f3047522ee4b780808baf02fc12085d70d5a188422683731176160474083cb23fa398a2ebc58f126e1ab44228621004211541b9854f01c20f1c2eb49b7a25a13642a08a03096925e60d785728fff008430087f30b611aae10491dd1ca9092631080210b72513c30042418d5a1aac05f8249004209043108a170ffe35ac4bc89b705c91ffe05f82490d56285c356927b004226dc3ff4a178c4216e443085b2940706bc9c543c389ce0f0a4bccf171ec2477479380cb11960b7a4b5c34105b51aae05f82490c42112c2298781067225fc310919f074640bc35581ed189245e247bcb7309822dba477c615155522ee31083730e8612dc984836f0a9f1884984854f0b6521be8e8942720712176265865c8e7f4924051448d8be6197455493f116050b7e6d782588493092439f82df091a02fc4018743017e18844078e310042517c98483a5109f181c72846058d5a119424e448d85be02fc310873f101e092440186af131a04a47b142df817e188439f82490c0a1abc25e84f728be1ab416f848d109e1ffe01087b32612017430387ff05c91ece31086790f65213e18f83510fde4672246c6210d1216e42d984930ce23244a2142df8d5a02fc3108fa505be4d8c246473f849202fc31082e71f4a1cfa41dd45f004216c433b859311ad20a601085b90b660e943f9448d8d1216e42d9848d0ce219e433582828e7f0b9c39f85bd8cf216f2407c19f1f7e16e2401c9eb0be627da3ffc62118924774a4381ec8f67164c17291dd1e4e191a2ded3630b650b7e17085bd05bd1e1e2c987c48e871644478473fa862312462046ff84ee0b5a32ec5f316311816a258aea8b7b3124a1742d98cf250c2124c6af017e3854817805d0b1e1aac31086890042211412482d928be11944018ff90672148c3c080f901ea1bfa16cc3a906e613dc39687430269092670a902f00ba1aac310802105ce20a41018b970492517c7f78034849340bc17386ab0042385402e88290b1e2114310868907520dcc1e38e81267a09242b982d90bc1167630a84031701154e5cb83f888a318643098d0e889348fca06440d8c3222321b4c4730a4d09d629f86ec8487185461f41f18bde12042608b02825f00cc00f81f0817f04bc05f832f1d7a3d8415682e2838f0ab419782e2817f02fc097844f026d06160c28b26817f008405f812f048502fe0978137017e09d44bf81c684eb008431d83491299071e0978275038e2c9c57989f5162e133c29a885c838f17bc2408185081a071c83b89f684eb00841b489b7017e04bc13a440d8bde186c548427585ce09d21b4c12f026d0d6e23284ba84af33542f98d5e817f02fc0978021048726dc09b41c78bde14f457a41858bde2cb205fc12f026e112c01080bf0a46305205fcc15017e) (q (ReplayFast.packedGroup 6 0x19fc9298853106a4fbc5a08b6f27e22dca240c481162d120e32193750bc511ee29d853d19dd11ae354856909ce287a234c53d0a6e2bc222cce010f4a19fc23588f70db10dee2788eb280f700244e8807a859b14ec29e8c2885571aa48bc42438c2e2bda03dc07b048614f45434243848620c415582cd0a7a2a7a166c6930a521b540f085c908f64eea155c53d15ed090e03b853d156901ee6a7807b04be002433f824314fe20e415092430e6a438c544837b13c9097e03b8a8080f701ec12f80090cfe090c41c82ab24862a9c87189f4855719fc41a8e8310a6279c88082aa84bf097c03d8009059a0dee232817c859b00241668b2315562bdc58282a1023e0e3c4ff42cd8cfe1b1c41c9243059a2a847418b00859b0b344448aa6859b13049df82ab889e2a9212fc07b1dce090e36586c704ae2b5419a892e80f70024114807700da097c54c899113d101b6363867f0db21ee43c88839103e490c03b84bd0556090c3638a99157a2ad40f0858b00f601b415c85a7057e2ac4108829f0706045418c9221061e127c75985fa855701dc54c93bf1579097e363867f10721fc40f7807704be090c2788de315322af455a81e1014a406212fc07715322af455a838f06f9095e3628a36848701dc55b422980ee2b02037cc230c2e2d1a004c009113e090c004806f09062b6c57386150a7a123426f867f185a20e425e92431c0207743a190ae80df01bc29e824315b501be03782ab04ae150c1148243060e137c33f883927b2490c33b8ecb1c01095e121896d04520c1c03784df001219fc6168839097a490c70081dd0e863392114c243091901be03785ef0486137c155800900ee19fc00a822919a2307c12b82a114a6328c8ab859d08b20dec65e406f8486137c155800900ee19fc6108cd716ce28bc150825f0c42329429e82cd097a44ac08a81191d32290465f883b08060e0c03742cd84860024652853d00ee308451784df1859097e5b38c2109be333c12f85290b91090e004889f0be60aac004807700420b3431182430a86120c6b5945f105211a45948abf15ea285c36386930c2a14f440184d1187d090e004885d0be601dc32e8b29157e2bd429b86c70d26090a166c00909160f6c2f98b290d8e0b32245c0090d2e1a4c2f9800916522a4457a86c70c2e122a37bc67f24a6280c42946978be601dc55f42ab80121a5c15591988d2f002444f42ab8556137c2468ae705421cd4320c61515b517d610c82de8adb14ec08f81de8a0b1c5ca164483801204da155c009113e00248cc800900ee17cc26291c5157d097e6108641199d004e3458eea8013008403b84830012004c3128d6b0b1e42bca2f8de108d2141412f86d10555141634586af0a86285c90e82ef033e02d212fc0090026163c31290af063a0a64102c6f7015b158ca09401380120814241868b00ee1abc05680130a523baa009c0770906081400480130d26081400a800900ee1abc3118483015a0c6c36883bb09be1a2c33f94871dd6189c4068b850fee25fc0ee86d923b60c7c3d286fb1c021412009c0150d5e188c056831b0da20eec26f867f183e308c50a8c1d184e184c43191db0372521c60d86272011002612f8483205e188434580770026150c00442f9836e3a62009c02104be1f0c1028483060e40bc0ee8e15074a0e0c310945f00ee19fc4b6801305f10c1e1838b5d0c2a2da2183c6170c3a329a009c58f09be19fc43186d926e61e947008aab166a2f3400986a908ca22e45dc42f989be2d1c7748c1684bf081417c825f0a7a2b6a12fc4df15c62a147418a9c845308a42b64205890601dc357802104be188c1838543040a35aca2f882908d2285c231c2ef1f49081612f83070bea120c2a1862308c61a2c01081b90532521c90e863508aa0ca43c080810b7e4b540d58585077e4a6c2a884bd040a35122b1c0f504b10c1e2b1825f0c4635ac70a8021063a0a64a438637263e09644bf81d9060e1a5a41fc68b14f91ea68d883d91f6117f63e280728ac7097c24181b908c617d42b18b170f522c3434984cb0bf92036a4386350bba03d422b47b389ba0bba12fc48304be150c4068621205e1a2c03b8009a40650f400447138426029481146758a7a14c4615454f95f62c548628a9680131a2c3108543240638541d2945f205e00843e1858f0d523a2c0b3883f165a211400493cf0abe18dc33a8f7d1ff1097e4068e15070619fc3d9825f09a2132c5048a4b127229b212fc80d090638541d2862128be163c0108b0f101a00843e1825f205e077403b871284bf120c01087c300ee163c99e902f03ba38541d2862128be1aa459688450c6e3ef444e834b1e26182c12f829f0a9d227623285410a3e14944c1856911391ece4068e150706120c01087c31632320456684cb15e21ecc5464b2da05e18842c793fb189207b258cce15074a1884a2f858f00422c3a566cacd10192c3e36892cd0c152b36241902f1c2a18842c786a908ca1374566936309392b36310945f0042002493b87ce94b314c4679480d8bea20341ed867f127b2a3c5918af312731b1c774480d8bea20345478b23154e1b1c30b8c2d106314f4579480d8bea158a3d9c67f1dd11c4e562846b155d1a5e368902f1c2a01742c786890d521a5a2a7d3151c8e446c5a04483890640bc70a805d004218842c7868900ee1aa42a78d6b063a) (ReplayFast.packedGroup 6 0x271e1108a5316de3cfc5b88615172115a65be8f72899315a465c84c9148d26ce35582e49183217450644838a9613ca190c483138e1fec19082188f231a3c36292cb0516214c4608b3f136517ae3c891ab0bd52306547861d15e503060608f72800b0264002461f8c3e2302002c021012a0012060c8b30181252663b840319110016002894896532574200825896431a9c1724b1993363dca587ca650806294257ac4dd1cf52b564fa84f3162d10660e784188a072b2c56785031591252e708894a8cbb05ac32e463d8d9a075c1544293867a18f213fc62301960a4c13f82de959b14f42988cf8957f03ec22b479f96262c1c3cf8ad6956f03740ba4a5396de187430b8f3f19ed22165298884934b1a044d249b193620f647984ab19b8e0dd42cc446b86ce4a8c382410d821a12d2110c67f173a1ac4110853b08d6214a53ec9ab20e929de2ae84e31ab526b6375940d279226b2536cbe70a5a14e467a4a418c962902535c53b0a622dfa50fc6190db1082e105813f1e650c161828a1f1ea92986a2488ca947f1154778415f9472057c51f46f98d8a1be252ccdd504a9294e5298a591a5d12ce27185570965297663c80a516b529661c4838d1a15294e1c5838d19d929360608a769497464c8d18233206d09d6367827494831a049d242498d8a092251ec53b1bb528ee2648a7086f30de425b4a3781920d2a0d4c3c7035128d651d8a470a9628f2517c1990ef127fe2af855b0a4522de4ff8b2e914b0dbc90d4305916e05240a1904c83873ee40e188a5060928b64d88f3107a63d5c0008a2d03024152162d14f058a00d2516d06907a641aa515c49b0dce16da514ca2913f6132c4f94a2989a2133458e4a1f9f063d9250bc6210b2616da50acadb15d2261c5754a098a7a2cfa501ca03236d281614a8351044e29aa500ca2b14522804516861720950c160e1830494074ccc7d94189831244ca4ffcaf908062c4a13ec53f04f9037e06f936c909f1fcc427446b9efe11aa2f7c53d0bdd274629e853116e1271e29e8c72938300c40ba49918a7614c45ef45258a7614c468e437188ce220c1b88524930714c4585496d8d9620e24b4cda112e9259608a871e927b184c30a8c2e92731b2c148490ba02e097217dc69305f5096e04c809504b522e680b8f8a913f185c7b948898c4643e23cfc16b1bf917ae30a8b5486371bac37485ea85670c6c15943158d8e1e7a159c2b30446488418a80069107119ca11890a90eb3a64759811507063d9a42ec6170c2a281217dc2a105f5211602c8fa090772bdc6748b109053163c305481f8c2a2a1a406c5371ee5200e1e98fb28fef14d414847eda1463f140a491428f73029410990268f3f185c68f4791a3562d5a3c0c2e720b91d0e2c7874286831a147bf424f8682093a256c6a909591cd619a8968870b13041c24137826e326209cc6490271005e0d580168e47023c607470b8dbe1b6c12e81c504b50c3634293c286170c2c18646fb80c64c0237bc6d10fd907de30c81f6868b036c1a24697863a1c2a280c2770a0104e636981388cdf03bc82346678a5e220a32ec52f222917ee34292708beb1b2c3cf45f3a26a1c8a2f7c53117a1178e31183ba875f0dd402d83ae8b930e341c58a488b3b19f41ba849128e115a626284d114c104c60409229026212ea290cc811ee50ad600486cb0c92194c3638c7f056a28d2278cc8114ba23ca246c53d1a19122e15592152375120e29e8a588903045467d446b8a62338a22cc53b0a7a2f3a110c53b27a1086629e8c2e80db14f45264009844201b4004802108a6112c14c94870622086438b897e84bf0e7c76642298cf619bc93a89c0844308840048453045201b4311947f063a0a64a438459003a4b9c4ea422180da002403b846b0636114c311802105be088412f894c88d71aa41e2848288b33db40f9425f878a097a114c00908a608a4225800887df417c6a84311863a188c16f4229804208c403680770d5e08a4231425f84be06a633381a884bf1aa418883150446148425d422980da0c7400486230532521c22785f509ce1e0423590d90a8a199433986ec80db0024036802103e3114c11841858d961b1c56a407b887a34ac1fc406d80da113c004406d83e200240c28229097a01b403d8c3509190616036807b030901b60f8807b00120fbc25e806d045303641cf8e7d0b26212c766406d897a19fc234806d04be0e0c11485ef1279097e33f86c51d6608a42f78b2315e6167458642298d8a2aa45908e83152101b66a7822900da097a1f7c07b08d201dc408848084931b1c69c84c11ab1083e69a84c11aad07c624583ef0916083c18c86d100f600240f88621076214a42a2824903ba4d8c47b86c500ee1abc33f883510c621d441384f11d82271c22c8aaa89e313c422c856884933394a2782490cf205cc683456997ea2f92278cc4d098230f2245c07b09164fbc246c07710221bdc598448b80ee01ec40893ef09034c5437b8af70c3a2a4a107c48b041e0fbe58f84c11611083e03b807b091607c425e88f727de320433f83ef106a21d410743ef8012112c3108c810cfe008423683ef0a46191c31392372412480498443ef8ad212349049308841f4fbc35789c7041e25943148ef906462a6c56593f1159d07c60f883ef0901122e03d848a891b11b42b4920089174fbc64080771022))))) (q (q (q (ReplayFast.packedGroup 6 0x1074458851323a1079e0f3821a83cb010400b8ebd224e076e68d8a16808340bc0204061855e076a020c01700820184312831d04ba1a5c98f8a1680c3189418e825d03ca19ac98f806080831a2400b804105aa0b3411a836d166a17dc1ae86eb018e0be435684651bc60bec45485b485f71f5c093895085f31ab423288a9113908d616a8041002e08d400b872900820bec4b8854105f10bee2a18970846b0cec11a897085f3119426e86ad27150b5e156832f141a0b9216ac01700821884166835506da0b54366834706761a9c17d86eb05f223cc00b80090d12119416b82e50cf216d4449839d0c0e25ec58c42fb86760d6216ac355002e0b9c1b682cd00820b541a682f900120bec3758c81002e031c22c831b022a1adc429879d03ce3dcc5e988dd18e10bee17d868f126d116636f8689024e0e944d68a4719c9031e23280c71cdd0be6375862108ce0be438e8201095200bc15889b285ab0d6400b835500820b3419c82d5063e188480582e70d1211949c584590b6a19c42c886ed014221c42a3870d1d0111667df84930bee0ec21b6c31923910d5600b82e701d2010217dcc8113a2086c14542cd886a511a10dcb410bd638dc46041e78c2e187457b40e99d16119426b80c7818e21ba02fc32f2865010600b821b0082513c34b4041802e086c020944f286219e467240418c421abc02f801705ce13dca27822b008246042dc4041825200242cd902511fa000483e9087211601040de826101d20a3c3cb87950ede4d440f38f4527ed086e35681c703cb3af4111862506320cbc156823b05c9071e3568ebd065e0ab410d405f8c420b3400b85b70cf2164c0e3805f063a50da02fc689002e0b342db86790cd619c433b828303ca0b3400b85b70cf2071c173812900be19ac48d929f0abe044202fc1e5059a005c2db8679038e413c09485b70b22164c0048de308aa022402f803506da266c825890283cb079400b41c786320cbc1aa8319141a071a166c4551bd217740fec01703ca236c9188de303fa0af40bd895083fb005c82781e5070600241738d01059a11ec0fe86910d62214c3d7941a83fb07f469a86cb18050b3634791a110a61ebc4e341e58d5a14fc2ab91a68313223454f406f854e0bfa00bc18903ca40bc00b806f1e1e0024359885315da0d0458241e580de40bc00b86210d121abc5f28bcf03ca0c742ee875d177e2f2c13a8bdf1556090c30a840312e62faa0f2c01700de2f3c22c902f1e1e002459c861d168d06260c4873904220c74004902f002e01bc78786b110a64a943108689160a2bb43638615101a2c0c57f858d04ea18342018afc83130794817801700de3c3c576853d00122bb435888530cfe06241668aff062a2c12166c341170d062600486b110a62dbc3d5867f0311079600b806f08b22f3c5558615091101be00b800903ca0b3417d8709098a01bc2ee875d09be1c840d9475d88a637a47664721982e1854611406f8e121304262801703ca0b3400486af00de10543908453089e250c11882908e432fdc1218c2680df01bc2278b728e130bec00b81e5059a4ee2369c11f0d97476499086b085f7079417d84c509822eb42278bb285f707945d78aab0c2a005c166848883cb079417d8aab0c2a2a7a259c0091ee51226004875c85f70794004801705f6122422c875c8913130455242fb802e079422c86930c42002434482fb0d62214c3d7844f153e2a741c48489151e046c367853f043e279c90e86c309650bee262844f15390a4620a8b1e84870ed438c84550e69079600482fa8367047c4ba41899072404436391871a7219b463f401784be005a022c0f704b9005e0048017031240bc64786b310a6045c26580450521045e56d834115cd01168178c8f00121acc00b88530f3a090c2ee90e1022a011487189ed263e2bd2022c243002e0624004902f191e1acc429879d022e438c70090e1008a0a8442d881710a21e9c117859b199606cc4bf831f17c21c840dd81e51a921daa0c4c18900122aec57886930d66214c1a08b1a802f062423482430d121dc45528a990d262f642a38739037225fc55180170e122abc3df84650d4a18f2121c18904860024310902f191e11a433f86b310a61b2c26584df16a51b2e5b98b5b1069090e5aa8009205e323c358885304862a1c1a08a92848700248178c8f0d62214c5aa824305232ad41a08ac0848706245aa8009205e323c358885304861e7487081150fc6188423482910d921b2c36386d3070626bc5778b5715912d6e36586c916162b3c5abc31920152d56004818917a62d043aec67f0d6e214c3ae8834903f132c18346d399f62c42121c67f16e6090c40f8a9284871b4c193824296a72b84542832715b52d1e145875d8d8e2aaa148cf7305222aec2658ab289e30c9c54f41898a86062418e8625081e19c42d94189a05e188434485432406062427783bf0872511c17c84f11fea00247458115024604843f985b5070644bc4088b4716a6497c57d8b150eba2a5a5a9c5eb0ce92d1e5a085ef082a2ef45ee8b4517e61d760b5875c8313002435782ef030646040c49032967b189412e46758d66214c3ce867505152cd67df91e506360d72596c383135d1bde35486f6951f3cfc1be8aa28ceb19d487085ee94a714f46e64a3b898228ea116ca5910ae032c1164a47800a1fca506cf612499) (q (ReplayFast.packedGroup 6 0x17240af426f92ea192432a8f4884a715041b8424f8a82220a124c0310bad01862cb806083ef1b3c91480810d9a110c4bc86dd094e1b7c1a88a69004200647dd874883b311944db41d190fe38520d9c62504a5061614c8310824f27049f1406d8dfe0b92009c0090025008e26286d28027004c01185dd210203d41184023802600140368023024e432c6a781b308d206140e890ed061a2a420e8c8b3155106ce86591d5219a1a9c18c8ffd1d7a37c412781470c720c2c89281770dc61982093c013209e008e011806d0026001448781b31a9e11a409341b380260014011890f17a6353c54d89391531049e8768a8312722a02036c013000a008c03691d50a8e0cec8658ad5088a1e02036c00500463154009890f1a9e2b4449c8abc8047090c009c0090026008c0938005186a2c9c57d8257163e2cc40ec81d1101a269c4ba84cf0706045457a89fc802706cc011812700da07dc0098c8115f6186412440138a86004a124c53d12d107de0d98023024e076623d8afb16122cc408f8a2503ee0b7441241b38046049c0028d0d03a20f9c246896907ce06cc698402380464b2c42987b1024e01b400286af0e7208440ec8fa505de299c15e826f0372092430c82b484df0b5413742bd857a06e496588530f621e7416688dd1c420464a0142cd946632342418c8283b3008c0ec824988d210520ecc24903b201b439c821100464b2c42987b1024e186413781b9056b2b249bb8aee84df4b2c429879d0d1e2bb4a3985028493076403687390422008c96588530f62049c0028c55082a09240dc826f18e64ddc679426f8c2a2c8a0ecc06d00461a3c362812703b21a2c775852904de0a2c309861915ed09be0368127004602ec0ec868b1dd614a40dc92cb10a2476c34786c5051600141f78af30c2a314c1378d4283b31a3c36293ef056a0a2c30981d8856b4fbc34786c5000a092414540bb85ce0cbc05d424987de21542e68bc880474b2c429879d024e01b418e86230bba2e5412482b5059a008c1dd81b908be2b240b58aee80471a3c16b8aed00462b2216bca3128e62922166c2cd00da049c96587ab10a619fc30c82d503720d0441d42d58c324f7c20a42cd80da049c2ee8249056a2e54311831d000a0af41dd81b908be2b440b58b0c857b1fec912925f1466484463e42b58d5e3e9453382ee849317745ca892126b9049e0938aae8313032c0c441d996362bdc1c28b04831328dc1ac4127801201b40938aab2596216418e862305321fbc21f4127801200145ea88ef130d01b603681270312076403b90ed152d08b609c8a41051507665578189824e01b40c480770f0a2a1c30c8986831301b40938a7f00ee2a7c96588530d8a2822093c005164e01b400280770d1e1b146a78831051501b6004806d000a19fc0938d4f04921b14965885303121b145468a870fee2a02093c22d049101b6002812700da0922093c1270492353c34792cb03b20ad44298851070620743c88e8b064204542d086590a7a3d2454f4127857a2c2454b8b2715f62b14557838f024e43a42d442bda7be1e4215ac5430d1e1b142778eb30946045433a41d9877e21cc0ec41898f0a06245524249952e2c9c8768aae845b2c5c57985350f21079e0528bdc80db353c96588530f3a1b1403681e704e2282454f41e793ca29fc8718a8083b3150c34581d880db4b2c429879d082a086403690e31801076618c92030c8a0d62093ca97164e3e9c557411381f2504a074c0530459030626e81e6802f119426e88d68017150c4b880e8800b010412f80c1001600141a88017065e0cdc02080090c421d7414c81d90599030600b800b008200141a888de800b005c0058041066e0ce4002894c8017010412f902f057a010400b80c1070e151436686890c42114c118800b19220012060c2bd02260b5412493ef008200243ae85dd11ee0302089c2bd27de005c16b81270b1e4d34857861102260ad42594127802e049c353862119ca513c33c89b2824f0b5c15e93ef0082005c0048ce50eba513c00586790bba049c502836c85af0b5c273804085af0af49f7800905aa4d3478e86111ee50b5600b82e700171884672944f0d56002a166c12922aa23f484842bd889e0102157c2e711bd086e265821a846b11941ce886e8437134453841fd874a0e7442741e788ca397c39894270e860e74515416386720d5a020c041097a05663a18ce4818f207c5b9408990f60b8a020d02f00820a6402080170c42022419d86a719ca1404a41408982c6010414e80890c42056400b80090d12086c70981270a5202d41a780c6824f079c29040c78012058c020801702b2086c709868903fa0d5c1d2839d0dbe1bac0638127046a26b430f884e846b225c40241e796fa1a3c0f3421b8c421a241a8835320162e8c68080810dda14a410d82350d1e15a211ac1e71739086e1a986ad05ad079617382bc82c7005c020815905ce188410d82e7053a121c4b884930932058a0acc041053207940ac80170c42086ea2782d90b6d07f61ab86e90b7107960ac80170b6a19ac02083510ce21a2433b86ff2905056635781fd0082346c11a815909ee236c0f28621052a3efc10487cf1212005c34482af04360d3a157c2db002d056611a88db00820a742438158846b07f446d81e50082005c35782e71f7e13dc3e78353002e24241d8821b8a8a) (ReplayFast.packedGroup 6 0x1c7425c81a522f6137438c8a34832f042c05b916f079a45ac1b1847700f6248480e804308360e4c3e387cd25821cbc492874122da0fb47c540b7801e10d422b80b709b245c205bc00f086a115c0858477097a3acc77f922900620d7c490901d22da0f3403d911d03f602dc8b9410b9a56065c1f98f8b001e15e48b6849722e2016c8b7807b0216360480e4197801e15e48b6849722e2016c03d933d1ae220548b78d81203a042c0428f8a82d3366c87d410b87ae03f61b28429260a1d02072c64322c901ee03d911c81c7135c09440a7a0520b8a03dc13b001e01ec7c590c3027a325c83f407b80e20b1a007c0f501f240747c5865901ca03e47c5911d01ea407400783cd007245c40c3907f00f6029c05ed16b07be45d2053c49706de51c203dcf8b22da0f648ba403987c245d2007d11d01ea4074306800f01f2029c03d8038816f060444c90fa814f1c9c39980f91f1603d480e80fb22ca45bc0b4916d00720f948b5841b10ce3dc4053822f0466166c8a2884522c100e600780f9016d00462bb9172801f447430f80fd001e45bc0088432801f03ec8b280f5203a447407c8f8b017a45dc32c861f030e41fc07e83eb21861c9c3b687251bde00e406680c51d363a741bb8eb1243612941ff937b021627ac007856b09ba138c7c4914515ba2b84574823d0b9a078a008d11d01c603ec8b280f5203a03e47c5818720fe1c9403180c900220994130916922c2060487d81091e0903f68b687251bde196405e9177032e10a4111916f2186366c9bd90fb01fa22620cbc72525820edc492835f088245ba05ec0f91f1603d480e803901c6175c255917b017a0b1c03a40bd895645b421880bd22e603ec8b2826701f23e2c03180f5203a023488e80e30e4a10b440c819721f512ae31a9171017a10ce2539172817b03d480e911d0c1a44740ce80f5203a023407c8f8b0866038c07d916504ce18d48b885d722d6018c72d937f0c8a45ec32c84b3018a3a6c74e805921861294255887d039e03f401a837722de02f4117927a8cb303e416346459f160b1c3a046358bae45ac07d916504ce03e47c5806301ea407401c808d223a038c1ee821d0e4a18d48b98433033a206231ac0f901ea407488e85d722d63e2c01c83dd043a10b40c090fa885b1c9407d916504ce03e47c5806301ea4074046911d01c618d4218842d22da295c8b746358c3e2062259c08d1f16018c40c879322ca12cc8a245d7a23a175c30fc1992185175e2eb916d086203ec8b2826701f23e2c07a901d0072023407182c70df518360c3907e8baf03ec8b2826701f23e2c07a901d0072023488e80e30bae129c8b982c70866067437d45d781f6459413380f91f1603d480e8039011a44748b8814f2186175c2168d2b22dd175e0cc80e30df517267078e0d0dd90d9e1b38a608b6b0d1c070432b865628e408c8bbe8b532a8408c89ee8b4302044b79405016915a6517877c8aa31a0c3774521a8a21bb227fc335290e10eca1643ef8a6e046487181b507dd0e1691282bd048d0db621c84fe864706d4768420b84160db453e42f5812235e212cc3851685081e0f789df1d210716004886c82f3004c45b402d803e00c401680330da21b3c043937102f2081c3c18067038a02043e08fab251250cca1d80930f323edc3bb927b045e4d842df87d3261e4d9c2159298838b007c018803307f61a6440587bd07a21d220bcc01f26e202d43688ac7003e4dc40198521040e1e0c36786710cd209641a881c51f5605b43a7878d2452202c17a85e90b8e0a640bc821316cd096600f93710dbe1b3c36686db0da200c401680330c8e3db43c68ab315ce2bac56f821306462a143a78259251250ec2df93370aa1081e36d895328c2081a290c01f26e21d220d4c02d03520b12145c6d90f120a2a28ec4a7095d144e3ce87af0a25074e19181d28a270aec32d89848a0f01dc3c2450380121052280c1eb03d200d2036c66b0cf201b4a2d44ef9716029467741e783ce2d12275d3090b224f8a034c069012610a49a244b381de4d22254c6350bd9109603b822c831b34f468e8a63036a0632126c0090d1e0a2a04ec619071e09340ee94870e7217743138211013a4ec43f08424891b07846be44898d0a2de20a6d3ff02970774009414580121aca05bc161016e27aa0a0cf63029a05140a0814b1eb105160a681451e8d121e93693e2885f14ec4f74223a2da10bc8b9406184460182241c3a3073611ec30042838d5a181c141447b86aa217c10444698c4a164c0f485b686ab1ab41aa445f8a461e0222cc39f09d511165f88b4317b62eec5558c050cb910fe6f593e4886f188406c8c8528be1e1a20ec6290c2e1be215ac5b10b66017447042af856a0aba206c68108190fbe92281928777047c5834385823e2e221b8c4650b9e228a1b6c001135608f4841435793da0e3c4f74311862227921aac2b105c10d4e12c825d0396017a190c1d714b10c6e29889f0862307844f3430da096288a16dd0cd06761eb416d946528fa40e2185c099012a096217dc161186e057217cca3b18a10b8e2b582dd806647ca16cc1ef00250b562a582d50a0d0b5e29b898285ab05fc74f42cd806205da15ec009059a0af400981dd0a3a184c50c8c32859b2a7c15ec0090a7a186400981dd045903a6074944c856b13bc49a8182855f138c157843682bf))) (q (ReplayFast.packedGroup 6 0x20b42fc409b808e01dc2cd83cd200901d635681cd05c1011e03d804300060b0400883cd1f6601d4023903280f7010c01f804b06aa1ab402a87f30d7e49ec30382e080eb00447d98043055600fc025859b079a072ca088483206646bc7b884eb236901a65a691328097010c00182c100220f3404c8095004240cc7d98047a31e36a439d4043807e0f340e480430b760f1424582c1008e025c04d8021236a46cc88592e50faa485c62290d2808f1a24021858f007e07242458011016a50343008e14808700fc84e8f1701a207242419309007e072479385ab23ba191a01fcecd205e2184672403b863a2cf2008c0111d9a33941f483f526950046008804f00761fcc1f993088077013c79b4039805200bc473401187e600447d28dea802300442738401009e25740188029172e1c4417786ad0c0e00e4172401187da004201cc02f00be0d346088dea802300bc5c7400f819609ec50d4007888e273a001d11d000e0674084916f000641fc03d818722d6011c007801100720f341fb83eb1f1645b4075807526fe01a201cc00320fe05a4007810922de001c215819d012602dc861921700ca030c07588b88023003c084916f030e45ac003842b033a024c8b8803f1f160044084916f0126061c8b5800708560674007803f1f16000c83f847f06c601ec1e683ed03f645b2007d0c3030e45ac001907f000e365c0078f8b017a407480b800320fe03fc084916f085601ec1e683ed015e45b2007d2170e5602e40c3916b00f6042a003c00320fe04b48b88007001e3e2c01d821d0e4a37bc07e400f825a04248b7800f085245b41f68011800641fc0ae929b02d1001e8b8800300723e2c008800722d500460ae823e801f04b48b8800f00723e2c0cb8160801f039c8bb80f122d2066c096917122e604248b78093000641fc00780111f1600ec07581a504d6010c476401181ce45dc078916922e6000c83f800f01560664025826b11da06b400840ab81de0392025d17301ce45dc22380f122d2066c084916f0126000c83f800f0d6a4c4405e901d012a012c0bf80ab21f608bc0d680e104f60a3c8b241a580c60692073c0e702c1069694b821c81cf039c98f916a81cf039c0ccc0652185039e084916f012604b48b880f122d2066c139803f1f16000c83f80e702d2065e1e6901681cf04248b78093025a45c40789169033609cc01f8f8b000641fc23f838322e6065c07380ef203a4594025825122ea06643e392c10a9245b41f687dd0eca45142dc84a311210666084916f06c6000c83f83970b3e4f848a24197821245bc049819b04e600fc7c58363000641fc23f8047268a1f2c1198392807f018c1ee80eb252e00fa078c12d22e245cc084916f000641fc00781af0872174c8b0818722d6011c23f836301e23e2c03183dd01d600fc393937f0f920e4c20d901d012a16fc8bb861f05e903c6001907f22e6065c8bb80f102d1065e001818722e606bc00784390ba604b40cb857b012e02544a84197a2c209b4084916f0c06189c001907f22e245ac23f917507b6065c8b683ed08c2128c65a41978a9217043174187800641fc98f816883031cf43378792825b45cc21c812d0b02003c22b4169830e4072096c4a722da04248b7800320fe0f34492812d2185042688e810902c302f480e412da432365a085d2c722e902be4dc874d0fb202ba084c00f123d02de001907f00f602da07ecd97218502f6001860c816f25148614043800641fc0d6911d002305fc87d400787b645d2001c0b722d600448b8800f00060f341ee81e2800700448b8800722da02dc8b580030aea01ec007911d00863e2c0b0803f0e561ff426984770251010e0268f9e807f00fc10e40078006001c05b8182800f430c05e916f0852003c42b901d016e45ac20d804306c200448b883cf000615d403d80af08121f443ea84f90f92485c3fe83951b36135487d82bd0212001c4b5817a817b003c42b901d0766430c05e8223223a060488890fa817b00448b880b722d60f3c001857500f602bc3ea92170ffa366c26a90fb002604247d440b7817a126405b88d4817b02f48b6801122e249dc7c583d724ee3e2c98f901d00b601ec3a087250e5637bc3fe80fd08ee04b40848169218503f60089171000615d403d84d2817b02dc46a849123fa1aa402d8e9d0a360ec408581d0816f02dc98f901c816f042487d81812239004600184e301c5000e05b8003125a4f8a001d16f01fa45ac05e83cd22ea00448b8800300a6013402c901d1f1645142cf8f70802303f48b580bd00f606941f58f8b22da10a44e14003a18645bc0cb807b017a0f341f6916d124a1f5490b8d9b21f603f48b5911d03321eec9bd82c100060044119c41b172a4072008c0bd079a24943ea87fd0fa21f2407e916b06c601ec204839509f20af400384d5035a00420cbd0c301fa45ac05e83cd016e01ec7c5803f04661c946f78d9b032d08ce7c5807b00f103f605e83cd00f60fcc1f28f8b22da34ac8b7931f01fa4072085c02122e902f611980bd016e4bc205ec233021645ac05b84f702a644747c58261046602dc27b81531f16042c05e4261807e03ac03d800f00ea1c949608d8f268e45b411180ae846745c405b86c1131a003c17d41e3986e3e2a085c10b016e23520cbd13721f5042e91880b780f6003c08580b7032e363c22b934722e6) (q (ReplayFast.packedGroup 6 0x27e09f809e8073006c01c41d38c3612320d0c53d0341066e297819a83a3187452941cd8b2e101a0e2c39f046906b633d8b20835311bc1bc41a583060762088c9a10221068630e89ae8337185420f419785a228320c3cb75131902fe05f9206822f046429b842281fb1b442c786890c4a35ac07e86f7058a0ab40d44105953a065c56e819b097a045c26f84e913d6061c082419b90d6045a0cbd089022d061e3208ae6822f2a74574801303ba045c563893324862b6c33f8ae7001218549ff85f519d22bac29a8adf00be2b8208bcae9030e2b8c3448a9d0026077456d84df022e2bac57380090c2a065c312921f0a52066633f828a832f002418c81dd153a286455990cd1c3e33f208bcae900122ba49658853022e2a720c3cae90026077456d859b057a005403b8aeb0d1e21242c58ae682d301dc96540438c4a35ac021814f08a6521c21d908102cf14144bf414f9ae24cf4056897f135213fc1a540439f4a189470a858f029e0bbc25785ff1d46010a0a7cfa5029e0bb458e414fa102053c3e194870c4e25fc18f81c5163d053e0a7816902ce0a64a4381b303d610ec6b59081063a18948be9413030a21e41408031020e1104207897f0a8a0db42a6836882cf35ac312845302cd05a66b582992102189421b941302cf02b44bf84ff13524a1a0b0c0092595008e9f7802315fd053e3578462824f1634692410b8c2a42da078cae521fa5112007c32f001d038e759845d19f502b618e82990159031678683d31e01017e062866d0ab214fc07180c900be09f2071c161018b03742ac866d0a7e102c1c840b18b16269204cd031250a095202fc1270341002e3448621001609d410f831d089a511a005d0c9021622dc31087a30216031404c800b00be059c09482471e9d017e31087a302160314005805f02ce04a4123906c80bf002c22780c50216017c31087a3016205240a1816702524122058cacd148a29ec5288a6514420f7c1f08615083e1f943f8837d02ce297a02fc1970c421e8c0b4914101323f0c22a810b018a0bbc0588d6b12fe017c0c240b18162410c0788149029e428407191ce82d302640058199018a042c0c3819b02d23d520ccc0c50216061c04c8199033704541824199833241c4062800b02d10666062810b030e065c04c874908aa053c0cc85430b0604a485141998c421a241d89203069a324418e8063012602c41b3819916f6345467c8c770426292c20281812315066603180930332352c5d383fd014a292c0c0902c8333252420187b91725065e04c86210f46042c062800b1f6644cc8da8187029205a48484187961e29ea0b4c1670251042e0628621000a042c7d2831d12fe0a64177917d06a5042e22684550216058639a83b482170014062843f02d2061c408844f01320024062800b0216059c0b085850fda14a426884c9060e10520b0c005051234040ee8009097a1ac4429879d032e0582085c169030e2044227800503ba03140058167001228f40cc84c90216290a0ccc0090d622804429879d1c022d0418641878016059c0c341618012058400082bf03cd061e310858f01fa3854002844f24f105a6227809900121d2400280c50c421a240c3858f1c2a03f4a06812502d1061e2278621000a032c75e8099018a10fc0c3862106e6001414480090e921a246f5927b114e05ec38686ad0cfa16b4516832b1691065e1108b6f023a2d020c3c0c5000a10fc74541699d164a0a085c85d0829031627180c481fb50fc2d940c5889e188400585850a86026406285b111b6056a062c44f001616442c7870d26590266227800b0c421a2404c80c50b663b3433886790cd601441df8d86818b113c0278455010902662278a3f047e3b32020c6170a05003e15682e4801715740208099018a151c0b4800913fe156c73c800f1fee50b443b8b7d089e001493d83cb0abe188422a80e1050a1a242bf9203287a068c86489a1016216040858d271662285426280fd09de002c2a78ac48217297463680fd2089031686480410d12188404c800f0afe480c0b4854716563c842228581165e16340628609106620dc92187e915ae2b3446e8933022a077457c8e6f1d9a2cb412c40c58b1a2b5c1098b7b0e362e4a007c55b0abe18842c786a90b9618dc0078646813311542ad855f0ba21884344857f02150106864844f018a02640c28019005607b402088e482d305a431386210c8e0064015818727d240ba0c3d0c90aba0064015818727d200120c3c9d313c618a44ed416993fe189c7fb4161a596214c3ce82bf0bde2d0420a412d955618a4604410b863a14842e982de821314f430e883881fb03f481f83d71e8103f61ea83e11e7503c65078a5081cf0ccc91140e58d2a1072068c6892739032e0e5915c81872a6454081e1157902f652d8b268173277c73f40b7862227d2057c53b0da502ae1128e8c8137046c08c8bb080f70b9c157407983ba109203ac00916a1012e1a182ad062d011e8cf8043a69a12bc02e8dc8806f2a545978ad713be507455640118c2e084c15381d28007010c01f80110e220f3416083550006012c03d804700ee1ffc0558aad0136408479c873700ea4b7401a8725006e016403c871f0002047458340ab80860d5401f804b008e1ffc28086ad039608ac91790d48137010c008804700ee000c160859b079a026c7cc87370ef6) (ReplayFast.packedGroup 6 0x116007803909b201b403c86ad063a119434586e70dba15047288083056625840d485988077119486c403989b201b403c86ad063a119434593c90076265430286e70dba0e8401c825b107e0302007c07908ca1a2c024804500a6128436e85cf0d5a0194007869680a7011403c84650d16014c10180650da21a5a029c04500da1cb41d580570bb9011618e807900923a2c03686ad08ca1a2c3118045094233ec36e8e510892030400f8d71267a29640bb8df120c90116024806d211201e402981370089014e356868b15623942022c31d08ca1b6c36e87490942014402240498c4601b403c86ad063a11943458049003a007c029884d289a1c2c415859901d213f408840e98092007418e80530e161ab40a340658822521a024c0e900f20124728806d08ca1a2c0a980650b320ffca43406580f2012472880e9063a1a2c2cb806511e1054e3568049063a051e232868b00ca12da074c07900920c74356868b0352019624a86ec80930c7402280e903060b0423286dd0efe1ef43bc849b009201940a3835f275e035c3a98c4502061d1438781bb037a1e0ca04878c828f1b3c3668465028e054c9078081087225e20a9c0b50d9e1ab423284bb12fa48a4040939505a63eac3cc41478ef202d436786ad058216ec0a384bb2452020416988ad0f063eac3a981bb0f32098c87841478d9e19c435684a7241e020416990010bd903a603686ad08ca125c25b836f0755034602d80288107020c074406d80f211940a980d11ca201b418e86250b261ab411d87390223003c0fd406d80f2054c72885ad00da164423280d102da33ec08890810a010446356814702221d520b6c06d00f2054c728831d0e861254207406d80f2054c728846501a21ab418e868b073e07240d2806d06b1054e33886dd1bc223440a984dd28ae05b40a984d709ba1b7446886711bc201e40df808105a61b3416092810f8205e43bc87831f56024c45687990ea615a49b3826302064c5c9ca8427285906fe3678625173d05b60a984d709ba1b7446886711bc21b3c84480790b764a040b691ff1c2905b605a86d1058202043e082d302da1de43c1879904c605e498d88ad08d21d4ca1990f1037e1e320bcc0b501020b4c3c187c102da1e64131877901261b3c160877501fe15a49b39317272a10ac69d87d282a71b7433886cf00f21194302849b23fe020481c91d103ee043649092d481f702d493e8084805300a409240c18b321064041c01d064101e67d282cf12fd012e2e8825c808b4a6c022808280770e644ca403987e21ab401d402980521ab401d80290072257a014c0390592012c23882b1003600a401786ad132e043412491e9018207dc03c40c1809609243568029003600bc0868997088647a406090a51bd616bc18e931f06a5030623882b100621ab4789807981a20702025d0ef0072006c9408471056200c435686890096217c1aa80b501a20752025c6890072006c94082b1005200bc3568269132e04343a1843d0b3a42bc0fb85f680770f944cb403985ce00e41588031003600bc01487c50d5a265ca1883c5075100e61588029006211c400d84e70612054c34480b501a20a0a006c6a704d652340e4826504da188411080fb01ea00ec0fe800501f20e0c3e183490c8e339444780792462012c981800d02f200e43cf4079a11203040e28a9500f2125c10541fd8d9a017493d8deb03fa0ea201dc6a70d9a1a2418e803b081e07a47fd85ad056a0ab4154426d84ca0d1c3e1826f04d909ce2c8838084df082478b8a1684db1a9c6828679261109ae13287c30e3207242b783cb0b224c220fccb13160e2b5c0fc8aac84cb4204865833b005618841a38209210a16cc33c8b20839318ec0d6d081210a00fa05fd12b05462b5a01cc98d007e0e8c1cd86070d9a1ab434485af0b5a0ad433e81c9067606b2001c6ad0d120f1405f82ab0b1e46ec01c81cd0006180416882d3019e178425c892f270509863b481b5016d077e150838f03bd026e04d8a1084a314a424d93ee8403104c100424d8b7e0d6211fc2ad140a384a11ac30503b108ce36c89a504571e941794223955600249a942218e320d242da421f80ee1aca10ec7ab028907eea1982e483cf184c12641e3823616a20ecc079211207ea03cc079085e076425e89fb03ce27f47238853103a078c4fa84d9020a27e48af89ec83cf01e40f3805f0a6e27ca0fdc42f00f107664fd807903c627d44fc800903b227f43478b51070610bc03c8eb3063507660f189e713ea27ec00489f903b221d40f3c31b00f1076603c89ef27de14b40ec407980f2078c4fa81fb06ae27bc4f6861913ce15440f189f513da18640f384bd259e27f4362868110c607ec4f789e708f21f7c35d89f70d4216242fd89e883f7422403cc9fb03c627d44f68619057a01e400941e783f6079c84488c883f727ec4f381e313ea27b430c814b0de1079e0f381e313ea27b430c89e70fd642244fd41e783c627d44f6861913ce27bc1ab855083c7002c0f181e703f61c4408284bd13de4c0c4f389e9054227b41c4856c83f721ac0f141e7a112078e4f989fb03c6079c514810513da002438f8535022a27ec4f389f90c2a09ba0f3c9fb13ce07ec0f388528427077400241fba4a61adc349807713d1079e4f6834113f1078e4fd89ef13e617344f341d980be27c20e9d20503a5)))) (q (q (ReplayFast.packedGroup 6 0x512047c06f013605a4045808f1256022686580888117026c037816900ee02344e690cb0115023e0f0809b00de05a447484c3115d0236037809b011a0024817808a811b0774037809b011a0584474408d811e024445a890f239622fa045c6b30d222362044c51111b101be429806f0112022c0dc88d3254a1e2c04680911d2e23ec31688b481174a943ac808b1d2e023c0468aab0ee6264a045c08f011a24743b9898e8113214c40092a50136022c04482bc8117023c04889a3138a26048f086570215022604d80090112077495287b1103a3a5c111810304e2194447d40898026026a037c06f01120434088808b0136001400586210126092c05640938d121884901811701261c8a08bc50d0145024e310809b00121a249018093011a1454821408b81360024002808b011e023422988791b5e05cc801411190a620043448621240614a4005810d0086045c04d800503ba044208bc08f01262464284854b0a8e38ac495411190021e7404780931c0224fc9ac850a821b026c310810d0222032c002411181360024049809123350436361873e81130cbc75e82ad14ce0222037c8bf10a601bc00588530f6244a45528759011e02340488537031e0bfc17e81b5053e0c7c8e989e680df1ec40478091117e44a4037890482072aac894895481e74d4c7568e9681af1a0450f40c1835e13ea04dc09b2192238a04dc09b01ae238c435904101e6040c06084db1129030608180c10a56024c047810d0a12142c32b8e4f0a8e21ac049809109b61a7c4ce90731b3e253c31391290f6a20bc3078992821b023c4048761022d040e43584bd1086040c08d89e6820721ac25e811f108503ce820808d1232226c98183ef127d035e04d89bb133e21ac25e84db20822a9457f88a1023a210a04dc09b01ae41040ec40e9a082279a06bd30310d612f4047808d01ae11dc9f780e909ca06d408d818b0eb6490c3f889cb090a196c15d890d07122442074c08f011a2a945bb894081af21ac06b930310d6136c046891507de24ea06bc4db15fd030643584db1229026e49389bb0a6e026c4f086c5011e023434280d711fe03a436c88650d3a1d843f489990322030424040e991fe185c4ec40d78136278436280d70372266206bc08f011a1a744c4861513b1026e047808d119e026c4938e2712b244a43da87b70fce1d7c29b877303221e3c4cc811519f603043458541243e23fa060c383012607444c4409b8136410429b808f011a02444f381b5031e1d5c9b980c1120e0bfc15383871209026e34d808f012614dc3c780d7208203a4844812901e64c0c8398c4f0136143c286905881e70e1c49840e981ae410404791290f6e1d7c08b93031115035e04683ef20822202060c3350a6502d625e84cf13ce02a617382da814f24bc6aa408782960af403b90ed0c362f4c11640838662488a040c337077901e6342939280cb12e445284b4806b085c10a806509ba1a943668039001e1194345863d0102487c03c884d1ff6073c04181230242029c7fa803481071f7426e815a80f313740408079052e03cc6f48af481031a943668039001e119434586e70c4a3dd44b3849a80f31b3418e8b95012a1374352800f08ca1a2c16f82550152073c0f980350242056a01ac68b006a0adc3f9933a80db0c7431182992102158c11840538be60b34189404b863a188c38c804a8073014c01c8065801e118a02bd41704b9014e26c886a80930914a1a40398072003c18e84650d1611f4024912d132a0dec373812106520a641858053002e11a415986e7063a01942ca80a700ae36ba032c31d04ba020c42b80578d4a0622029c6e7063a0f0413982dd12420972024c97f08ca05f426c80490972001ca434049873e119423e851a8073136400786cd0da21b3c36e912d23fe020406f846521b250b4a43400f88ca1ab403c806d001e00e402284d9009219c4434849c8093003c345807900da00e402280490d5a11944b14049a25a265436e8e5112c208e2022c0390d161194356807900da003c0229089009204dc0cf874880930b7420c4045801e0c74232804517f60154373829906a625fa022c4650d16011403686ad1b6e003a022c039001e01b435684650ce21b7402280490952015c83784a08093003c01c84650dba01b40cf80b5009241bc1698ff9094101260078039008a01e4036804900661b3c33886ad0bda379c7458d3b06b50126232805300ae012426b903880af1b3c33886ad019a3bc405a84a905a604c2029c6dd0ce21ab423281830942012483784a880931b3c36686ad1e2625e41ad4045810e1b7436786cd0072003c160846507660f1c1e492291e2601140c184a112f222b406b819f261e1de440580b50fa61d4c169842b020622ec3c18fab04963edc3cc9367262d0116232800f0dba2fec03683aa8073003c03680790e62397c2218039008a0f1c02486cd0d9e3c4c2d1897880931cc41e386ad08ca1a2c0e79029214a201c00b40459cbe1cc4221868b12e20f2c36e92bc8073397c398844309ba003c03680790d5a1194345817d0782106433881f71e26043424e400f801e1cc402283e50071011600784dd00f21ab418e84650d1639ec24d81230dce1b7412d8a590352075c3e24039801e1cc426e806d1b8e43bc315836f0f8a00d4028815a801f003c01c84d908ca011424d8f750051) (q (ReplayFast.packedGroup 6 0x76437186e50dc2050c09e8db50e8e1722053c033013e0b9c344868700ee076414c81ef13be396470d8143027a36343a38dec813f00cc76f807705321a2434381ef017100ce344829903de1a1c0198edf1cfe00244ef403385320a7450e82950cc600cca3180e1032a08c434481ef0dc61b94343868b0dc219941a882ef02761d440be93ef020a027c004803b1d2238d478d8e711dde030c05e876904821bcc19282370b9236d407f80eb028d027e0828689053207bc331865f0d0e1a2c4ef809f0c8617944a987671a3636341ef8e84813f1a243438206810b277c6f6403380661a2414c81ef0d0e190c16c8b2b13be39dc74885c31d25020602d8d7680670a64040809f1e4e09dc344868b041a082400e802f00660214273812b014e363405b8d831a2e3622053c4e7053202d403b80a6816b0a64344868713be07646f68149027e385a053c6891d220c1405b40858d121a1c3458105026e0eb47808db50e1a0f4c786408184ee197c3328f4d01ee00740158085245608343d683c30101027e793827705321a2432f868b0cca083410482c1003a00bc01984b5096e509c1e680a70256050446280b71cb2386c04f8dec814f1a2c489403b898a00ea04dca6b132243b4292408f82322a92043c08f000e021a047c053010f040c16c831d0c46222414c948708764b844bf871708aa0814009406182962862025c633290d011e2a0846724f637ac0478ab7049d00d601a800c803f4c0c388801f0c42001c029886b0a3a012c03080dd008d018600f800b23f1012e00f886b0c42001c28e80530aca011e005862108ae2afca20401f8e22458c3108007003e4c0c435804b0e1a136c023404b8c4221ac35c84db06e612ea00fc01f24f6517ca2e404985be3db400e92e700ad001e0039081290e10ec0248453010225fa024c00714ce521c6b58299063a012c02481b2800f18940309487000e35ac0059081010e053a030c0070097189400580ac800f114c0c2804b290e10ec84088790036114c0038299063a1894140800b0d124b9c08386ed0a8a51fc31f400785320c74840862512fe09fc030887908a625346b5948708ea0b7c19c833328aa001a030c625001602b418e897f04fe06e404d8a6700c1026ea43809b205e11b4003409ba90e42040f581e908e6001c043c0fd28a9001e025897f1bf2001c29384352859012e0438b3721020cf419f83350095021e01a800b0d1215144554061a8664b240ed401580c2163c1568f870da21a2400a88e080ab44ac32d82c280a701541c180a70c4216f404d800d0d9a1a24352805306ea3fd411880c908a615bc07a8d87246251c4a46805d02ea00140828087012207e2043d041136208d202ac0a70136188434485b90b6242146f5927b0cee19ac3f99227010e015406980b5079a0f2c02981751459034e0648230816b18842dc90850b6219ac05a8453020902d691380e10c72191c13c8704814f188435292770d9a1a242dc85b10cee272204dc0d30f8501f631085b300161f74089400d8d4a00341d284650e32014c8448fbd08d620f4059868900fa001445b8af915ae2cbc3898a94801b188436686890d4a1194006832d0b71021e02c807c801b11942508e7b09b62bd40058053001a3fd4118829d05de3e4203ec6cd1a2101ae1dc8a6f0bd63dca030c1e900c1017e001885300ee19fc41a84150d922c5201dc4cb15fd00560f58004800701dc35b92cb0006005401d807b089e132201dc00f02d2000a00ac003001601dc35b821f0d221a34324864b0ac2017c9fa844f225e29dc00a855309a229b40af84510361000e03b86b7097a087c348864d0c96000c19d91d5219a432c00683870a8e189c01d809b00d6133c05a80a9043e1a4432780770d6e1abc5268a7514e6003c3188a0a80d7029c3338cfe8077000c1a490cb08b6087c34880770d6e132c26889b508be27ca001c0770d6e12f4965800300fa003c01d806b0266086c0ec84cf199900ee03e800300ee1adc25e821f0d224b2c1e6803b1aae133c53c8cdb13ae10da03ec003001e01dc35b84bd043e1a44965807d0996056c01d8ba5010e357a0adcae3010e2db203ecd53010e2e6a035c9bd099625da001c0770d6e12f410f86910d1a4b2c3578ce105f2083c00183c521b2073485a806b0cca19cc23684ad2706033c463807d02b60ebc1fc416980160b62099c2e7026600120b0c68b039e36ac927849e82a72b5c56880871505014e35283191c56175419a8e27068a15c40bb837f00a501be0378180828f01bc769414580de2062098c06f253100a67458715005104868d788032365046e18c88a7061d045e96c869b0d761b3434391fb125e18cc25690d080db05bc8fd404b846201b407a92c900950446263936a821b13b443541038206042e7fa81f08207112c22987351f0a08c204dc10301360af426180871515026e004801303ba0b5c5f78cf31a864e9c04d41038016113c00a40f99a7e173469040f380121acc429879d1266321c1a08c6e813718540cc4069823a144a026c0f9010a013480b80688127091c03b838481230eec556408fa4f637ac1004053a53e05dc00d8052811b4fbc2fa408b97b602945a1408980160032037c09b00de0234004808901164d3c4a3408981360024047806f057a03cc0b4808913b9023e046809b011e0af44a3869300de) (ReplayFast.packedGroup 6 0x2f60f188c8817307840e94021804236aa05bc02105e102d60108486815f00841b840ab80420752053c02104e9027e0108228813700849924093804222aa042c0211a8d0206010851680ff0084775407d8042503203ac021240501c601081d680d700840e74069804219f2023c4892426030a01dcaab17fa5084678917e801b0194082800b001a021c01d93ef0012001c0348c07008e3dca034c009010e00ec9f780af1a722c1444f8a88809b2aac18a8a7e808f001c5a0400d80ca01a431085bd001a163c004807d0e9220a2006c0650c42517c3578069001a041400280090e1a01c402381a30b5a070c3d98120808f01943108069001a001403880cb28be1c3400481dd1022002c08285b100fa1d24a09804d0236011c64082d700d6132c0638290809b00841a8834f009a124c8db4071853a5102034c00700c901360328105097a0134034406580ca0af404383e70012004c0ee8a1918a6086449e819880cb0af4553404d820a002425e800b007600140d1819f019a021c232804d02a23a6473d848f00c901be005813680d3280c3d483d507c23eb2031c39d074a181a030c4cd0209014630c86c5134a08ac06b404f8c36382200ac0151616002c0348aa300c201445898087162a1a3c027807700c6017c04d8183070601d40378b8c80d32a8c03080511626013c0438b15001601a2037c507161901a65c885071a850186027806100a22c4c328801280c301840038bef00a22c4c043804f0bde2f4430c805e802b15d40288b13010e2c5434786c5009e01dc00a8bed15562dac0f3861717de001c59d40158aea01445898087009e005416b805e802b15d436b801500c1018e36b86c503ce2ed2030c0511626021c58a868f029603ca00ac04f0d5a0144589800310a61d640438b150d8a0ab41978df106320794210816505ca065c935800f002a03e40f3818c80b701a44094051a606013e5518051009e0af4621800900c1013e027805180a22c4a027c087162a01442be800700124b2c027885280a321ac270904110d6136c9f7805b15460144388810515722bf4150838d0221016e43584db0e22041425e89e714aa289c150856d071a007c5314051803e2c32027ca8b1622002c18a8b0a8067002c673402180b6008437086e500661a240f7804f1bba072c59480510cca197c83380210dc21b94019868903de013c6ee81cb165201fc028403380a200841fb806f00c602dc01986890dca1a1c34586e100e202047468085160e2ab44ef811d04aa0764173903081030894037407180a20fb4010406f80c602dc0378071010102167538f1b0cc6197c3438f090bd202f2038c02102ae01c2040c02100661a2437286870d161b844ae812904ba0212037c68b00de04a437080330dca020412e80630d121a1c042408180de2574010406f897a014403180b700421b8c344865f0dca1a1c370866502a237b42e48b250b3e284c6ff4051804200cc37286e100de242c028406f89620082028c021202e008405b806f02a2055c0318051010202ac03186890d0e277a040c0331bda37dc11e800080a3041401086890cbe1a1c345866517422e2412c838d1bfe01446bb84b680df018c05b802100661a2437286870d161b840cf929b04ba091c037808480ff008403f80330dca287412640638012020411280630a8e021c05b8627004221dc04981571e35024e3458922810302dc37186e50dc201bc00485c880e3054470340638042197c332806307ee4ada037c0210d160544094406380c61a2c082803b016e008432f86650aaa4f6c34486870d1613dc78d80931c0d018e05b80210dc6176c2c2405b80661b84323402180b6113c2298021087200cc37186e50dc2191c1ac8701050e030202dc65f00c612f4332810500de12dc1f0805a80df041403184bd00de368c05c8db480df018c25e86890cbe1a2c3328225096e02046bf406380de36b4053810500c6027a037c6890d1601bc03880a7074e3bea053c4a7004101c608283df004201bc2538f1a80df0414344868b074e01c2010c0c901ba0414010806f016a029a037c0dd00c71a2434583a6804303743458689074e034c06e80eb01920084345868903fd0086733865f0d0e1a2c3328021097613dc6c7815501ea1fe46ff402181de0084215843d1ded00867338e290286113422a80331d92018c0628f031e0200840378ee3050e03840d58e4902fe37fc0aa81d8818b38a40a18575033a00cc76480ed00c6099c0a28763018903be038810481d703740648f23020a1a2434583df074e3bf206ec0dd07d60c0206ec65f0cca12d2069c65f0cca12d418083eb020a032445e865f0cca12d418083eb0d121a2c1d38ed88193197c33284b5097a36c434486870d160c041d983eb020a032427183a71b46367444282ef00ee000c3ed83e281930fac6c186870d1613dc6ce813b07d6069c0198d9902aa36246bf80ef1af61d2c98892af006636643708647019216ec31b85df1b22098c9c088f9051a36346ca822f1c3903266da86890d0e04da04fc09f1b6903160ce8dd681730f6c1ef8dac80b71b8c37286e1020a02d405c805b044a172205ec5c7165502e6344868b07ca35da05bc0330dca0d72038c071013e031205ac3e107ba3c02053cefb07be3c6a04fc09f0606369a04fc3d107b2368a019c033013e0b9c0538e711c6a))) (q (ReplayFast.packedGroup 6 0x1e84480ad026e001c3628383015f010401a8887006102b6362908902720e0c1cf80030b1202b408480410a6a01fa056d089008901be227810d00dd002e356800a813f13e42b9409d89f2105a04cc4f9253d024e27c817a802b155c00a40898a820052042c6cf002902067d7857280db14e404e4067864649644e5405d801a185c022803e80af02bc4b8401b803603f2027cf7b0005012e0888121059614c400a403787160412009c90f00ba4c0c03680150d92243c02e86a70096090c09c800d0026000c9bc8613006e015c0338acf00ca14ac02780c30cb6209c04281270e0647c2033c90f00ba1a9c0068013000600dc02b80670069015e036801504862a942958037121e04ac02e86a700260034001917f0806021201bc037121e01740408349121e01740098003001a012c09c806d002a0d1c121894d020a003c02b4081863a43da01bc90f00ba0224487805d2606020401b408581de01a403380ec8103243c02e829b063a22241104037921e01b400a824302a605ac01b407f82662692036c567121e475402ec05d10d6136c02e801f02161a6c03682430a8a024c0f783a70d7a0bb40ff80bd025241e4130906880db0174388805d0d36012c36682a5291a02dc94a406783c224cc3d0879b105e4dcc15180f080bf0a8c150805e80af046c2f8805680bb0104009805d008a04ca02ec0030c324de4121805d2486035c021853512d9017601889330085012e08b804b0c6601747fb813303de24bc5fc806d0526253419d83350d4647ec12186cd08c2232c04f800d08d60d7405a88f50d461b3409a84ad010202142f385fd094e04ec8ad405d925e2fe403687190a4501261fd8403002a06dc06440458c460c7402290810532521c946844d08aa0a0402480e080af477c41187e90fea066c07993ab01d50116016800701ce046c00182990c46003400d858b290e02b4a098627042203d43048cab0bb900b6073804503720c7431180570a86178c689807f001a039c4bf802d002a0c7414c8623045e4b5406f8099202e3bfc3cc87830f82098c033840526ce15a40984057863a420414c80070c4604f407a85dd00ae275446182dd00ba005c177413d8532039c311941281cf521c07390810896114c0b340e78c46114ca4386372102112c0708299063a012607380488007000c592403b800600ea019c003006504ee00184be8117000c04540918006024205fc003017d04b6001812c806f000c01b413980062caa099c00313bd04ae00194208243000c673411f8006346208dc0031109044e0018ad28223000c5034109800626fa083c003048d040e001891681ff000c6b340fd80063c8207cc003131503de001892881e7000c67640ef80062dea076c00317b503ae0018d0281c7000c5dd40dd80062eda06bc003163902ee0018b32814f000c5cc408780062eaa03bc003120101a60018c7680cb000c5ac405f8006304a029c00312b501360018c088087000c56b404180062be201fc003168500d60018a948063000c556402580062b0a011c003160d006e00180071295004e0038052801b000c597400b8da20ab40344009863e2012002c02f003600c423d4003810e00340058009000a19fc12b8b31152e185c18a8b6b10a61a4c0018ac4800b004c0038004801b001c00940058d1e1b14009800b0cfe14dc01a800503ba008c082800d0996000c429885b0f3a200401f88170b9a4e5c15c8b6f0cb6009416a8014804b046401281d88047004c00281dd006a1b14005867f00460024965885300822dbc1cf80e3007d010600492cb10a6002c362867f0b9a00fe2788a7e8047002400580150a9600d44cd86110026008c2ba84f303b210dc2a28074806b002c29b85028027002402f8035157a021c593801303ba4b2c429879d1c022a9a01ac05f15e6000c4298b2306822a9a011c0350046000c032402380be00d4011804d15a100d60118035001a000c429879d007e01040438ad88083008c01a800d0006214c3ce800b007e19fc3628ac9064e001c5414035806a008c020804300121adc026c8530f3a052c49940438046002c2e68aca808300d40118009000a07744b28170806b002c26584cf020a076401a81ad086d00d600584c100462b2c0048087001613040a68b088047002c29b804300462abc0038a7f00822aaa011c043006a008a021c05f154d008e02f8aa7010e2abc0058aa1098219fc7238853000e0132005c023014e010c00188530f3a002c5528acf007f084c499400b8016029a011c0a70086000c429879d00ee002c55280bb00462bfc082811f057e077401f40bb80860ab436880a71052029c0058043154a000c429879d0026077415f81150232076426e81c51cf5029e02f8aa70086000c4298af306822c8a021c0a700be02ec0218b16814f029c05dc00b00c9029e043867f151a2aec58f86930d8a08740848af080bf0af406e82bd0026035c18e86230006214c40e807703ba4d4c05d8ceb0c3203ac053805e81d7000c42981dd00ee20749a980bb19d604e42068afe8177077406b80770006214c075838f103a4d4c3ce822312664cd408e8c750176293a075c81d26a6169455540dd801e035e2cd82d881a7147c00a405f810e005400187ab0cfe33a402f852d15d903261298cfa818f1b3c73c836a818b0b9c07d40c38d0a218a060c6c5169d) (q (ReplayFast.packedGroup 6 0x1440d806c800b000c00886150012001400382ed03b204740078539003e0ba49098abc8017000c0048005000e0bb40ec811d001e14e400f886b097a002a008c003001214e4002800705da076408e801f05d221ac25e8ac103be2c8a004c00127be000c000800700262c240048aff003e2c0430c86c505da07644358005097a01e2007c0030daa19543298005215a21aa006c003000a21ac25e805b0645002e6a7805480134324001400580060004550886b09c22a940748711097a007c0024007a2c6000a002caa70a32019a001c001008a006c01880030086001401980911f6900160228003008600c400d8133011a011400d80c3009600c400980bb0d8a04cc2444003803600040188013038e009401180ff0e0d00068448001000a00b40038003026602b2003c0410005001631080051d160004232945f000e39ec70a93090942002c33580cd0e1a03541ad40078c420004002800909ba0764003880f060900260028e6f21120022005c0131ae22afc31f8460801302243648383008a02ba002d08900120014022843e800b004c00480050dea16bc1c19089008a01d408980ae80130004766849702b1001624a80010e86126437385b080034224000846500721364009800908b20e7c38f88d101b2097c310948104a20454375803d0b0e16440ee8059019604e407e80ff034a17cc02f8004801342240098001007204240018133009600c405d86c509b202c45af8046800b003406e803f009a038c09680108003000400f80051cbe1cc422182e709ba01ec05480090dea1bac0448163013d002600284dd0152000403d8e5f0e62110c0f2810105ce0e7c1d2839d02ba492424c800b019e0202002c001001e0054004839f073a3efc00b918111d6001404280270ea6027442085a1018e17da002c0010c420e74356846500c6213c705802f000a071424986ab01360b9200bc029001300043108465001e1ab400080150032060c00686c703b216dc2c9858f02720024044803b006e007400b8e7a803b00540008125092a097c124400988ca003c025800d0d8e128408a8075001100666f581ed024a01ac36e84a0802b000400a8001074a385409c800f0e2a007401d801301fe07642328bfb1096022473d8037002f0224009804b001a03f40508009001a02f40478049169500561d28ecc801300d430b80bf006100068448001005e007423280090dba003c05986ad00d601c40448ebd01260062000c009001e04249bc80150dba1ab4232802b03ba04bc144802102c2493c00b84bd03b2003c04486c90a8614a44328001102e0c8c047402b8012003c0448465005600de36e86ad006e00ec458809301323a04087807d05ca036c2ec80aa80773af411f8083044d00de1978339013100ae004800f02124de4001804f230235d473d84bd15ea076400780890d92150c2948865102e00ac19180a68057022436485291072490c57a81d9006e00ec015403781da02f4752402b8a8600ac01b8aa5036a4462027c00f003304cc00c403b8d9221943af81e1014a00ec08a8037232100ae04486c90a5200aa01dc19102d637c407140198012003c084800301121b242a18529003200fc077802b891202c408a80368033000c00c8df101c62b3c034901500560b9c0ec402b836a046406b92451d490066084816b1fe617d4045401580120224375800f012e00ac00c80951ffa07d4844807700a603e408188cc801300ec0048e6505d60342005c0fb00ad002600a804b001200ec0688183002a061c0ec800b0026044c025800f000611940278b3f1ef6204c1918aa4809f012c08a803f00ca04247da40098016004c08980030076003c23286f51cbe1cc409182e70a8e0dbc0048f7b00ee031402b400980264de407b804d001202da00ac00b0026044c001803b225a034417b81390b120e0c0078109009601fa005c0030076003c232800b0b0e012c02781830706034472f80150d92042403f404f801e012c9bc800300760454009804f225a0e0c06882f71cbe04e42a3805d0172021c077811f00a10176007804b007e0134072800c809f1b449bc846500de017407b8aa500ae0764030804e80df004c007804b0da24de40378077014e021c02b86c503b2018403c861100e901be009804b0006119430d81e12766032201dc00f08ca3a2c9da93c900e61284001937903b2255c1c18013016a186c025803b0016161c02781e10b4e209441087a51d4a4394037404f8096004c552804d0182151c2a580a301a500ee02580030c36004c9bc811301be013c0268b3f036a03044098e9f0a8e034c1fd803a809f004c089804e81bf000c5528acf03c20a8c71f800c816b4ed423284a10706003c00980870d8a00fc0018109023e02d201bc383132a00da05bc05d007e1bf432780b70019017e342805f0b89010601b804081af3e3c0348192819303fc41c406980ca029403440c39b42030c04884f510d5030e6d090c9020d02f608c80ec80df0464026400780de3a8c003400180960004244808a816f4de478f8042816b012c340884701621f9c07681a1007d02c63408232815b00342c58613002602ec362804b134901be009806f000602ec3628383008a00d4099861b001a012c058406f800e4c7c310902f0b1e49dc02288a71a5616843054007a112001c00980ba800f001c844806f01ad) (ReplayFast.packedGroup 1 0x64324002800115da000c003800127de001417681d9001a2bc2002c0090022002c18e94870c460a6494686270422)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39925 : (runProg 6 (evenMask 217) (s39925,get4 s39925 0) p39925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h75 h78 h80 h84 h90 h96 h102 h104 h107 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have good : Claims4 f s39925 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z6928,(R u1 Z4 1)⟩,⟨Z943,Z4769,Z943,Z943⟩,⟨Z1876,(R (R Z5408 u90 90) u117 117),Z1876,Z1876⟩,⟨Z2731,Z6142,Z2731,Z2731⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z3979 u20 20) u84 84),Z7101,(R Z188 u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2154,Z5559,Z2154,Z2154⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6364 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4248,Z7337,(R u1 Z392 1)⟩,⟨Z1475,(R (R Z5151 u20 20) u84 84),Z1475,Z1475⟩,⟨Z2310,(R (R Z5734 u102 102) u117 117),Z2310,Z2310⟩,⟨Z3257,(R Z6622 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u14 Z654 14),(R Z4531 u102 102),Z7620,(R u14 Z654 14)⟩,⟨Z1706,Z5270,Z1706,Z1706⟩,⟨(R u104 Z2485 104),Z5960,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3521,(R Z6789 u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3780,(R Z6972 u28 28),(R u65 Z24 65)⟩,⟨Z1051,(R Z4797 u90 90),Z1051,Z1051⟩,⟨(R Z1948 u40 40),Z5449,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6188 u75 75),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u14 Z262 14),Z4023,(R Z7161 u116 116),(R u14 Z262 14)⟩,⟨(R u57 Z1239 57),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,(R Z5656 u102 102),Z2187,Z2187⟩,⟨(R u121 Z3048 121),Z6420,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z470,(R (R Z4299 u90 90) u117 117),(R Z7417 u80 80),Z470⟩,⟨Z1565,(R (R Z5178 u20 20) u84 84),Z1565,Z1565⟩,⟨Z2344,(R Z5764 u117 117),Z2344,Z2344⟩,⟨Z3339,Z6700,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z719 7),Z4624,Z7699,(R u7 Z719 7)⟩,⟨Z1753,Z5301,Z1753,Z1753⟩,⟨Z2581,Z5996,Z2581,Z2581⟩,⟨Z3568,Z6831,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,Z7023,(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),Z4844,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),Z5471,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2908 120),Z6248,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4136 u20 20) u84 84),(R Z7209 u75 75),(R u7 Z316 7)⟩,⟨Z1341,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1341,Z1341⟩,⟨Z2254,(R Z5683 u117 117),Z2254,Z2254⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6488 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z550,Z4343,(R (R Z7477 u80 80) u116 116),Z550⟩,⟨Z1591,(R (R Z5204 u90 90) u117 117),Z1591,Z1591⟩,⟨(R u126 Z2380 126),Z5822,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R Z6729 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z825 1),(R Z4677 u117 117),Z7800,(R u1 Z825 1)⟩,⟨(R u107 Z1793 107),(R Z5355 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2619,Z6032,Z2619,Z2619⟩,⟨Z3611,(R Z6867 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z7068 u80 80),Z88⟩,⟨(R u7 Z1132 7),Z4867,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),Z5524,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2950 121),(R Z6308 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4182 u20 20) u84 84),(R Z7280 u75 75),(R u71 Z333 71)⟩,⟨(R Z1391 u75 75),(R (R Z5131 u20 20) u84 84),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 Z2274 107),Z5707,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3204 126),(R Z6568 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z597 u75 75) u80 80),(R Z4469 u102 102),(R Z7568 u28 28),(R (R Z597 u75 75) u80 80)⟩,⟨(R u1 Z1663 1),Z5250,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,(R Z5858 u117 117),Z2435,Z2435⟩,⟨Z3458,(R Z6758 u75 75),Z3458,Z3458⟩⟩,⟨⟨Z882,Z4731,Z882,Z882⟩,⟨Z1838,(R Z5375 u90 90),Z1838,Z1838⟩,⟨Z2659,(R Z6094 u116 116),Z2659,Z2659⟩,⟨Z3671,Z6897,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R (R Z6936 u28 28) u80 80),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z4777,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,(R Z5417 u90 90),Z1893,Z1893⟩,⟨Z2741,Z6158,Z2741,Z2741⟩⟩,⟨⟨(R Z192 u84 84),Z3990,Z7122,(R Z192 u84 84)⟩,⟨Z1182,(R (R Z5063 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2162,Z5564,Z2162,Z2162⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6376,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4260 u90 90),(R Z7358 u28 28),(R u65 Z418 65)⟩,⟨Z1485,(R (R Z5156 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2319,(R (R Z5739 u102 102) u117 117),Z2319,Z2319⟩,⟨(R Z3261 u128 128),Z6638,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4547 u102 102),Z7639,(R u14 Z667 14)⟩,⟨Z1723,Z5275,Z1723,Z1723⟩,⟨(R u57 Z2509 57),(R Z5970 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,Z6800,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,Z6986,(R u65 Z28 65)⟩,⟨(R Z1073 u117 117),(R Z4809 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5454 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,(R Z6202 u75 75),Z2836,Z2836⟩⟩,⟨⟨Z285,Z4042,(R Z7179 u75 75),Z285⟩,⟨(R u57 Z1253 57),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2221 107),(R Z5661 u102 102),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6436,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4308 u90 90),(R Z7437 u80 80),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1577 u32 32),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2348,Z5773,Z2348,Z2348⟩,⟨Z3353,(R Z6712 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),(R Z4636 u117 117),Z7714,(R u7 Z725 7)⟩,⟨(R Z1760 u102 102),(R Z5309 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2586,Z6004,Z2586,Z2586⟩,⟨Z3574,(R Z6837 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R Z7047 u75 75),(R u1 Z45 1)⟩,⟨Z1107,(R Z4849 u102 102),Z1107,Z1107⟩,⟨(R u104 Z2061 104),Z5487,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2938 57),Z6262,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4152 u20 20) u84 84),(R Z7232 u75 75),(R u71 Z320 71)⟩,⟨Z1360,(R (R (R Z5104 u20 20) u84 84) u102 102),Z1360,Z1360⟩,⟨Z2258,(R Z5689 u117 117),Z2258,Z2258⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6502,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z557,Z4350,(R Z7502 u28 28),Z557⟩,⟨Z1598,(R Z5211 u102 102),Z1598,Z1598⟩,⟨Z2403,Z5831,Z2403,Z2403⟩,⟨Z3427,Z6735,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),Z4688,Z7827,(R u65 Z840 65)⟩,⟨(R u107 Z1808 107),(R (R Z5359 u90 90) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2626,Z6048,Z2626,Z2626⟩,⟨Z3633,(R Z6884 u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R Z7074 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z4883,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z5528 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2954 121),(R Z6324 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4187 u20 20) u84 84),(R Z7295 u80 80),(R u7 Z337 7)⟩,⟨(R u96 Z1427 96),(R (R Z5136 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u107 Z2278 107),(R Z5712 u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3208 126),Z6580,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u14 Z606 14),Z4475,(R Z7588 u28 28),(R u14 Z606 14)⟩,⟨(R u1 Z1675 1),(R Z5254 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2440 107),Z5878,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3473,Z6767,Z3473,Z3473⟩⟩,⟨⟨Z897,(R (R Z4753 u20 20) u84 84),Z897,Z897⟩,⟨Z1848,(R Z5380 u90 90),Z1848,Z1848⟩,⟨(R Z2663 u116 116),Z6108,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3677,(R Z6903 u75 75),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R Z6942 u80 80),(R u1 Z16 1)⟩,⟨Z1023,(R Z4784 u90 90),Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R Z5427 u117 117),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2772,Z6166,Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4008 u102 102),(R (R Z7135 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z5068 u20 20) u84 84),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2171,(R Z5573 u117 117),Z2171,Z2171⟩,⟨(R u57 Z3020 57),(R Z6394 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4271 u90 90) u102 102),Z7379,(R u65 Z431 65)⟩,⟨Z1496,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1496,Z1496⟩,⟨Z2326,(R Z5745 u102 102),Z2326,Z2326⟩,⟨Z3320,Z6652,Z3320,Z3320⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4568,Z7654,(R (R u14 Z677 14) u30 30)⟩,⟨Z1731,(R Z5288 u117 117),Z1731,Z1731⟩,⟨(R u121 Z2541 121),Z5978,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z6812,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R Z6997 u28 28),(R u65 Z32 65)⟩,⟨Z1077,(R Z4815 u102 102),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5459 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2850 u56 56),(R Z6220 u75 75),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4124 u20 20) u84 84),(R (R Z7186 u75 75) u116 116),(R (R Z297 u78 78) u102 102)⟩,⟨(R u121 Z1277 121),(R (R Z5088 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2236 107),Z5666,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3092 u64 64),Z6452,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z514,Z4315,(R (R Z7449 u28 28) u80 80),Z514⟩,⟨(R u96 Z1581 96),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5778,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3372,(R Z6716 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4650,(R Z7750 u28 28),(R (R Z754 u75 75) u80 80)⟩,⟨(R Z1764 u102 102),(R Z5317 u90 90),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2607 u116 116),Z6018,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3591,(R Z6844 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,Z7056,(R u65 Z65 65)⟩,⟨Z1118,(R Z4857 u102 102),Z1118,Z1118⟩,⟨(R u104 Z2074 104),Z5492,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z2942 57),Z6280,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4164 u20 20) u84 84),(R (R Z7253 u28 28) u75 75),(R u71 Z325 71)⟩,⟨Z1369,(R (R Z5109 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2262,(R Z5694 u117 117),Z2262,Z2262⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6524,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z586,Z4384,(R Z7520 u116 116),Z586⟩,⟨(R u96 Z1637 96),(R Z5218 u117 117),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2417,(R Z5839 u117 117),Z2417,Z2417⟩,⟨Z3445,Z6744,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),Z4702,(R Z7849 u116 116),(R u65 Z849 65)⟩,⟨Z1821,(R (R Z5365 u90 90) u102 102),Z1821,Z1821⟩,⟨Z2634,(R Z6064 u28 28),Z2634,Z2634⟩,⟨Z3644,Z6888,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3880,(R (R Z7080 u80 80) u116 116),Z141⟩,⟨(R u7 Z1148 7),Z4888,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5535 u102 102),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2958 121),(R (R Z6342 u80 80) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4211 u102 102),(R Z7301 u80 80),(R u71 Z361 71)⟩,⟨Z1447,(R (R (R Z5141 u20 20) u84 84) u102 102),Z1447,Z1447⟩,⟨Z2283,(R Z5725 u102 102),Z2283,Z2283⟩,⟨Z3228,(R Z6596 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z641,Z4494,(R Z7593 u28 28),Z641⟩,⟨(R u65 Z1692 65),(R Z5260 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2446 107),Z5906,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3498,Z6772,Z3498,Z3498⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4760 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1855 104),(R Z5395 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2669,Z6118,Z2669,Z2669⟩,⟨Z3710,(R (R Z6915 u75 75) u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z6955,(R u65 Z20 65)⟩,⟨Z1044,(R Z4791 u90 90),Z1044,Z1044⟩,⟨(R Z1923 u117 117),Z5444,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2789 62),(R (R Z6176 u75 75) u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4018,Z7154,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2180,(R Z5583 u117 117),Z2180,Z2180⟩,⟨(R u57 Z3033 57),Z6408,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4283 u90 90),(R Z7403 u80 80),(R u14 Z452 14)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5173 u20 20) u84 84),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2334,(R Z5752 u102 102),Z2334,Z2334⟩,⟨Z3326,Z6672,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),Z4583,Z7674,(R u7 Z710 7)⟩,⟨Z1740,Z5296,Z1740,Z1740⟩,⟨(R Z2556 u117 117),Z5986,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3550,(R Z6819 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,Z7009,(R u1 Z36 1)⟩,⟨Z1083,Z4839,Z1083,Z1083⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5466,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u120 Z2859 120),(R Z6232 u75 75),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4130 u20 20) u84 84),(R (R Z7198 u75 75) u80 80),(R u7 Z305 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5094 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 (R Z2240 u75 75) 107),Z5671,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨Z3107,Z6468,Z3107,Z3107⟩⟩,⟨⟨(R Z519 u43 43),Z4330,(R Z7468 u80 80),(R Z519 u43 43)⟩,⟨(R u96 Z1585 96),(R Z5198 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2365 62),(R Z5785 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,(R Z6721 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z811,Z4666,Z7778,Z811⟩,⟨Z1788,(R Z5328 u90 90),Z1788,Z1788⟩,⟨(R Z2612 u116 116),Z6028,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3596,Z6859,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,Z7062,(R u65 Z69 65)⟩,⟨Z1126,Z4862,Z1126,Z1126⟩,⟨Z2083,(R Z5504 u117 117),Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R Z6294 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4171 u20 20) u84 84),(R Z7272 u75 75),(R u71 Z329 71)⟩,⟨Z1378,(R (R Z5114 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u107 Z2270 107),Z5700,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6538 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z4415,Z7548,(R (R Z593 u75 75) u80 80)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5233,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2430,(R Z5849 u117 117),Z2430,Z2430⟩,⟨Z3452,(R (R Z6749 u75 75) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z856 65),(R Z4715 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R (R (R Z5369 u90 90) u102 102) u117 117),Z1828,Z1828⟩,⟨Z2655,Z6076,Z2655,Z2655⟩,⟨Z3651,Z6892,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3884,Z7087,(R Z165 u20 20)⟩,⟨(R u71 Z1163 71),Z4897,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2140,(R Z5541 u102 102),Z2140,Z2140⟩,⟨(R u121 Z2962 121),Z6352,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4234,Z7314,(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1469 u30 30),(R (R (R Z5146 u20 20) u84 84) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2295,(R Z5730 u102 102),Z2295,Z2295⟩,⟨(R Z3232 u64 64),Z6608,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4516 u102 102),Z7599,(R Z649 u78 78)⟩,⟨(R u65 Z1700 65),(R (R Z5264 u102 102) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5942,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3505,(R (R Z6783 u28 28) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z917,(R (R (R Z4764 u20 20) u84 84) u117 117),Z917,Z917⟩,⟨(R Z1868 u116 116),(R Z5403 u90 90),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6132 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3725,(R Z6922 u28 28),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R Z6930 u116 116),(R u1 Z5 1)⟩,⟨Z958,Z4772,Z958,Z958⟩,⟨Z1879,(R Z5411 u90 90),Z1879,Z1879⟩,⟨Z2735,Z6144,Z2735,Z2735⟩⟩,⟨⟨Z189,(R (R Z3980 u20 20) u84 84),Z7107,Z189⟩,⟨(R u71 Z1172 71),(R (R Z5059 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,Z5560,Z2157,Z2157⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6368,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4252,Z7346,(R u1 Z398 1)⟩,⟨Z1476,(R (R Z5152 u20 20) u84 84),Z1476,Z1476⟩,⟨Z2313,(R Z5736 u102 102),Z2313,Z2313⟩,⟨(R Z3258 u128 128),Z6626,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4534 u102 102),Z7622,(R u14 Z656 14)⟩,⟨Z1712,Z5271,Z1712,Z1712⟩,⟨(R u104 Z2491 104),(R Z5962 u75 75),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3522,(R (R Z6791 u80 80) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,Z6976,(R u65 Z25 65)⟩,⟨Z1054,(R Z4798 u90 90),Z1054,Z1054⟩,⟨Z1949,(R Z5450 u117 117),Z1949,Z1949⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6192 u75 75),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u14 Z265 14),Z4028,(R Z7168 u116 116),(R u14 Z265 14)⟩,⟨(R u57 Z1242 57),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,(R Z5657 u102 102),Z2188,Z2188⟩,⟨(R u121 Z3055 121),Z6424,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z481,(R (R Z4300 u90 90) u117 117),(R Z7419 u80 80),Z481⟩,⟨Z1566,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1566,Z1566⟩,⟨Z2345,Z5768,Z2345,Z2345⟩,⟨Z3341,(R Z6702 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),Z4627,(R Z7703 u116 116),(R u7 Z720 7)⟩,⟨Z1754,Z5302,Z1754,Z1754⟩,⟨Z2582,Z5998,Z2582,Z2582⟩,⟨Z3569,Z6832,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R Z7025 u116 116),(R u1 Z42 1)⟩,⟨(R Z1102 u30 30),(R Z4845 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2021 71),Z5482,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6252,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4142 u20 20) u84 84),(R (R Z7217 u28 28) u75 75),(R u7 Z317 7)⟩,⟨Z1352,(R (R Z5100 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2255,Z5685,Z2255,Z2255⟩,⟨Z3124,Z6492,Z3124,Z3124⟩⟩,⟨⟨Z551,Z4344,(R (R Z7484 u80 80) u116 116),Z551⟩,⟨Z1592,(R Z5206 u90 90),Z1592,Z1592⟩,⟨(R u126 Z2386 126),(R Z5824 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z6731 u75 75),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z827 1),(R Z4678 u117 117),(R Z7801 u116 116),(R u1 Z827 1)⟩,⟨(R u107 Z1796 107),(R Z5356 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2620,(R Z6036 u75 75),Z2620,Z2620⟩,⟨Z3613,(R Z6872 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R Z7069 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z4877,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2102 57),Z5525,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2951 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R (R Z4183 u20 20) u84 84),(R Z7282 u75 75),Z334⟩,⟨(R Z1392 u75 75),(R (R Z5132 u20 20) u84 84),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u107 Z2275 107),(R Z5709 u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3205 126),Z6570,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z598 u80 80),(R Z4471 u102 102),Z7572,(R Z598 u80 80)⟩,⟨(R u1 Z1666 1),Z5251,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,(R Z5859 u117 117),Z2437,Z2437⟩,⟨Z3469,(R Z6760 u75 75),Z3469,Z3469⟩⟩,⟨⟨(R Z885 u20 20),Z4732,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1843 u40 40),(R Z5376 u90 90),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2660 u116 116),(R Z6096 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3672,Z6898,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R Z6938 u80 80),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),Z4779,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z5419,Z1894,Z1894⟩,⟨Z2743,Z6160,Z2743,Z2743⟩⟩,⟨⟨Z194,Z3991,Z7124,Z194⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5065 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2163,Z5565,Z2163,Z2163⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6380,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4266 u90 90),(R (R Z7360 u28 28) u116 116),(R u65 Z421 65)⟩,⟨Z1487,(R (R Z5165 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2320,(R Z5741 u102 102),Z2320,Z2320⟩,⟨Z3317,Z6644,Z3317,Z3317⟩⟩,⟨⟨(R u14 Z674 14),(R Z4548 u102 102),(R Z7641 u116 116),(R u14 Z674 14)⟩,⟨Z1724,Z5276,Z1724,Z1724⟩,⟨(R u57 Z2512 57),(R Z5972 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,(R Z6808 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,Z6988,(R u65 Z29 65)⟩,⟨(R Z1074 u117 117),Z4811,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5456 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2839,(R Z6204 u75 75),Z2839,Z2839⟩⟩,⟨⟨(R Z294 u78 78),Z4046,(R Z7181 u75 75),(R Z294 u78 78)⟩,⟨(R u57 Z1254 57),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2223 107),(R Z5662 u102 102),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3059 121),Z6440,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4311 u90 90),(R Z7438 u80 80),(R Z490 u90 90)⟩,⟨(R Z1578 u32 32),(R (R Z5185 u20 20) u84 84),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u62 Z2351 62),Z5774,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3355,Z6713,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4644,(R Z7728 u116 116),(R u71 Z745 71)⟩,⟨(R Z1761 u102 102),Z5312,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2593,Z6008,Z2593,Z2593⟩,⟨Z3575,(R Z6840 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R Z7049 u75 75),(R u65 Z62 65)⟩,⟨Z1108,(R Z4852 u102 102),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5488,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z2939 57),Z6264,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4160 u20 20) u84 84),(R Z7242 u75 75),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R (R Z5105 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z5691,Z2259,Z2259⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6508,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z559,Z4362,Z7508,Z559⟩,⟨Z1605,Z5212,Z1605,Z1605⟩,⟨Z2404,(R Z5833 u117 117),Z2404,Z2404⟩,⟨Z3428,Z6740,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z843 65),Z4690,(R Z7828 u116 116),(R u65 Z843 65)⟩,⟨Z1814,(R Z5361 u90 90),Z1814,Z1814⟩,⟨Z2631,Z6052,Z2631,Z2631⟩,⟨Z3635,Z6885,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R Z7075 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),Z4884,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z5530,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),(R Z6328 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4188 u20 20) u84 84),(R (R Z7297 u28 28) u80 80),(R u7 Z339 7)⟩,⟨Z1430,(R (R Z5137 u20 20) u84 84),Z1430,Z1430⟩,⟨Z2279,(R (R Z5713 u102 102) u117 117),Z2279,Z2279⟩,⟨(R u126 Z3209 126),Z6588,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u14 Z609 14),Z4476,(R Z7589 u28 28),(R u14 Z609 14)⟩,⟨(R u1 Z1677 1),Z5256,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2441,Z5883,Z2441,Z2441⟩,⟨Z3488,Z6768,Z3488,Z3488⟩⟩,⟨⟨Z909,(R (R Z4756 u20 20) u84 84),Z909,Z909⟩,⟨(R u104 Z1849 104),(R Z5381 u90 90),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2664 u116 116),(R Z6112 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3679,(R Z6905 u75 75),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,Z6947,(R u1 Z17 1)⟩,⟨Z1032,(R Z4785 u90 90),Z1032,Z1032⟩,⟨(R (R Z1920 u102 102) u117 117),Z5429,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u62 Z2777 62),Z6168,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4010,Z7139,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1212 120),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2173,Z5576,Z2173,Z2173⟩,⟨(R u57 Z3022 57),Z6398,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4274 u90 90),(R Z7381 u116 116),(R Z436 u75 75)⟩,⟨Z1497,(R (R Z5170 u20 20) u84 84),Z1497,Z1497⟩,⟨Z2328,(R Z5746 u102 102),Z2328,Z2328⟩,⟨Z3322,Z6660,Z3322,Z3322⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z4575 u117 117),(R Z7658 u116 116),(R (R u14 Z678 14) u30 30)⟩,⟨Z1734,Z5290,Z1734,Z1734⟩,⟨(R u121 Z2542 121),Z5980,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,Z6814,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,(R (R Z6999 u28 28) u116 116),(R u65 Z33 65)⟩,⟨Z1079,Z4820,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z5460 u102 102) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2856 120),(R Z6224 u75 75),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z7192 u28 28) u75 75) u80 80),(R (R Z298 u78 78) u102 102)⟩,⟨(R u121 Z1279 121),(R (R Z5090 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R Z2237 u75 75) 107),Z5667,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6456 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4316,(R (R (R Z7451 u28 28) u80 80) u116 116),(R Z515 u43 43)⟩,⟨(R u96 Z1582 96),(R (R Z5192 u20 20) u84 84),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2360 62),(R Z5779 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z6717,Z3373,Z3373⟩⟩,⟨⟨(R u14 Z762 14),Z4654,(R (R Z7752 u28 28) u116 116),(R u14 Z762 14)⟩,⟨Z1765,(R Z5320 u90 90),Z1765,Z1765⟩,⟨(R Z2608 u116 116),Z6020,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3593,(R (R Z6846 u28 28) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R Z7058 u28 28),(R u65 Z66 65)⟩,⟨Z1123,(R Z4858 u102 102),Z1123,Z1123⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5495 u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z2943 57),Z6284,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4167 u20 20) u84 84),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u71 Z326 71)⟩,⟨Z1372,(R (R Z5110 u20 20) u84 84),Z1372,Z1372⟩,⟨(R Z2264 u43 43),Z5696,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u62 Z3181 62),(R Z6528 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z587,Z4392,(R Z7525 u28 28),Z587⟩,⟨(R u96 Z1643 96),Z5223,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2423 u43 43),Z5842,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3446,Z6745,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),Z4704,(R Z7851 u116 116),(R u65 Z851 65)⟩,⟨Z1822,(R (R Z5366 u90 90) u102 102),Z1822,Z1822⟩,⟨Z2635,Z6068,Z2635,Z2635⟩,⟨Z3645,Z6889,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3881,(R Z7081 u80 80),(R Z162 u20 20)⟩,⟨(R u7 Z1149 7),Z4889,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z5536 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),(R (R Z6344 u80 80) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4216,(R Z7303 u80 80),(R u71 Z363 71)⟩,⟨Z1459,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1459,Z1459⟩,⟨Z2284,(R Z5726 u102 102),Z2284,Z2284⟩,⟨Z3229,Z6600,Z3229,Z3229⟩⟩,⟨⟨Z644,(R Z4499 u117 117),(R Z7594 u28 28),Z644⟩,⟨(R u65 Z1694 65),(R Z5261 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2451,Z5910,Z2451,Z2451⟩,⟨Z3500,Z6773,Z3500,Z3500⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4761 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1857 104),(R Z5396 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2674,Z6120,Z2674,Z2674⟩,⟨Z3712,Z6918,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R Z6957 u116 116),(R u65 Z21 65)⟩,⟨Z1046,(R Z4792 u90 90),Z1046,Z1046⟩,⟨Z1931,Z5446,Z1931,Z1931⟩,⟨(R u62 Z2790 62),(R Z6178 u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4019,Z7155,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2183,Z5586,Z2183,Z2183⟩,⟨(R u121 Z3045 121),(R Z6410 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4290 u90 90),(R Z7405 u80 80),(R u14 Z453 14)⟩,⟨(R u126 Z1535 126),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,Z5761,Z2336,Z2336⟩,⟨Z3327,(R Z6694 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z713 7),Z4584,(R Z7676 u116 116),(R u7 Z713 7)⟩,⟨Z1741,Z5297,Z1741,Z1741⟩,⟨Z2560,Z5988,Z2560,Z2560⟩,⟨Z3563,Z6822,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,Z7010,(R u1 Z37 1)⟩,⟨Z1086,Z4841,Z1086,Z1086⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5467,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u120 Z2860 120),(R Z6236 u80 80),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4131 u20 20) u84 84),(R (R (R Z7200 u75 75) u80 80) u116 116),(R u7 Z306 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5095 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5680,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6472,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z546,Z4331,(R Z7470 u80 80),Z546⟩,⟨(R u96 Z1586 96),(R Z5200 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5788,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3385,Z6724,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),Z4667,(R Z7780 u116 116),(R u1 Z814 1)⟩,⟨(R Z1789 u43 43),(R Z5338 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,Z6029,Z2613,Z2613⟩,⟨Z3606,(R Z6861 u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,Z7064,(R u65 Z70 65)⟩,⟨Z1127,Z4863,Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R Z5505 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z6296 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4172 u20 20) u84 84),(R Z7274 u75 75),(R u71 Z330 71)⟩,⟨(R Z1388 u75 75),(R (R (R Z5127 u20 20) u84 84) u102 102),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2271 107),Z5701,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3197 126),(R Z6544 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),Z4416,Z7553,(R (R Z594 u75 75) u80 80)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5234,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u107 Z2432 107),Z5852,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3454,(R (R Z6754 u28 28) u75 75),Z3454,Z3454⟩⟩,⟨⟨Z859,(R Z4716 u117 117),Z859,Z859⟩,⟨Z1832,(R (R Z5371 u90 90) u102 102),Z1832,Z1832⟩,⟨Z2656,Z6078,Z2656,Z2656⟩,⟨Z3658,Z6893,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3886,Z7089,(R Z166 u20 20)⟩,⟨(R u71 Z1165 71),(R Z4899 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2147,Z5544,Z2147,Z2147⟩,⟨(R u121 Z2963 121),Z6356,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4239 u117 117),(R Z7322 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1470 u30 30),(R (R (R Z5147 u20 20) u84 84) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2299,(R Z5731 u102 102),Z2299,Z2299⟩,⟨(R Z3233 u64 64),Z6614,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4524 u102 102),Z7612,(R Z650 u78 78)⟩,⟨(R u65 Z1701 65),(R Z5266 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2477 u64 64),Z5950,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3506,(R Z6785 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4766 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R (R Z5404 u90 90) u117 117),Z1871,Z1871⟩,⟨Z2722,Z6134,Z2722,Z2722⟩,⟨Z3727,Z6924,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R Z6932 u80 80),(R u1 Z6 1)⟩,⟨Z961,(R Z4773 u102 102),Z961,Z961⟩,⟨Z1885,(R (R Z5413 u90 90) u117 117),Z1885,Z1885⟩,⟨Z2738,Z6148,Z2738,Z2738⟩⟩,⟨⟨(R Z190 u84 84),(R Z3986 u90 90),Z7112,(R Z190 u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z5061 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,Z5561,Z2159,Z2159⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6370,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4255 u90 90),Z7347,(R u1 Z404 1)⟩,⟨Z1481,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1481,Z1481⟩,⟨Z2316,(R Z5737 u102 102),Z2316,Z2316⟩,⟨(R Z3259 u128 128),Z6628,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4539 u102 102) u117 117),(R Z7628 u116 116),(R u14 Z657 14)⟩,⟨Z1718,Z5272,Z1718,Z1718⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5964 u75 75),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3524,Z6794,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,Z6978,(R u65 Z26 65)⟩,⟨Z1070,Z4803,Z1070,Z1070⟩,⟨(R Z1950 u40 40),Z5452,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z2816 126),(R (R Z6196 u28 28) u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u14 Z267 14),Z4030,(R Z7170 u116 116),(R u14 Z267 14)⟩,⟨(R u57 Z1245 57),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2217 107),(R Z5658 u102 102),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6428,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4306 u90 90),(R Z7427 u80 80),(R (R Z487 u78 78) u90 90)⟩,⟨Z1571,(R (R Z5181 u20 20) u84 84),Z1571,Z1571⟩,⟨Z2346,Z5769,Z2346,Z2346⟩,⟨Z3351,(R Z6704 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),Z4630,Z7706,(R u7 Z722 7)⟩,⟨Z1758,Z5306,Z1758,Z1758⟩,⟨Z2584,Z6000,Z2584,Z2584⟩,⟨Z3570,Z6833,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R Z7032 u116 116),(R u1 Z43 1)⟩,⟨Z1103,Z4847,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5483,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6256 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4148 u20 20) u84 84) u102 102),(R Z7221 u75 75),(R u71 Z318 71)⟩,⟨Z1353,(R (R Z5101 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2256,Z5687,Z2256,Z2256⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6496 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z553,Z4346,(R Z7491 u28 28),Z553⟩,⟨Z1594,(R Z5207 u90 90),Z1594,Z1594⟩,⟨(R (R Z2396 u78 78) u102 102),Z5827,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3424,Z6732,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z828 1),(R Z4679 u117 117),Z7812,(R u1 Z828 1)⟩,⟨(R u107 Z1799 107),(R Z5357 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2622,Z6040,Z2622,Z2622⟩,⟨Z3620,(R Z6879 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R Z7070 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z4881,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5526,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2952 121),(R Z6316 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4184 u20 20) u84 84),(R (R Z7288 u75 75) u116 116),(R u7 Z335 7)⟩,⟨(R Z1393 u75 75),(R (R Z5133 u20 20) u84 84),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u107 Z2276 107),(R Z5710 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3206 126),Z6572,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,Z4473,(R Z7578 u28 28),Z599⟩,⟨(R u1 Z1672 1),Z5252,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2438 107),(R Z5865 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3471,(R (R Z6762 u75 75) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4751 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1845 104),(R Z5377 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2661 u116 116),Z6100,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3674,(R Z6899 u116 116),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R Z6939 u80 80),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),(R Z4780 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1895,Z5423,Z1895,Z1895⟩,⟨Z2744,(R Z6162 u116 116),Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3994,(R Z7131 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5066 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2164,Z5566,Z2164,Z2164⟩,⟨Z3018,Z6386,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R Z4267 u90 90),Z7363,(R u65 Z422 65)⟩,⟨Z1490,(R (R Z5166 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2323,(R Z5742 u102 102),Z2323,Z2323⟩,⟨Z3318,(R Z6646 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4552 u102 102),(R Z7646 u28 28),(R (R u14 Z675 14) u30 30)⟩,⟨Z1726,Z5286,Z1726,Z1726⟩,⟨(R u57 Z2518 57),Z5974,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,Z6810,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R Z6990 u116 116),(R u65 Z30 65)⟩,⟨(R Z1075 u117 117),Z4812,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5457 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2840,(R Z6208 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4121 u20 20) u84 84),(R Z7182 u75 75),(R (R Z295 u78 78) u102 102)⟩,⟨(R u121 Z1274 121),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2226 107),Z5664,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6444 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4312 u90 90),(R (R Z7446 u28 28) u80 80),(R (R Z491 u78 78) u90 90)⟩,⟨Z1579,(R (R Z5186 u20 20) u84 84),Z1579,Z1579⟩,⟨(R u62 Z2354 62),(R Z5775 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3357,(R Z6714 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z4646,(R Z7741 u28 28),(R u71 Z746 71)⟩,⟨Z1762,(R Z5315 u90 90),Z1762,Z1762⟩,⟨Z2596,Z6014,Z2596,Z2596⟩,⟨Z3579,(R Z6841 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3839,(R (R Z7051 u75 75) u116 116),(R u65 Z63 65)⟩,⟨Z1113,(R Z4853 u102 102),Z1113,Z1113⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5489,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z2940 57),Z6268,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4162 u20 20) u84 84),(R (R Z7250 u28 28) u75 75),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R (R Z5107 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2260,Z5692,Z2260,Z2260⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6512,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z561,Z4376,(R Z7510 u116 116),Z561⟩,⟨(R u96 Z1633 96),Z5216,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2409,(R Z5834 u117 117),Z2409,Z2409⟩,⟨Z3430,Z6741,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),Z4691,Z7829,(R u65 Z845 65)⟩,⟨Z1818,(R Z5362 u90 90),Z1818,Z1818⟩,⟨Z2632,Z6056,Z2632,Z2632⟩,⟨Z3641,(R Z6886 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R Z7076 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4885 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5531,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2956 121),(R Z6336 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4192 u90 90),(R Z7299 u80 80),(R u7 Z340 7)⟩,⟨(R u96 Z1439 96),(R (R (R Z5138 u20 20) u84 84) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2280,(R Z5715 u102 102),Z2280,Z2280⟩,⟨(R (R u126 Z3210 126) u128 128),Z6592,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z615,Z4484,(R Z7590 u28 28),Z615⟩,⟨(R u1 Z1678 1),Z5257,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2443,(R Z5886 u75 75),Z2443,Z2443⟩,⟨Z3489,(R Z6769 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4757 u20 20) u84 84) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1851 104),(R Z5390 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2665,Z6114,Z2665,Z2665⟩,⟨Z3707,(R Z6906 u75 75),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z6949 u28 28),(R u1 Z18 1)⟩,⟨Z1038,(R Z4787 u90 90),Z1038,Z1038⟩,⟨(R (R Z1921 u102 102) u117 117),Z5430,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u62 Z2780 62),(R Z6172 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4011,Z7145,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5071 u20 20) u84 84),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2175,(R Z5577 u117 117),Z2175,Z2175⟩,⟨(R u57 Z3029 57),Z6400,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,(R Z4275 u90 90),Z7387,Z440⟩,⟨Z1498,(R (R Z5171 u20 20) u84 84),Z1498,Z1498⟩,⟨Z2330,(R (R Z5748 u102 102) u117 117),Z2330,Z2330⟩,⟨Z3323,Z6664,Z3323,Z3323⟩⟩,⟨⟨Z705,(R Z4576 u117 117),Z7661,Z705⟩,⟨Z1735,Z5292,Z1735,Z1735⟩,⟨(R u121 Z2547 121),Z5982,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,(R Z6816 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,Z7003,(R u65 Z34 65)⟩,⟨Z1080,(R Z4822 u117 117),Z1080,Z1080⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5462 u102 102),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u120 Z2857 120),(R (R Z6226 u75 75) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7195 u75 75) u80 80),(R u7 Z303 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5091 u20 20) u84 84) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 (R Z2238 u75 75) 107),(R Z5668 u117 117),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6460,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4322,(R Z7454 u80 80),(R Z517 u43 43)⟩,⟨(R u96 Z1583 96),(R Z5196 u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u62 Z2362 62),Z5782,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z6719,Z3380,Z3380⟩⟩,⟨⟨(R u14 Z771 14),Z4656,(R (R Z7757 u28 28) u116 116),(R u14 Z771 14)⟩,⟨Z1771,(R Z5321 u90 90),Z1771,Z1771⟩,⟨(R Z2610 u116 116),(R Z6022 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3594,Z6850,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,Z7060,(R u65 Z67 65)⟩,⟨Z1124,Z4860,Z1124,Z1124⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5499 u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z2944 57),(R Z6288 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4168 u20 20) u84 84),(R Z7258 u75 75),(R u71 Z327 71)⟩,⟨Z1374,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1374,Z1374⟩,⟨(R Z2267 u43 43),Z5697,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u62 Z3182 62),Z6532,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z588,(R Z4407 u117 117),(R (R Z7529 u28 28) u116 116),Z588⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5224 u102 102),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2427 u43 43),(R Z5843 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3447,(R Z6746 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z853 65),Z4706,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R (R Z5367 u90 90) u102 102),Z1826,Z1826⟩,⟨Z2651,Z6070,Z2651,Z2651⟩,⟨Z3647,Z6890,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z163,Z3882,Z7083,Z163⟩,⟨(R u71 Z1158 71),(R Z4894 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R (R Z5538 u102 102) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),(R Z6348 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4230,Z7308,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1461,(R (R (R Z5143 u20 20) u84 84) u102 102),Z1461,Z1461⟩,⟨Z2287,(R Z5727 u102 102),Z2287,Z2287⟩,⟨Z3230,Z6602,Z3230,Z3230⟩⟩,⟨⟨(R Z646 u78 78),Z4506,(R (R Z7595 u28 28) u116 116),(R Z646 u78 78)⟩,⟨(R u65 Z1695 65),(R Z5262 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z5918,Z2454,Z2454⟩,⟨Z3501,Z6775,Z3501,Z3501⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4762 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1859,(R Z5398 u90 90),Z1859,Z1859⟩,⟨Z2680,Z6124,Z2680,Z2680⟩,⟨Z3713,Z6920,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R Z6961 u28 28),(R u65 Z22 65)⟩,⟨Z1047,(R Z4793 u90 90),Z1047,Z1047⟩,⟨Z1934,Z5447,Z1934,Z1934⟩,⟨(R u62 Z2792 62),(R Z6180 u75 75),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z247,Z4020,(R Z7156 u116 116),Z247⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2185,(R Z5653 u102 102),Z2185,Z2185⟩,⟨(R u121 Z3046 121),(R Z6412 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z456,(R Z4291 u90 90),(R (R Z7413 u28 28) u80 80),Z456⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5176 u20 20) u84 84),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2339,Z5762,Z2339,Z2339⟩,⟨Z3328,(R Z6695 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),Z4587,(R Z7683 u116 116),(R u7 Z714 7)⟩,⟨Z1746,Z5298,Z1746,Z1746⟩,⟨Z2573,(R Z5990 u28 28),Z2573,Z2573⟩,⟨Z3564,Z6823,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,Z7016,(R u1 Z38 1)⟩,⟨Z1088,Z4842,Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z5468,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2869,Z6240,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4132 u20 20) u84 84),(R Z7203 u75 75),(R u7 Z314 7)⟩,⟨(R Z1312 u28 28),(R (R Z5096 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2242,Z5681,Z2242,Z2242⟩,⟨(R (R Z3119 u116 116) u128 128),Z6480,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z547,Z4332,(R (R Z7472 u80 80) u116 116),Z547⟩,⟨(R u96 Z1588 96),(R Z5202 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5817,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3386,Z6725,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),Z4672,(R Z7792 u116 116),(R u1 Z817 1)⟩,⟨(R Z1790 u43 43),(R Z5339 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2617,Z6030,Z2617,Z2617⟩,⟨Z3609,Z6862,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R Z7066 u116 116),(R u65 Z71 65)⟩,⟨Z1128,(R Z4864 u117 117),Z1128,Z1128⟩,⟨(R u57 Z2091 57),(R Z5521 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2948 57),(R Z6300 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R Z7276 u75 75) u116 116),(R u71 Z331 71)⟩,⟨Z1389,(R (R Z5128 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u107 Z2272 107),(R Z5703 u117 117),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3198 126),(R Z6560 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),Z4418,(R Z7562 u116 116),(R (R Z595 u75 75) u80 80)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5247 u102 102),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u107 Z2433 107),(R Z5853 u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3455,(R Z6756 u75 75),Z3455,Z3455⟩⟩,⟨⟨Z864,(R Z4719 u117 117),Z864,Z864⟩,⟨Z1833,(R (R Z5372 u90 90) u102 102),Z1833,Z1833⟩,⟨Z2657,Z6080,Z2657,Z2657⟩,⟨Z3663,Z6894,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z182,Z3895,Z7091,Z182⟩,⟨(R u71 Z1167 71),(R Z4900 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2149,Z5545,Z2149,Z2149⟩,⟨(R u121 Z2964 121),Z6360,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,(R Z4240 u117 117),Z7325,Z387⟩,⟨(R Z1471 u30 30),(R (R Z5149 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2304,(R Z5732 u102 102),Z2304,Z2304⟩,⟨(R Z3234 u64 64),Z6618,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z651,(R Z4528 u102 102),Z7614,Z651⟩,⟨(R u65 Z1703 65),(R Z5267 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5956,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3517,(R Z6786 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4767 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1873,(R Z5406 u90 90),Z1873,Z1873⟩,⟨Z2723,Z6136,Z2723,Z2723⟩,⟨Z3729,Z6925,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R Z6934 u80 80),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z4774,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1888,(R (R Z5414 u90 90) u117 117),Z1888,Z1888⟩,⟨Z2740,Z6154,Z2740,Z2740⟩⟩,⟨⟨(R Z191 u84 84),(R Z3988 u90 90),Z7114,(R Z191 u84 84)⟩,⟨(R u71 Z1175 71),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2161,(R Z5562 u117 117),Z2161,Z2161⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6372,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4259 u90 90),(R Z7356 u28 28),(R u1 Z405 1)⟩,⟨Z1484,(R (R Z5155 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2318,(R Z5738 u102 102),Z2318,Z2318⟩,⟨(R Z3260 u128 128),Z6632,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4546 u102 102),Z7637,(R u14 Z663 14)⟩,⟨Z1720,(R Z5273 u117 117),Z1720,Z1720⟩,⟨Z2507,Z5968,Z2507,Z2507⟩,⟨Z3525,Z6795,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,(R Z6980 u116 116),(R u65 Z27 65)⟩,⟨(R Z1072 u117 117),Z4805,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,Z5453,Z1977,Z1977⟩,⟨Z2825,(R Z6200 u75 75),Z2825,Z2825⟩⟩,⟨⟨Z270,(R Z4036 u117 117),(R Z7172 u116 116),Z270⟩,⟨(R u57 Z1248 57),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2220 107),(R (R Z5659 u102 102) u117 117),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3057 121),Z6434,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4307 u90 90),(R Z7428 u80 80),(R Z488 u78 78)⟩,⟨(R Z1574 u32 32),(R (R Z5182 u20 20) u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2347,Z5772,Z2347,Z2347⟩,⟨Z3352,Z6708,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),Z4632,Z7712,(R u7 Z723 7)⟩,⟨(R Z1759 u102 102),(R Z5308 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2585,Z6002,Z2585,Z2585⟩,⟨Z3572,Z6835,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R (R Z7038 u75 75) u80 80),(R u1 Z44 1)⟩,⟨Z1105,Z4848,Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z5484 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6260,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4150 u20 20) u84 84),(R Z7227 u75 75),(R u71 Z319 71)⟩,⟨Z1358,(R (R Z5103 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2257,Z5688,Z2257,Z2257⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6500,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z555,Z4347,Z7495,Z555⟩,⟨Z1597,Z5210,Z1597,Z1597⟩,⟨Z2401,(R Z5828 u117 117),Z2401,Z2401⟩,⟨Z3425,(R Z6733 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z830 1),Z4686,(R Z7813 u116 116),(R u1 Z830 1)⟩,⟨(R u107 Z1805 107),(R Z5358 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2623,(R Z6044 u80 80),Z2623,Z2623⟩,⟨Z3632,(R Z6883 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R (R Z7072 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z4882,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z5527,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),(R Z6318 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4185 u20 20) u84 84),(R Z7293 u80 80),(R u7 Z336 7)⟩,⟨(R u96 Z1426 96),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u107 Z2277 107),(R Z5711 u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3207 126),Z6576,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u14 Z605 14),Z4474,Z7582,(R u14 Z605 14)⟩,⟨(R u1 Z1674 1),Z5253,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2439 107),(R Z5871 u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3472,(R Z6764 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z889,(R (R (R Z4752 u20 20) u84 84) u90 90),Z889,Z889⟩,⟨Z1846,(R (R Z5378 u90 90) u117 117),Z1846,Z1846⟩,⟨(R Z2662 u116 116),(R Z6104 u75 75),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3675,Z6900,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R Z6940 u80 80),(R u1 Z15 1)⟩,⟨Z969,Z4782,Z969,Z969⟩,⟨Z1897,Z5426,Z1897,Z1897⟩,⟨Z2745,(R Z6164 u116 116),Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3996,(R Z7133 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5067 u20 20) u84 84),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2167,Z5572,Z2167,Z2167⟩,⟨(R u57 Z3019 57),Z6392,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4270 u90 90) u102 102),Z7364,(R u65 Z430 65)⟩,⟨Z1495,(R (R Z5167 u20 20) u84 84),Z1495,Z1495⟩,⟨Z2325,(R (R Z5743 u102 102) u117 117),Z2325,Z2325⟩,⟨Z3319,(R Z6648 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4567,(R (R Z7650 u28 28) u116 116),(R (R u14 Z676 14) u30 30)⟩,⟨Z1729,Z5287,Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z5976,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3533,Z6811,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R Z6995 u28 28),(R u65 Z31 65)⟩,⟨Z1076,Z4814,Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5458 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2848 u56 56),(R Z6212 u75 75),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4123 u20 20) u84 84),(R Z7184 u75 75),(R Z296 u102 102)⟩,⟨(R u121 Z1276 121),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2232 107),Z5665,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3071,Z6448,Z3071,Z3071⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4313,(R (R Z7447 u28 28) u80 80),(R (R Z492 u78 78) u90 90)⟩,⟨(R u96 Z1580 96),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 Z2356 62),Z5777,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3359,Z6715,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z751 71),Z4648,(R (R Z7746 u28 28) u116 116),(R u71 Z751 71)⟩,⟨(R Z1763 u102 102),(R (R Z5316 u90 90) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2605,Z6016,Z2605,Z2605⟩,⟨Z3589,(R Z6842 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z7054,(R u65 Z64 65)⟩,⟨Z1114,(R (R Z4855 u102 102) u117 117),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5490 u117 117),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z2941 57),Z6272,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4163 u20 20) u84 84),(R (R Z7251 u28 28) u75 75),(R u71 Z324 71)⟩,⟨Z1368,(R (R Z5108 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2261,Z5693,Z2261,Z2261⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6520,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z564,Z4383,Z7518,Z564⟩,⟨(R u96 Z1634 96),Z5217,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2415,Z5838,Z2415,Z2415⟩,⟨Z3443,Z6742,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z847 65),Z4692,(R Z7838 u116 116),(R u65 Z847 65)⟩,⟨Z1820,(R (R Z5363 u90 90) u102 102),Z1820,Z1820⟩,⟨Z2633,Z6060,Z2633,Z2633⟩,⟨Z3642,Z6887,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R Z7078 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),Z4887,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5534 u102 102),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2957 121),(R Z6340 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4205,(R Z7300 u80 80),(R u7 Z342 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5140 u20 20) u84 84) u102 102),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2281,(R Z5716 u102 102),Z2281,Z2281⟩,⟨Z3211,(R Z6594 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z625,Z4492,(R Z7591 u28 28),Z625⟩,⟨(R u65 Z1689 65),(R Z5258 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2444 107),Z5898,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3491,Z6770,Z3491,Z3491⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4758 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1853,(R Z5391 u90 90),Z1853,Z1853⟩,⟨Z2668,Z6116,Z2668,Z2668⟩,⟨Z3708,(R Z6911 u75 75),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,Z6953,(R u65 Z19 65)⟩,⟨Z1041,(R Z4789 u90 90),Z1041,Z1041⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5443 u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u62 Z2781 62),(R (R Z6174 u75 75) u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4012,(R Z7150 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1222 96),(R (R Z5072 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2177,Z5580,Z2177,Z2177⟩,⟨(R u57 Z3031 57),Z6404,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4276 u90 90),(R Z7393 u116 116),(R u14 Z446 14)⟩,⟨Z1499,(R (R Z5172 u20 20) u84 84),Z1499,Z1499⟩,⟨Z2332,(R (R Z5749 u102 102) u117 117),Z2332,Z2332⟩,⟨Z3325,(R Z6668 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z707 7),Z4582,Z7667,(R u7 Z707 7)⟩,⟨Z1736,(R Z5294 u117 117),Z1736,Z1736⟩,⟨(R u121 Z2548 121),Z5984,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,Z6818,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3808,(R Z7007 u116 116),Z35⟩,⟨Z1082,(R Z4838 u102 102),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5463 u102 102),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u120 Z2858 120),(R (R Z6228 u75 75) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R Z7196 u75 75) u80 80),(R u7 Z304 7)⟩,⟨(R Z1282 u90 90),(R (R Z5092 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 (R Z2239 u75 75) 107),Z5670,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6464,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4326 u102 102),(R Z7455 u80 80),(R Z518 u43 43)⟩,⟨(R u96 Z1584 96),(R (R Z5197 u90 90) u102 102),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5784 u117 117),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3382,Z6720,Z3382,Z3382⟩⟩,⟨⟨(R Z783 u32 32),(R Z4660 u117 117),(R (R Z7764 u28 28) u116 116),(R Z783 u32 32)⟩,⟨(R Z1787 u43 43),(R Z5325 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2611,(R Z6024 u116 116),Z2611,Z2611⟩,⟨Z3595,Z6856,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z7061,(R u65 Z68 65)⟩,⟨Z1125,Z4861,Z1125,Z1125⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5502,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u57 Z2945 57),Z6292,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4170 u20 20) u84 84),(R Z7259 u75 75),(R u71 Z328 71)⟩,⟨Z1376,(R (R Z5113 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u107 Z2269 107),(R Z5698 u117 117),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 Z3191 62),(R Z6536 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z592,(R Z4408 u117 117),Z7533,Z592⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5231 u117 117),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u107 Z2428 107),Z5846,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3451,(R Z6748 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),Z4708,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R (R Z5368 u90 90) u102 102),Z1827,Z1827⟩,⟨Z2652,Z6074,Z2652,Z2652⟩,⟨Z3649,(R Z6891 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3883,Z7084,(R Z164 u20 20)⟩,⟨(R u71 Z1161 71),Z4896,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z5540 u102 102),Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z6350,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4233,Z7309,(R u71 Z366 71)⟩,⟨Z1464,(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),Z1464,Z1464⟩,⟨Z2294,(R (R Z5728 u102 102) u117 117),Z2294,Z2294⟩,⟨Z3231,Z6606,Z3231,Z3231⟩⟩,⟨⟨(R Z647 u78 78),Z4512,(R Z7596 u28 28),(R Z647 u78 78)⟩,⟨(R u65 Z1698 65),(R Z5263 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z5930,Z2461,Z2461⟩,⟨Z3503,(R Z6777 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4763 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1862 104),(R Z5401 u90 90),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6126,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3715,Z6921,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,Z6965,(R u65 Z23 65)⟩,⟨Z1049,(R Z4794 u90 90),Z1049,Z1049⟩,⟨(R Z1945 u40 40),Z5448,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2795 u56 56),(R Z6184 u75 75),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z259,Z4022,Z7159,Z259⟩,⟨Z1235,(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),Z1235,Z1235⟩,⟨Z2186,(R Z5655 u102 102),Z2186,Z2186⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6416,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4294 u90 90),(R Z7416 u80 80),(R u14 Z459 14)⟩,⟨Z1553,(R (R Z5177 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2342,Z5763,Z2342,Z2342⟩,⟨Z3337,(R Z6696 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),Z4623,(R Z7691 u28 28),(R u7 Z716 7)⟩,⟨Z1752,(R Z5299 u117 117),Z1752,Z1752⟩,⟨Z2576,(R Z5992 u28 28),Z2576,Z2576⟩,⟨Z3566,Z6825,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R Z7020 u116 116),(R u1 Z39 1)⟩,⟨Z1089,Z4843,Z1089,Z1089⟩,⟨(R u71 Z2018 71),(R Z5469 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2877 u117 117),Z6244,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4135 u20 20) u84 84),(R Z7204 u75 75),(R u7 Z315 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5097 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2253,Z5682,Z2253,Z2253⟩,⟨(R Z3120 u128 128),Z6484,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z548,Z4339,(R Z7476 u80 80),Z548⟩,⟨(R u96 Z1589 96),(R Z5203 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u126 Z2377 126),(R Z5819 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,Z6727,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),Z4674,Z7799,(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R Z5353 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2618,Z6031,Z2618,Z2618⟩,⟨Z3610,Z6865,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z87,Z3866,Z7067,Z87⟩,⟨Z1129,Z4866,Z1129,Z1129⟩,⟨(R u57 Z2093 57),Z5522,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2949 121),(R Z6304 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7279 u75 75),(R u71 Z332 71)⟩,⟨(R Z1390 u75 75),(R (R Z5130 u20 20) u84 84),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2273 107),(R Z5704 u117 117),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3199 126),(R (R Z6562 u28 28) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z596 u75 75),Z4420,Z7563,(R Z596 u75 75)⟩,⟨Z1659,Z5248,Z1659,Z1659⟩,⟨(R u107 Z2434 107),Z5856,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3456,(R Z6757 u75 75),Z3456,Z3456⟩⟩,⟨⟨Z873,Z4730,Z873,Z873⟩,⟨Z1834,(R Z5374 u90 90),Z1834,Z1834⟩,⟨Z2658,Z6092,Z2658,Z2658⟩,⟨Z3670,Z6895,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z185,(R (R Z3978 u20 20) u84 84),(R Z7097 u28 28),Z185⟩,⟨(R u71 Z1169 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,(R Z5547 u117 117),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4247,Z7326,(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),(R (R Z5150 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2308,(R Z5733 u102 102),Z2308,Z2308⟩,⟨(R Z3235 u64 64),Z6620,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4530 u102 102),(R Z7616 u116 116),(R u14 Z653 14)⟩,⟨(R u65 Z1704 65),Z5269,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2482 104),Z5958,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3519,(R Z6787 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R Z942 u20 20),(R Z4768 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1874,(R Z5407 u90 90),Z1874,Z1874⟩,⟨Z2729,Z6138,Z2729,Z2729⟩,⟨Z3733,Z6926,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39925 ok39925)
