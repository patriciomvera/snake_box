import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s26367 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863185889493046) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 8412697182392592056374) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 7453223277486374420500) (lf 127007486189767) (lf 127007486189767)) (lf 129207784521898)) (node (node (lf 106507) (lf 1117021359777448042) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 8855392024062220468288) (lf 3154468903) (lf 3154468903)) (node (lf 13758922892) (lf 7453232291282698944544) (lf 13758922892) (lf 13758922892)) (lf 2023635)) (node (node (lf 1812127763) (lf 136353669906516) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 8855473095452583051340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256201) (lf 8781560002974881234992) (lf 6510256201) (lf 6510256201)) (lf 3244303)) (node (node (lf 17594132414476) (lf 8634031075386093895708) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356162593) (lf 7453160220494521352200) (lf 35738356162593) (lf 35738356162593)) (lf 15369789603) (lf 3260753))) (node (node (node (lf 1335429) (lf 1026922976333217803) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 8855473083357955145782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 909808493958610964) (lf 44535120437257) (lf 44535120437257)) (lf 69826438291535)) (node (node (lf 7526974222789667537028) (lf 109963377180726) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446959) (lf 9371981922920320254016) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845519) (lf 7453250307880231714852) (lf 16040845519) (lf 16040845519)) (lf 16712130743)) (node (node (lf 46731190509573) (lf 128658162139236) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824107) (lf 9371972926716181774420) (lf 12550824107) (lf 12550824107)) (node (lf 122610245001371) (lf 8191264200311683235902) (lf 122610245001371) (lf 122610245001371)) (lf 3162395)) (node (node (lf 4228128799) (lf 8855464061865049227292) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 8191264170624869285896) (lf 5033746499) (lf 5033746499)) (lf 15369781412) (lf 3162479))) (node (node (node (lf 2483134469) (lf 1144024265844047944) (lf 2483134469) (lf 2483134469)) (node (lf 12416491657) (lf 9371846811632964010042) (lf 12416491657) (lf 12416491657)) (node (lf 50032947060803) (lf 909809593470238742) (lf 50032947060803) (lf 50032947060803)) (lf 131407411994799)) (node (node (lf 1433745) (lf 128655343566906) (lf 1433745) (lf 1433745)) (node (lf 417811) (lf 9150566955237920948296) (lf 417811) (lf 417811)) (node (lf 6107586627) (lf 855785095410728998) (lf 6107586627) (lf 6107586627)) (lf 69826908110942)) (node (node (lf 1252030385236402182) (lf 7527091322972686172188) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 69823350956087) (lf 8634103167064992415834) (lf 69823350956087) (lf 69823350956087)) (lf 123710025195679) (lf 3309863)) (node (node (lf 14966579351) (lf 8633913996089433210934) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 6272613637970259607564) (lf 112713432342723) (lf 112713432342723)) (lf 131407143297191) (lf 14228217940))) (node (node (node (lf 581639) (lf 1144030862913814612) (lf 581639) (lf 581639)) (node (lf 1053944579064422538) (lf 7822320312737077985344) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8634058123378647646346) (lf 7231889373497756303386) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 62129789796432)) (node (node (lf 5435957261) (lf 128656283091016) (lf 5435957261) (lf 5435957261)) (node (lf 531458844581576742) (lf 9150639012831959007304) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14295908500) (lf 101166478917674) (lf 14295908500) (lf 14295908500)) (lf 3252619)) (node (node (lf 120407194837147) (lf 8486367050803601473564) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200686117039) (lf 8634112179761805312100) (lf 140200686117039) (lf 140200686117039)) (lf 53332622835744) (lf 3178821)) (node (node (lf 864779649745649808) (lf 8855337975369133785142) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7822338331541218279556) (lf 909804095912099852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66528037642313) (lf 954848891969896476)))) (node (node (node (node (lf 548869) (lf 1008906378532012043) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 8412724203990356328502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 7453232284685629177876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826572574827)) (node (node (lf 1155211) (lf 1144050654123114616) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 8412697187890150195264) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 855785095008075808) (lf 6376005711) (lf 6376005711)) (lf 1728691)) (node (node (lf 12013707411) (lf 126458467762266) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 8412697198885266473044) (lf 16711688377) (lf 16711688377)) (node (lf 189122443116616) (lf 104465953521726) (lf 189122443116616) (lf 189122443116616)) (lf 3178773)) (node (node (lf 88521223397517) (lf 8412697168098940895260) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575601) (lf 828753600028393480) (lf 12953575601) (lf 12953575601)) (lf 15772442819) (lf 3227993))) (node (node (node (lf 1335435) (lf 1116994971498381370) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 7822284280641524072506) (lf 15503581351) (lf 15503581351)) (node (lf 7047094345) (lf 6051225692985136201750) (lf 7047094345) (lf 7047094345)) (lf 110621361578709332299202606)) (node (node (lf 139275) (lf 125356540198966) (lf 139275) (lf 139275)) (node (lf 11216124835161333678096) (lf 9371864833728054919240) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750395977) (lf 101166076461092) (lf 53331750395977) (lf 53331750395977)) (lf 2023655)) (node (node (lf 117108525670547) (lf 128658296356966) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276699) (lf 9371981933915436531796) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410617757850) (lf 8781650089261079969866) (lf 120410617757850) (lf 120410617757850)) (lf 3293467)) (node (node (lf 6375596059) (lf 8855473069064303984668) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 6272559594774731063308) (lf 14161584323) (lf 14161584323)) (lf 1892455) (lf 3342703))) (node (node (node (lf 10000343173) (lf 1053954472319729740) (lf 10000343173) (lf 10000343173)) (node (lf 101166211170440) (lf 8412697184591615311930) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291179273090748661770) (lf 6051252716781923729434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773452463)) (node (node (lf 1695883) (lf 109964048269376) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 8855446071655795523656) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 101166210482214) (lf 14295916691) (lf 14295916691)) (lf 140204310388959)) (node (node (lf 12282159251) (lf 8486322014807327686684) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148511) (lf 9150639022727563657306) (lf 34638576148511) (lf 34638576148511)) (lf 140202833862863) (lf 3244331)) (node (node (lf 35736342732817) (lf 7379562420672666271798) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907840311491) (lf 7453232280287582666764) (lf 125907840311491) (lf 125907840311491)) (lf 1108012517094375590) (lf 15033524320))) (node (node (node (lf 1630343) (lf 1053962166686400523) (lf 1630343) (lf 1630343)) (node (lf 3288686605) (lf 8486403099391829803072) (lf 3288686605) (lf 3288686605)) (node (lf 44535388921869) (lf 828759098794573850) (lf 44535388921869) (lf 44535388921869)) (lf 1974510)) (node (node (lf 3288604689) (lf 116561923440716) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 9372062992111659581512) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005383) (lf 909820588586516522) (lf 14967005383) (lf 14967005383)) (lf 3211529)) (node (node (lf 120409073901723) (lf 8265042150715703230492) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866551) (lf 9150639028225121796196) (lf 140200551866551) (lf 140200551866551)) (lf 15101313184) (lf 3342661)) (node (node (lf 1008911880453079184) (lf 8265060179407863906358) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172896167501956) (lf 6051225691885624573972) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 61030076604459) (lf 1026906483658555403)))) (node (node (node (node (lf 548875) (lf 1053942377691824182) (lf 548875) (lf 548875)) (node (lf 827429) (lf 9150593966940080570422) (lf 827429) (lf 827429)) (node (lf 5436416071) (lf 7453277320681902964756) (lf 5436416071) (lf 5436416071)) (lf 62129856897103)) (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 8486511185782886891584) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 7453367399271520305184) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 14161207443) (lf 139652607492186) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 8486511196778003169364) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 108864000032838) (lf 52232909840411) (lf 52232909840411)) (lf 3293461)) (node (node (lf 88521223348365) (lf 8412724189696705167388) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 909828288926007304) (lf 106115691323553) (lf 106115691323553)) (lf 57731139264549) (lf 3244383))) (node (node (node (lf 1597603) (lf 1144019866924613643) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 9150449853951027707962) (lf 11879637157) (lf 11879637157)) (node (lf 110514274869385) (lf 7453223278585886048278) (lf 110514274869385) (lf 110514274869385)) (lf 132507192090799)) (node (node (lf 253963) (lf 136351656640566) (lf 253963) (lf 253963)) (node (lf 16174817457) (lf 8486457146985404858440) (lf 16174817457) (lf 16174817457)) (node (lf 101553310987325458780586000) (lf 909817290051633188) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121147497)) (node (node (lf 116558702747794) (lf 131957099724906) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581243) (lf 9372026969911710318676) (lf 1581243) (lf 1581243)) (lf 69825498701915) (lf 3244321)) (node (node (lf 10805829787) (lf 9371999917527620468764) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 5682272791614206427148) (lf 15235375299) (lf 15235375299)) (lf 65427989127239) (lf 100064886702087))) (node (node (node (lf 11074117765) (lf 981901276328181844) (lf 11074117765) (lf 11074117765)) (node (lf 3959775267) (lf 8486511182484352008250) (lf 3959775267) (lf 3959775267)) (node (lf 120410282221763) (lf 6125057707475405668378) (lf 120410282221763) (lf 120410282221763)) (lf 9372026984762365821102)) (node (node (lf 1433759) (lf 128655746220096) (lf 1433759) (lf 1433759)) (node (lf 409636) (lf 8855464086054305038408) (lf 409636) (lf 409636)) (node (lf 14698569923) (lf 7453340380972290916390) (lf 14698569923) (lf 14698569923)) (lf 140204243271870)) (node (node (lf 32437673631771) (lf 9371765730346996776988) (lf 32437673631771) (lf 32437673631771)) (node (lf 96114251527134608856825886) (lf 8855464099248444571744) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 17114587343) (lf 3211569)) (node (node (lf 87046201075363972919820304) (lf 8486367065097252634678) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713432342661) (lf 855785093665898508) (lf 112713432342661) (lf 112713432342661)) (lf 66527500755045) (lf 15435874315))) (node (node (node (lf 9740205138888510980100) (lf 1144034161448697946) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3221569548) (lf 7822338327135587500096) (lf 3221569548) (lf 3221569548)) (node (lf 43985633099788) (lf 7453340374375221149722) (lf 43985633099788) (lf 43985633099788)) (lf 1974448)) (node (node (lf 10805715085) (lf 131955086458956) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841239) (lf 8855392030659290234956) (lf 105015642841239) (lf 105015642841239)) (node (lf 14966907031) (lf 855785096081817648) (lf 14966907031) (lf 14966907031)) (lf 3326217)) (node (node (lf 8043618172539944263818) (lf 9150485866255372320796) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200551833759) (lf 9372063007504822370404) (lf 140200551833759) (lf 140200551833759)) (lf 7181475939) (lf 3260743)) (node (node (lf 2885984291) (lf 8043735279319965663286) (lf 2885984291) (lf 2885984291)) (node (lf 56630151012419) (lf 8781343814799604269076) (lf 56630151012419) (lf 56630151012419)) (lf 58830449360938) (lf 1116978478823964700)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864793387331960843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8855464076158700388406) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 999900282278887444) (lf 4899528713) (lf 4899528713)) (lf 69826438324327)) (node (node (lf 112709673787525) (lf 136349911810076) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 8634103152771341254720) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 909815092638990368) (lf 14966972619) (lf 14966972619)) (lf 7986798647)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (node (lf 34088820228122) (lf 8486529211176512684116) (lf 34088820228122) (lf 34088820228122)) (node (lf 50033282596890) (lf 111063023288394) (lf 50033282596890) (lf 50033282596890)) (lf 3227927)) (node (node (lf 720662262378037388) (lf 9150593952646429409308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194036617376) (lf 7453376393276635529224) (lf 869299194036617376) (lf 869299194036617376)) (lf 55531914428452) (lf 3211625))) (node (node (node (lf 1409359877) (lf 1053952273296474184) (lf 1409359877) (lf 1409359877)) (node (lf 11879637129) (lf 8412616119798322495546) (lf 11879637129) (lf 11879637129)) (node (lf 110514207752328) (lf 7453250300183650320406) (lf 110514207752328) (lf 110514207752328)) (lf 140203907735759)) (node (node (lf 647199) (lf 116560715481146) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 9371900862525073948744) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 828755801064947750) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16712122552)) (node (node (lf 1237015) (lf 139654620758136) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8634085152666482901082) (lf 1564735) (lf 1564735)) (lf 105785658228184424664121374) (lf 3162407)) (node (node (lf 10671579287) (lf 8043618185729653817398) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 6272586616372495335436) (lf 55531042086981) (lf 55531042086981)) (lf 61029808136231) (lf 12885426183))) (node (node (node (lf 13221798021) (lf 1053958868151468043) (lf 13221798021) (lf 13221798021)) (node (lf 129205167055019) (lf 9371972912422530613306) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314768067) (lf 6272640667264605274138) (lf 129207314768067) (lf 129207314768067)) (lf 62129856913489)) (node (node (lf 1187857) (lf 116561655005256) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 8855473093253559795784) (lf 1499191) (lf 1499191)) (node (lf 5704818709) (lf 8781559997477323096102) (lf 5704818709) (lf 5704818709)) (lf 3162371)) (node (node (lf 85231410240267290920763402) (lf 9371783744745506291740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117051) (lf 9371981940512506298464) (lf 140200686117051) (lf 140200686117051)) (lf 6510338129) (lf 3244351)) (node (node (lf 106113677893777) (lf 8043681236124437119030) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377247941) (lf 7231979437793722482700) (lf 125908377247941) (lf 125908377247941)) (lf 66527500755017) (lf 16644137080))) (node (node (node (lf 13490004101) (lf 1117015862219309152) (lf 13490004101) (lf 13490004101)) (node (lf 3288719403) (lf 8265096213702441074752) (lf 3288719403) (lf 3288719403)) (node (lf 13758972100) (lf 8191264180520473935898) (lf 13758972100) (lf 13758972100)) (lf 811059)) (node (node (lf 11879587985) (lf 125358553464916) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 8634103159368411021388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254830104726) (lf 7453376415266868084784) (lf 135254830104726) (lf 135254830104726)) (lf 3260685)) (node (node (lf 18143888236557) (lf 8855355975473992138780) (lf 18143888236557) (lf 18143888236557)) (node (lf 9371810785588751483038) (lf 9372063010803357253738) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 7181459491) (lf 3195211)) (node (node (lf 11476967587) (lf 8634031089679745056822) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 8781370836397368541204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 129207851638955) (lf 900819990092513334))))) (node (node (node (node (node (lf 90117) (lf 981884780365135883) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 8486484158687564480566) (lf 15235080355) (lf 15235080355)) (node (lf 15503794375) (lf 738671708118220820) (lf 15503794375) (lf 15503794375)) (lf 1071985919098699946)) (node (node (lf 221195) (lf 1144042956669141003) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 9150539929242110165056) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 747685504442744864) (lf 1695823) (lf 1695823)) (lf 2023603)) (node (node (lf 5570256915) (lf 139652204838996) (lf 5570256915) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 9150621000632472748108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967253) (lf 1071953475720249392) (lf 8120967253) (lf 8120967253)) (lf 3260687)) (node (node (lf 15944663597068) (lf 8855392004271011168284) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584112) (lf 7453178234893030866952) (lf 4362584112) (lf 4362584112)) (lf 15772475619) (lf 3293521))) (node (node (node (lf 1597573) (lf 1035930178205564986) (lf 1597573) (lf 1597573)) (node (lf 12282290339) (lf 9371981917422762115126) (lf 12282290339) (lf 12282290339)) (node (lf 7047028805) (lf 8191264177221939052564) (lf 7047028805) (lf 7047028805)) (lf 69826438291503)) (node (node (lf 918813498284261508) (lf 112162400469046) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362477585) (lf 9150639008433912496192) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412365) (lf 7453277329477995986980) (lf 53331750412365) (lf 53331750412365)) (lf 17114783975)) (node (node (lf 5704491029) (lf 131956697071716) (lf 5704491029) (lf 5704491029)) (node (lf 12550824091) (lf 8634112170965712289876) (lf 12550824091) (lf 12550824091)) (node (lf 122060489244874) (lf 909831585313407038) (lf 122060489244874) (lf 122060489244874)) (lf 3195163)) (node (node (lf 6375612447) (lf 9150611967044938924060) (lf 6375612447) (lf 6375612447)) (node (lf 3615931174303144902723) (lf 8781559980984648679432) (lf 3615931174303144902723) (lf 3615931174303144902723)) (lf 125909249589412) (lf 3244399))) (node (node (node (lf 4630618117) (lf 954875280517398604) (lf 4630618117) (lf 4630618117)) (node (lf 12416589961) (lf 8265096210403906191418) (lf 12416589961) (lf 12416589961)) (node (lf 58829040083011) (lf 8191264178321450680342) (lf 58829040083011) (lf 58829040083011)) (lf 140203773485263)) (node (node (lf 1695889) (lf 131953878499386) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 8412724213885960978504) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 882806693175001126) (lf 1745107) (lf 1745107)) (lf 69826908110910)) (node (node (lf 10256632915856606773254) (lf 7822239228152575868956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956079) (lf 8855464095949909688410) (lf 69823350956079) (lf 69823350956079)) (lf 15101321423) (lf 3326247)) (node (node (lf 14966841503) (lf 8855274924974350483510) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 7453205258689818394636) (lf 117111478853827) (lf 117111478853827)) (lf 1108016365720846534) (lf 14630871130))) (node (node (node (lf 1122439) (lf 1008926172627337306) (lf 1122439) (lf 1122439)) (node (lf 1053944578863022218) (lf 8043681241621995257920) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478159274122) (lf 7305676349792728727578) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129789796400)) (node (node (lf 2214731785) (lf 131954818023496) (lf 2214731785) (lf 2214731785)) (node (lf 531458844581576726) (lf 9371999941716876279880) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 117112082825364) (lf 101166479114282) (lf 117112082825364) (lf 117112082825364)) (lf 3260675)) (node (node (lf 120407060603027) (lf 8855301932278463594524) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117023) (lf 8855473108646722584676) (lf 140200686117023) (lf 140200686117023)) (lf 1843422) (lf 3195205)) (node (node (lf 1008894837821505680) (lf 9150485880549023481910) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412634141899923931268) (lf 909804097522712588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282160193960349040712) (lf 954848892238331932)))) (node (node (node (node (lf 155655) (lf 1008906381418037302) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 8486511180285328752694) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 828755799856988180) (lf 1646665) (lf 1646665)) (lf 62129856929871)) (node (node (lf 1269899) (lf 100066027552796) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 8486484164185122619456) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 909828290536620064) (lf 7449747535) (lf 7449747535)) (lf 135255098540210)) (node (node (lf 14161191059) (lf 128657491050586) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 9150566961834990714964) (lf 136352328261814) (lf 136352328261814)) (node (lf 189124053729352) (lf 107764488208452) (lf 189124053729352) (lf 189124053729352)) (lf 3195157)) (node (node (lf 86322065875085) (lf 8486484144393913319452) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575585) (lf 7453232278088559411208) (lf 12953575585) (lf 12953575585)) (lf 15772442787) (lf 3277145))) (node (node (node (lf 1597579) (lf 1144016568389681163) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 8265006138411358617658) (lf 15503646887) (lf 15503646887)) (node (lf 5436416009) (lf 828747003898052630) (lf 5436416009) (lf 5436416009)) (lf 132507192090855)) (node (node (lf 253969) (lf 126456051843126) (lf 253969) (lf 253969)) (node (lf 12953460911) (lf 8043735289215570313288) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418185) (lf 7453340379872779288612) (lf 62127843418185) (lf 62127843418185)) (lf 16577781943)) (node (node (lf 117108525670533) (lf 131956831289446) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911211163) (lf 9150639019429028773972) (lf 105015911211163) (lf 105015911211163)) (lf 999919527894007962) (lf 3326235)) (node (node (lf 4228112407) (lf 9150620974244193681436) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 828743704692031500) (lf 15235326147) (lf 15235326147)) (lf 57731273482311) (lf 3252619))) (node (node (node (lf 11074084997) (lf 1080976068271767559) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275464) (lf 8486484160886587736122) (lf 101166882275464) (lf 101166882275464)) (node (lf 113813212455107) (lf 6272613645666841002010) (lf 113813212455107) (lf 113813212455107)) (lf 9372026984762366017742)) (node (node (lf 1302663) (lf 123158187999296) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 9371954905720602493000) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 999900283486847014) (lf 1794259) (lf 1794259)) (lf 140204310257855)) (node (node (lf 12282224791) (lf 8633895967397272535068) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705591) (lf 9150666044325327929434) (lf 69823216705591) (lf 69823216705591)) (lf 14967070927) (lf 3260715)) (node (node (lf 53330676293661) (lf 7822284278442500816950) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 828755799320117260) (lf 125908377182403) (lf 125908377182403)) (lf 1108016365720617126) (lf 15301640203))) (node (node (node (lf 1122313) (lf 1053962168901124186) (lf 1122313) (lf 1122313)) (node (lf 2885984269) (lf 8855337980866691924032) (lf 2885984269) (lf 2885984269)) (node (lf 42336231399437) (lf 7453277323980437848090) (lf 42336231399437) (lf 42336231399437)) (lf 16175186096)) (node (node (lf 5436088337) (lf 123158993305676) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957911) (lf 8412670172889455689804) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005335) (lf 8191264189316566958122) (lf 14967005335) (lf 14967005335)) (lf 3227913)) (node (node (lf 120409073868947) (lf 8412616103305648078876) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 9371999957110039068772) (lf 140200551866543) (lf 140200551866543)) (lf 1843360) (lf 3162439)) (node (node (lf 1008911880453062800) (lf 8412634131997808754742) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1630279) (lf 6272586620770541846548) (lf 1630279) (lf 1630279)) (lf 60480320979018) (lf 1026906486276390940)))) (node (node (node (node (lf 286739) (lf 1080963973643681803) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 9371954895824997842998) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874311) (lf 855785094202769428) (lf 57729796874311) (lf 57729796874311)) (lf 62129856897071)) (node (node (lf 1946296333) (lf 125354795368476) (lf 1946296333) (lf 1946296333)) (node (lf 11745452199) (lf 8634085138372831739968) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 7453376406470775062560) (lf 7449731143) (lf 7449731143)) (lf 8121147447)) (node (node (lf 12013756563) (lf 125359358771296) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 8634085149367948017748) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 1071965575314260038) (lf 50033349713947) (lf 50033349713947)) (lf 3326229)) (node (node (lf 10805813397) (lf 8486511165991677591580) (lf 10805813397) (lf 10805813397)) (node (lf 12953526433) (lf 101164197412872) (lf 12953526433) (lf 12953526433)) (lf 57731139018789) (lf 3277151))) (node (node (node (lf 7158066364012550996100) (lf 954873081225707592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 7822320309438543102010) (lf 12416508069) (lf 12416508069)) (node (lf 13490503876) (lf 828753600967917590) (lf 13490503876) (lf 13490503876)) (lf 140203907735783)) (node (node (lf 385035) (lf 139650191573046) (lf 385035) (lf 385035)) (node (lf 16174686353) (lf 8634031099575349706824) (lf 16174686353) (lf 16174686353)) (node (lf 101553901283135817486237712) (lf 8191264186018032074788) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8121139304)) (node (node (lf 116558232961156) (lf 136355146301546) (lf 116558232961156) (lf 116558232961156)) (node (lf 1532061) (lf 9372062998708729348180) (lf 1532061) (lf 1532061)) (lf 69825498701903) (lf 3277089)) (node (node (lf 10805829783) (lf 9372026939125384740892) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 7453160222693544607756) (lf 1613893) (lf 1613893)) (lf 65427989127207) (lf 10470121500))) (node (node (node (lf 13221601413) (lf 1026937269984591879) (lf 13221601413) (lf 13221601413)) (node (lf 7181131819) (lf 9371954898024021098554) (lf 7181131819) (lf 7181131819)) (node (lf 129206375243971) (lf 828752501724708890) (lf 129206375243971) (lf 129206375243971)) (lf 9372026984762097385646)) (node (node (lf 1695903) (lf 131954281152576) (lf 1695903) (lf 1695903)) (node (lf 409620) (lf 9150611991234194735176) (lf 409620) (lf 409620)) (node (lf 14698569875) (lf 909818389563260966) (lf 14698569875) (lf 14698569875)) (lf 140204243140798)) (node (node (lf 50031738724379) (lf 7084387479601361141788) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 9150612004428334268512) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 17114587295) (lf 3244337)) (node (node (lf 10625756967207516225552) (lf 9150449851752004452406) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377215173) (lf 909828289194442764) (lf 125908377215173) (lf 125908377215173)) (lf 57731273498697) (lf 15704612970))) (node (node (node (lf 1188989884648439812) (lf 1026943867054456843) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 2818867212) (lf 8855355995265201438784) (lf 2818867212) (lf 2818867212)) (node (lf 42336164282380) (lf 7453367395972985421850) (lf 42336164282380) (lf 42336164282380)) (lf 974947)) (node (node (lf 11879456909) (lf 136353133035596) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 9371900864724097204300) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716375) (lf 909828291610361904) (lf 16577716375) (lf 16577716375)) (lf 3178765)) (node (node (lf 8043618172539877081226) (lf 9371846795140289593372) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7084410014100092207262) (lf 9150666050922397696102) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7181492323) (lf 3293511)) (node (node (lf 2886000675) (lf 8265096208204882935862) (lf 2886000675) (lf 2886000675)) (node (lf 12027628456416746422278) (lf 6272613642368306118676) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 131407411962059) (lf 1144000076588236828)))) (node (node (node (node (lf 1106053) (lf 900822189115768890) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 9150611981338590085174) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259986953) (lf 1071957876316946452) (lf 57729259986953) (lf 57729259986953)) (lf 61030076833839)) (node (node (lf 112710479126669) (lf 139648446742556) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 9150611986836148224064) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 8781559994178788212768) (lf 16040714443) (lf 16040714443)) (lf 17114800375)) (node (node (lf 1946329107) (lf 136354475212896) (lf 1946329107) (lf 1946329107)) (node (lf 32438948806682) (lf 8634103163766457532500) (lf 32438948806682) (lf 32438948806682)) (node (lf 423388398255423514) (lf 12348883024) (lf 423388398255423514) (lf 423388398255423514)) (lf 3277079)) (node (node (lf 1302559) (lf 9371954881531346681884) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 891787498379329544) (lf 1597507) (lf 1597507)) (lf 57181383196708) (lf 3228009))) (node (node (node (lf 2483101701) (lf 1117002667811340360) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 8486403096093294919738) (lf 12416508041) (lf 12416508041)) (node (lf 13490503816) (lf 7453277321781414592534) (lf 13490503816) (lf 13490503816)) (lf 140203907735727)) (node (node (lf 81605370723245044590002182) (lf 123157785346106) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 450611) (lf 8265123239698251857992) (lf 450611) (lf 450611)) (node (lf 1728595) (lf 7453250308979743342630) (lf 1728595) (lf 1728595)) (lf 2039992)) (node (node (lf 10256632915856606773254) (lf 6863008536317934354460) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 8855446081551400173658) (lf 35738356244535) (lf 35738356244535)) (lf 12913288357932668928030) (lf 3211559)) (node (node (lf 12819095707) (lf 8264979114614571089974) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021381) (lf 828747003226963980) (lf 55531042021381) (lf 55531042021381)) (lf 131407143526599) (lf 12886040640))) (node (node (node (lf 73735) (lf 1053958870366240852) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 8855473085556978401338) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043708269824413548682) (lf 828753601236353050) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856913457)) (node (node (lf 1140957193) (lf 123158724870216) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 9150620998433449492552) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734747664404) (lf 7453277332776530870314) (lf 46734747664404) (lf 46734747664404)) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 7822284264148849655836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372719) (lf 9150639026026098540640) (lf 106115691372719) (lf 106115691372719)) (lf 6510338081) (lf 3277119)) (node (node (lf 123705863938193) (lf 8265042165009354391606) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 7453340366678639755276) (lf 125907840311429) (lf 125907840311429)) (lf 66528037642341) (lf 17046790270))) (node (node (node (lf 13490069641) (lf 1080989262411497483) (lf 13490069641) (lf 13490069641)) (node (lf 3288719399) (lf 8412670166292385923136) (lf 3288719399) (lf 3288719399)) (node (lf 112713499443340) (lf 909811794104107034) (lf 112713499443340) (lf 112713499443340)) (lf 679987)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 8855464088253328293964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254024700054) (lf 909823887121399856) (lf 135254024700054) (lf 135254024700054)) (lf 3326221)) (node (node (lf 15944730714125) (lf 8265096193911231774748) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588483047582) (lf 9372063014101892137072) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15504023779) (lf 3178833)) (node (node (lf 12013838499) (lf 8855392018564662329398) (lf 12013838499) (lf 12013838499)) (node (lf 13490512067) (lf 828752501322055700) (lf 13490512067) (lf 13490512067)) (lf 130857656139978) (lf 900819985864507403))))) (node (node (node (node (node (lf 155653) (lf 981884783653765174) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 8855419040162426601526) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 8191093040436098662420) (lf 15503777987) (lf 15503777987)) (lf 1957999)) (node (node (lf 352267) (lf 1117024658312331376) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 9371900858127027437632) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 7453250305681208459296) (lf 5436465227) (lf 5436465227)) (lf 1859795)) (node (node (lf 10134659219) (lf 123159932829786) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 9150666036628746534988) (lf 12953526455) (lf 12953526455)) (node (lf 8120868937) (lf 909831590682116158) (lf 8120868937) (lf 8120868937)) (lf 3293455)) (node (node (lf 17594132365324) (lf 9150539909450900865052) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362584096) (lf 7453205256490795139080) (lf 4362584096) (lf 4362584096)) (lf 15504007363) (lf 3342673))) (node (node (node (lf 1597575) (lf 1053944576715079738) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 9372026953419035902006) (lf 15503515811) (lf 15503515811)) (node (lf 4899512329) (lf 909808495569223700) (lf 4899512329) (lf 4899512329)) (lf 110620845065368920025317422)) (node (node (lf 918820095555379338) (lf 116560447045686) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7583834161) (lf 9372062987713613070400) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434573) (lf 855785095276511268) (lf 62127843434573) (lf 62127843434573)) (lf 2089207)) (node (node (lf 5704425477) (lf 136354743648356) (lf 5704425477) (lf 5704425477)) (node (lf 12550758555) (lf 8855473099850629562452) (lf 12550758555) (lf 12550758555)) (node (lf 122060489244826) (lf 108858631127110) (lf 122060489244826) (lf 122060489244826)) (lf 3244315)) (node (node (lf 2080595991) (lf 9371972895929856196636) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 74773770665992) (lf 13356277955) (lf 13356277955)) (lf 125909249589412) (lf 3285391))) (node (node (node (lf 4630683653) (lf 981896878281670732) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275492) (lf 9371900854828492554298) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979623499) (lf 909809595080851478) (lf 58829979623499) (lf 58829979623499)) (lf 140203773485231)) (node (node (lf 1302667) (lf 136351925076026) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 8486511190180933402696) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 891813892429758502) (lf 14698586323) (lf 14698586323)) (lf 69826907979838)) (node (node (lf 100615985488019) (lf 8264961085922410414108) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956063) (lf 9150612001129799385178) (lf 69823350956063) (lf 69823350956063)) (lf 17114603743) (lf 3162411)) (node (node (lf 1318945) (lf 9150422830154240180278) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 7453223273088327909388) (lf 125907571876035) (lf 125907571876035)) (lf 1108016365720846502) (lf 15033491552))) (node (node (node (lf 1237127) (lf 1026940568519524359) (lf 1237127) (lf 1237127)) (node (lf 8633913991695749628042) (lf 8265042170506912530496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 7453250302382673575962) (lf 1679437) (lf 1679437)) (lf 62129789599792)) (node (node (lf 3288473609) (lf 136352864600136) (lf 3288473609) (lf 3288473609)) (node (lf 531454995955236886) (lf 9150666034429723279432) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 117112082825364) (lf 7453340383171314171946) (lf 117112082825364) (lf 117112082825364)) (lf 3318163)) (node (node (lf 120409073885339) (lf 9371810766343270563868) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309487) (lf 9150621013826612281444) (lf 105015911309487) (lf 105015911309487)) (lf 15101313184) (lf 3227973)) (node (node (lf 1008911880453079196) (lf 9371846809433940754486) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412670170696942895236) (lf 8781559983183671934988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282196226605860028488) (lf 981870490002604060)))) (node (node (node (node (lf 155659) (lf 1026920777309929479) (lf 155659) (lf 155659)) (node (lf 303139) (lf 8634085132875273601078) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 7453250299084138692628) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929839)) (node (node (lf 1400971) (lf 109961632350236) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 9150566950839874437184) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 101165808025632) (lf 5302214727) (lf 5302214727)) (lf 2023543)) (node (node (lf 10403111059) (lf 131956025983066) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 9371927890719907987540) (lf 1531963) (lf 1531963)) (node (lf 189124053827656) (lf 107764488405060) (lf 189124053827656) (lf 189124053827656)) (lf 3227925)) (node (node (lf 10537361557) (lf 8634058096983858167836) (lf 10537361557) (lf 10537361557)) (node (lf 106115691389105) (lf 7453250292487068925960) (lf 106115691389105) (lf 106115691389105)) (lf 8634112179769926238370) (lf 3342681))) (node (node (node (lf 1335443) (lf 900825487650652224) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 8412580091001303466042) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 7453178242589612261398) (lf 57729796874249) (lf 57729796874249)) (lf 140203907735787)) (node (node (lf 385041) (lf 128655075131446) (lf 385041) (lf 385041)) (node (lf 16174686383) (lf 8265096218100487585864) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 7453367401470543560740) (lf 62128917192781) (lf 62128917192781)) (lf 2023607)) (node (node (lf 85771907383428) (lf 136354877866086) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 9371999948313946046548) (lf 102816351084699) (lf 102816351084699)) (lf 1826911) (lf 3178785)) (node (node (lf 6375596055) (lf 9371981903129110954012) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 7453151215494289850380) (lf 13624729795) (lf 13624729795)) (lf 61029942616135) (lf 3187075))) (node (node (node (lf 13221568645) (lf 1080976068271767563) (lf 13221568645) (lf 13221568645)) (node (lf 101166882259080) (lf 8855419042361449857082) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410416455883) (lf 6493974574551758274586) (lf 120410416455883) (lf 120410416455883)) (lf 9372026984762366017710)) (node (node (lf 1433735) (lf 125357211287616) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 8486529204579442917448) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 101166210678822) (lf 1728707) (lf 1728707)) (lf 140203773386943)) (node (node (lf 819742003734659206) (lf 8855256896282189807644) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216672815) (lf 8486529217773582450784) (lf 69823216672815) (lf 69823216672815)) (lf 17114587355) (lf 3309867)) (node (node (lf 10625612834976808796176) (lf 8265006136212335362102) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747322053) (lf 7453250294686092181516) (lf 117111747322053) (lf 117111747322053)) (lf 9076870067985174806694) (lf 15301959780))) (node (node (node (lf 1188959098322862084) (lf 1080983766665396314) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288637453) (lf 9150485886046581620800) (lf 3288637453) (lf 3288637453)) (node (lf 44535388872717) (lf 909828290133966874) (lf 44535388872717) (lf 44535388872717)) (lf 16175186096)) (node (node (lf 5436219409) (lf 125358016593996) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 8486457149184428113996) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161600663) (lf 909820590197129258) (lf 14161600663) (lf 14161600663)) (lf 3260681)) (node (node (lf 6862900449933387776138) (lf 8486403079600620503068) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866527) (lf 9150666049822886068324) (lf 140200551866527) (lf 140200551866527)) (lf 1859683) (lf 3211591)) (node (node (lf 1335331) (lf 8486421108292781178934) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 6493947549655459119124) (lf 56629748359235) (lf 56629748359235)) (lf 60480320978986) (lf 1053928084040663068)))) (node (node (node (node (lf 548883) (lf 1116992772475125814) (lf 548883) (lf 548883)) (node (lf 15369281669) (lf 8486529194683838267446) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 909828289731313684) (lf 44535120453641) (lf 44535120453641)) (lf 69826572574799)) (node (node (lf 5167620109) (lf 126454307012636) (lf 5167620109) (lf 5167620109)) (node (lf 12819226795) (lf 9150593972437638709312) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 909815091028377632) (lf 7449862223) (lf 7449862223)) (lf 8523800679)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (node (lf 34088820293674) (lf 9150593983432754987092) (lf 34088820293674) (lf 34088820293674)) (node (lf 51683154083914) (lf 111063023091786) (lf 51683154083914) (lf 51683154083914)) (lf 3162391)) (node (node (lf 10805813389) (lf 8634085118581622439964) (lf 10805813389) (lf 10805813389)) (node (lf 12953460897) (lf 1071957875511640072) (lf 12953460897) (lf 12953460897)) (lf 57181383442500) (lf 3318163))) (node (node (node (lf 1089541) (lf 1008916274136809479) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 8043681238323460374586) (lf 11208532105) (lf 11208532105)) (node (lf 110514207752328) (lf 7453232285785140805654) (lf 110514207752328) (lf 110514207752328)) (lf 132507192058063)) (node (node (lf 647179) (lf 105565599039546) (lf 647179) (lf 647179)) (node (lf 132504104607889) (lf 8855392028460266979400) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298487312) (lf 909817291662245924) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2040054)) (node (node (lf 954848892909928580) (lf 136355548954736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581213) (lf 8412724223781565628506) (lf 1581213) (lf 1581213)) (lf 69825364451407) (lf 3293473)) (node (node (lf 12819112095) (lf 7379535399074901999670) (lf 12819112095) (lf 12819112095)) (node (lf 46734412128323) (lf 6051225687487578062860) (lf 46734412128323) (lf 46734412128323)) (lf 57731273252903) (lf 12214951990))) (node (node (node (lf 11074183301) (lf 1026937269984591883) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 8486529196882861523002) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 7010501423015074758682) (lf 129207314784459) (lf 129207314784459)) (lf 9372022478413690945710)) (node (node (lf 1695919) (lf 136352327729216) (lf 1695919) (lf 1695919)) (node (lf 3355738132) (lf 9371972920119112007752) (lf 3355738132) (lf 3355738132)) (node (lf 1744981) (lf 8191264187117543702566) (lf 1744981) (lf 1744981)) (lf 140203706269886)) (node (node (lf 32437673615379) (lf 8264979100320919928860) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115691405495) (lf 9371972933313251541088) (lf 106115691405495) (lf 106115691405495)) (lf 9371954918371161129118) (lf 3309873)) (node (node (lf 123705863954589) (lf 7527172402059630149686) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853765) (lf 101164465651724) (lf 117111478853765) (lf 117111478853765)) (lf 66528037642343) (lf 16107266160))) (node (node (node (lf 1188989885118226438) (lf 1035951066443415559) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3221520396) (lf 9150503900445091135552) (lf 3221520396) (lf 3221520396)) (node (lf 43985633050636) (lf 7453376403172240179226) (lf 43985633050636) (lf 43985633050636)) (lf 974931)) (node (node (lf 10805715081) (lf 119860995244116) (lf 10805715081) (lf 10805715081)) (node (lf 105015642742935) (lf 8412724216084984234060) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830104774) (lf 1071957878195994672) (lf 135254830104774) (lf 135254830104774)) (lf 3195149)) (node (node (lf 1286173) (lf 8412634117704157593628) (lf 1286173) (lf 1286173)) (node (lf 9371810785588751548590) (lf 9372026979807314968678) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 6913024067) (lf 3342663)) (node (node (lf 3422871587) (lf 8412670160794827784246) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 828750302298767380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411962027) (lf 837769590141796363)))) (node (node (node (node (lf 1138821) (lf 954865384912748602) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 9371972910223507357750) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436416069) (lf 7453340371076686266388) (lf 5436416069) (lf 5436416069)) (lf 69826438324303)) (node (node (lf 112710479093893) (lf 102266795671606) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 9371972915721065496640) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 828753601907441700) (lf 14966972615) (lf 14966972615)) (lf 16712130791)) (node (node (lf 46731190509587) (lf 139653010145376) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819325107) (lf 8855464092651374805076) (lf 12819325107) (lf 12819325107)) (node (lf 122610245066955) (lf 130854232637544) (lf 122610245066955) (lf 122610245066955)) (lf 3293463)) (node (node (lf 2214846491) (lf 8486529180390187106332) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 891787499989942280) (lf 4765294659) (lf 4765294659)) (lf 125909316706469) (lf 3309929))) (node (node (node (lf 4630585349) (lf 1117002668079775816) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 8855337977568157040698) (lf 12416589989) (lf 12416589989)) (node (lf 13490487432) (lf 909828289865531414) (lf 13490487432) (lf 13490487432)) (lf 140203773485287)) (node (node (lf 1187979) (lf 125356808634426) (lf 1187979) (lf 1187979)) (node (lf 483379) (lf 8412697192288196706376) (lf 483379) (lf 483379)) (node (lf 6107603027) (lf 828759099599880230) (lf 6107603027) (lf 6107603027)) (lf 2089087)) (node (node (lf 1252017190627065862) (lf 7084369465202851627036) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 69823350956091) (lf 9150593986731289870426) (lf 69823350956091) (lf 69823350956091)) (lf 15101321435) (lf 3227943)) (node (node (lf 14966579355) (lf 8412553067204515938358) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 7010456379322219577356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407143526567) (lf 13422878792))) (node (node (node (lf 188423) (lf 1080980466318344203) (lf 188423) (lf 188423)) (node (lf 837765199679471754) (lf 9150620990736868098106) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634004080183119200394) (lf 7453232287984164061210) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856716849)) (node (node (lf 2214731789) (lf 125357748158536) (lf 2214731789) (lf 2214731789)) (node (lf 65425170161703) (lf 9371981927318366765128) (lf 65425170161703) (lf 65425170161703)) (node (lf 117112149942421) (lf 855785095679164458) (lf 117112149942421) (lf 117112149942421)) (lf 3195139)) (node (node (lf 85232590957989897477251082) (lf 8265006121918684200988) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372703) (lf 9371999954911015813216) (lf 106115691372703) (lf 106115691372703)) (lf 53332689952801) (lf 3309887)) (node (node (lf 123708011454621) (lf 8412616117599299239990) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 7453367388276404027404) (lf 125908377182341) (lf 125908377182341)) (lf 62129454227529) (lf 819740903416971292))) (node (node (node (lf 900799099506311300) (lf 1117018061242564708) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 8486457142587358347328) (lf 4228259887) (lf 4228259887)) (node (lf 13758972044) (lf 7453223284083444187168) (lf 13758972044) (lf 13758972044)) (lf 64877763379250)) (node (node (lf 1543675923) (lf 128657088397396) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 9150611993433217990732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254830006422) (lf 8191264192615101841456) (lf 135254830006422) (lf 135254830006422)) (lf 3162383)) (node (node (lf 18143888187405) (lf 8412670146501176623132) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371806279240076607646) (lf 7453115184498247565320) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15772459235) (lf 3211601)) (node (node (lf 15235063971) (lf 9150539923744552026166) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 7231862348601457147924) (lf 127007083520195) (lf 127007083520195)) (lf 130857656139946) (lf 918834388870463542))))) (node (node (node (node (node (lf 286725) (lf 1008906378532012039) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 9150566945342316298294) (lf 15235113123) (lf 15235113123)) (node (lf 15503843527) (lf 828753600833699860) (lf 15503843527) (lf 15503843527)) (lf 62129856929895)) (node (node (lf 614411) (lf 1144046255204073483) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 8265123235300205346880) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 7453277327278972731424) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 10403094675) (lf 125358956118106) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 9372026965513663807564) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967241) (lf 104465953325118) (lf 8120967241) (lf 8120967241)) (lf 3326223)) (node (node (lf 88521223397525) (lf 9371900838335818137628) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362469408) (lf 7453223270889304653832) (lf 4362469408) (lf 4362469408)) (lf 15504007331) (lf 3178841))) (node (node (node (lf 1204363) (lf 1080966172666970123) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 7379562422871689527354) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 8781559987581718446100) (lf 57729259970569) (lf 57729259970569)) (lf 110621361578709332567638062)) (node (node (lf 918820095354028164) (lf 123157516910646) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62126769446929) (lf 9150503904843137646664) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192783) (lf 909828290805055524) (lf 62128917192783) (lf 62128917192783)) (lf 17114783927)) (node (node (lf 10182981046450943836164) (lf 139653278580836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276715) (lf 9150621005030519259220) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489179290) (lf 111057654382666) (lf 122060489179290) (lf 122060489179290)) (lf 3277083)) (node (node (lf 4228112411) (lf 8634112140179386712092) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 5682263784414951669772) (lf 13624713411) (lf 13624713411)) (lf 15369535652) (lf 3309935))) (node (node (node (lf 9463472261) (lf 1026932874555457612) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 8265123232001670463546) (lf 96768164659336) (lf 96768164659336)) (node (lf 99739700883462732043010058) (lf 8781559988681230073878) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140203773452495)) (node (node (lf 1433739) (lf 139650460008506) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 8634085142770878251080) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 909828290939273254) (lf 14295916739) (lf 14295916739)) (lf 69826371108926)) (node (node (lf 10671546515) (lf 8412535038512355262492) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148527) (lf 8855473103149164445786) (lf 34638576148527) (lf 34638576148527)) (lf 15101321375) (lf 3195179)) (node (node (lf 35736342749213) (lf 9371783759039157452854) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111747289283) (lf 828753600296828940) (lf 117111747289283) (lf 117111747289283)) (lf 1071983720075411622) (lf 15033171979))) (node (node (node (lf 1368199) (lf 1026940571136852058) (lf 1368199) (lf 1368199)) (node (lf 3288686629) (lf 8412616123096857378880) (lf 3288686629) (lf 3288686629)) (node (lf 44535388921925) (lf 765696604417376282) (lf 44535388921925) (lf 44535388921925)) (lf 62129386946608)) (node (node (lf 5435957257) (lf 139651399532616) (lf 5435957257) (lf 5435957257)) (node (lf 531458844581478422) (lf 9372026963314640552008) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 14295793812) (lf 7453367404769078444074) (lf 14295793812) (lf 14295793812)) (lf 3178761)) (node (node (lf 120407194820755) (lf 7822320292945868685340) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309471) (lf 9371981942711529554020) (lf 105015911309471) (lf 105015911309471)) (lf 15101313184) (lf 3260741)) (node (node (lf 8265006124671624773776) (lf 7822338321638029361206) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670172895966150788) (lf 7453160227091591118868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925227) (lf 1008892087766876188)))) (node (node (node (node (lf 286731) (lf 1026920777309929483) (lf 286731) (lf 286731)) (node (lf 303109) (lf 8855446061760190873654) (lf 303109) (lf 303109)) (node (lf 4899528773) (lf 828759098391920660) (lf 4899528773) (lf 4899528773)) (lf 69826572574823)) (node (node (lf 1663115) (lf 116558702215196) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 8412724209487914467392) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 7453340377673756033056) (lf 6375989323) (lf 6375989323)) (lf 8523817079)) (node (node (lf 12013723795) (lf 136354072559706) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 8412724220483030745172) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 909835988728627270) (lf 1794139) (lf 1794139)) (lf 3277077)) (node (node (lf 10537361549) (lf 9150566931048665137180) (lf 10537361549) (lf 10537361549)) (node (lf 106115691389089) (lf 7453277314084833198088) (lf 106115691389089) (lf 106115691389089)) (lf 1876069) (lf 3162463))) (node (node (node (lf 1597587) (lf 1026926274868150283) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8486367067296275890234) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028745) (lf 7453205264187376533526) (lf 7047028745) (lf 7047028745)) (lf 132507192090831)) (node (node (lf 647185) (lf 131953610063926) (lf 647185) (lf 647185)) (node (lf 12953460881) (lf 8412670170690432434248) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418129) (lf 7453376408669798318116) (lf 62127843418129) (lf 62127843418129)) (lf 2039929)) (node (node (lf 954848892909928580) (lf 139653412798566) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 9150666041026793046100) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332690034767) (lf 3211553)) (node (node (lf 6375858207) (lf 9150638988642703196188) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 8781316788803793485836) (lf 14161633475) (lf 14161633475)) (lf 61029942616103) (lf 3219847))) (node (node (node (lf 10000375941) (lf 1117004867103031372) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 9150566947541339553850) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 7453205266386399789082) (lf 129206509478091) (lf 129206509478091)) (lf 8855513644349823500462)) (node (node (lf 1695879) (lf 126456722931776) (lf 1695879) (lf 1695879)) (node (lf 837769598262853778) (lf 8634103157169387765832) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 1071957877524906022) (lf 1728659) (lf 1728659)) (lf 140204243271902)) (node (node (lf 1269787) (lf 9150404801462079504412) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 8634103170363527299168) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14967070879) (lf 3178801)) (node (node (lf 10625756950164884652048) (lf 8412580088802280210486) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840344261) (lf 7453277316283856453644) (lf 125907840344261) (lf 125907840344261)) (lf 62129454243941) (lf 15435874311))) (node (node (node (lf 9740205138888510980100) (lf 1117012563684425818) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3221569572) (lf 9371846814931498893376) (lf 3221569572) (lf 3221569572)) (node (lf 43985633099844) (lf 101165405372442) (lf 43985633099844) (lf 43985633099844)) (lf 16175186096)) (node (node (lf 9731940489) (lf 126457528238156) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 8634031101774372962380) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716423) (lf 8781559999676346351658) (lf 16577716423) (lf 16577716423)) (lf 3293449)) (node (node (lf 8043492070650799079562) (lf 8855337961075482624028) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551833775) (lf 9372026978707803340900) (lf 140200551833775) (lf 140200551833775)) (lf 6913040483) (lf 3227975)) (node (node (lf 2617548835) (lf 8855355989767643299894) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 7453178241490100633620) (lf 56630151028807) (lf 56630151028807)) (lf 60480320782378) (lf 1116978478555529244)))) (node (node (node (node (lf 548899) (lf 1144014369366392843) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 8634103147273783115830) (lf 125355399856260) (lf 125355399856260)) (node (lf 7047028807) (lf 101165002522644) (lf 7047028807) (lf 7047028807)) (lf 69826572574767)) (node (node (lf 81000833945388945089052676) (lf 131951865233436) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 9371954901322555981888) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 8191264183819008819232) (lf 13893198023) (lf 13893198023)) (lf 8523800631)) (node (node (lf 7748434236364146507923) (lf 128657893703776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34088820293658) (lf 9371954912317672259668) (lf 34088820293658) (lf 34088820293658)) (node (lf 51683154018330) (lf 999910180299456586) (lf 51683154018330) (lf 51683154018330)) (lf 3211543)) (node (node (lf 10537312397) (lf 8855446047466539712540) (lf 10537312397) (lf 10537312397)) (node (lf 106115288670369) (lf 7453340364479616499720) (lf 106115288670369) (lf 106115288670369)) (lf 57181383442468) (lf 3342687))) (node (node (node (lf 872488965) (lf 1026930675532202056) (lf 872488965) (lf 872488965)) (node (lf 12416589991) (lf 8265042167208377647162) (lf 12416589991) (lf 12416589991)) (node (lf 110514207752328) (lf 828755799991205910) (lf 110514207752328) (lf 110514207752328)) (lf 132507192058031)) (node (node (lf 385055) (lf 109963645616186) (lf 385055) (lf 385055)) (node (lf 1080969475564880016) (lf 9150539933640156676168) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 101553901350691461298454544) (lf 8781559996377811468324) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712122552)) (node (node (lf 116558702747780) (lf 139654083887216) (lf 116558702747780) (lf 116558702747780)) (node (lf 12886425756) (lf 8486511200076538052698) (lf 12886425756) (lf 12886425756)) (lf 12913153249393756454942) (lf 3326241)) (node (node (lf 14966595743) (lf 7822257256844736544822) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 6125012663782550487052) (lf 55530505183301) (lf 55530505183301)) (lf 65428391780423) (lf 12483387450))) (node (node (node (lf 13221666949) (lf 1026937272601968724) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649251) (lf 8855464078357723643962) (lf 102816082649251) (lf 102816082649251)) (node (lf 129207314800843) (lf 7453223280784909303834) (lf 129207314800843) (lf 129207314800843)) (lf 1974385)) (node (node (lf 7600842271574581133446) (lf 139650862661696) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 294932) (lf 8634112164368642523208) (lf 294932) (lf 294932)) (node (lf 5704933397) (lf 909818391173873702) (lf 5704933397) (lf 5704933397)) (lf 1148553160883421374)) (node (node (lf 50031738740763) (lf 8855274910680699322396) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405487) (lf 8855473106447699329120) (lf 106115691405487) (lf 106115691405487)) (lf 1843297) (lf 3211583)) (node (node (lf 123708011454623) (lf 7822320307239519846454) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571875973) (lf 101164465848332) (lf 125907571875973) (lf 125907571875973)) (lf 62129454243913) (lf 16643981323))) (node (node (node (lf 9731907717) (lf 1053965467436007520) (lf 9731907717) (lf 9731907717)) (node (lf 1433647) (lf 8043735284817523802176) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 909811792493494298) (lf 112713566560397) (lf 112713566560397)) (lf 974899)) (node (node (lf 11879456905) (lf 123159530176596) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 8486529206778466173004) (lf 135802505322647) (lf 135802505322647)) (node (lf 122059885166742) (lf 7453340386469849055280) (lf 122059885166742) (lf 122059885166742)) (lf 3244301)) (node (node (lf 18143888236565) (lf 8633995046589074866204) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371810785588751548574) (lf 9372063008604333998182) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7181459523) (lf 3162443)) (node (node (lf 6644097059) (lf 8486457137089800208438) (lf 6644097059) (lf 6644097059)) (node (lf 12027736546106405347334) (lf 7453205263087864905748) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 131407411765419) (lf 864791188308672523)))) (node (node (node (node (lf 1204357) (lf 981886979388424203) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 8634112154473037873206) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874309) (lf 7453376399873705295892) (lf 57729796874309) (lf 57729796874309)) (lf 69826438324271)) (node (node (lf 702640716170477700) (lf 105565330604086) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362477615) (lf 9150620994035402981440) (lf 4362477615) (lf 4362477615)) (node (lf 16040714439) (lf 7453232293481722200100) (lf 16040714439) (lf 16040714439)) (lf 2040055)) (node (node (lf 5704425491) (lf 126459138850916) (lf 5704425491) (lf 5704425491)) (node (lf 12819325083) (lf 9150611997831264501844) (lf 12819325083) (lf 12819325083)) (node (lf 122610245066907) (lf 909831583702794302) (lf 122610245066907) (lf 122610245066907)) (lf 3326231)) (node (node (lf 2214846487) (lf 8634103132980131954716) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 909801896888844296) (lf 5033730115) (lf 5033730115)) (lf 15369781444) (lf 3342697))) (node (node (node (lf 1409392645) (lf 1144024265575612488) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 9150485882748046737466) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 7453340372176197894166) (lf 1663051) (lf 1663051)) (lf 131407411994831)) (node (node (lf 1302673) (lf 126456320278586) (lf 1302673) (lf 1302673)) (node (lf 417827) (lf 8486484168583169130568) (lf 417827) (lf 417827)) (node (lf 5704933443) (lf 7453277330577507614758) (lf 5704933443) (lf 5704933443)) (lf 69826438225983)) (node (node (lf 1252030384766599174) (lf 7379517370382741323804) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 35738356211759) (lf 8486529214475047567450) (lf 35738356211759) (lf 35738356211759)) (lf 140202833862875) (lf 3260711)) (node (node (lf 12819095703) (lf 8486340043499488362550) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115943860034904068) (lf 7453178237092054122508) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 135805726941383) (lf 13422911560))) (node (node (node (lf 319495) (lf 1117009265149542484) (lf 319495) (lf 319495)) (node (lf 1053937981793255562) (lf 9371981919621785370682) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058124478226456714) (lf 828755800259641370) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 62129454063665)) (node (node (lf 3288473613) (lf 126457259802696) (lf 3288473613) (lf 3288473613)) (node (lf 279253416822489110) (lf 8855491107652069310536) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 14295908548) (lf 909828291207708714) (lf 14295908548) (lf 14295908548)) (lf 3227907)) (node (node (lf 85232590957989897410068490) (lf 8412580074508629049372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117047) (lf 9372063005305799114848) (lf 140200686117047) (lf 140200686117047)) (lf 6510223393) (lf 3350935)) (node (node (lf 123708011454609) (lf 8486403093894271664182) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167502018) (lf 7453376395475658784780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66527500738633) (lf 918820095219302428))) (node (node (node (lf 1138699) (lf 1144039658134208523) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 8634031095177303195712) (lf 7449485359) (lf 7449485359)) (node (lf 112713499443340) (lf 828753601639006240) (lf 112713499443340) (lf 112713499443340)) (lf 2023651)) (node (node (lf 1812111379) (lf 131955623329876) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 9371972922318135263308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568218308758) (lf 909823888732012592) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3211535)) (node (node (lf 17594132414484) (lf 8486457122796149047324) (lf 17594132414484) (lf 17594132414484)) (node (lf 1581121) (lf 7453151213295266594824) (lf 1581121) (lf 1581121)) (lf 15369789635) (lf 3244369)) (node (node (lf 11476983971) (lf 9371900852629469298742) (lf 11476983971) (lf 11476983971)) (node (lf 13893181639) (lf 7305649324896429572116) (lf 13893181639) (lf 13893181639)) (lf 130857655943338) (lf 954863182198259723))))))
set_option maxRecDepth 524288 in
private def p26367 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3726042808904aa07c46e48c9e988f039402d8311010a09f439287270f561e94375874b188d373e02d806c9b73069c072805b062209f46fe87150f5a1b9c02d80851b721e543a68c479c72095230ace5d0112017c1438e6105b630b461d8b811872020c0d380e5062207cc12a87490e8e1d343d587af0f2a1bac39e86ff0e5e1d443ab8729043a02ec2d484831ce6143c73a8c431cee30bc1c08e1506a2195c30a86bd04ce311c618865300a20304068809f0aaa05d46e74e7781ca36cc6e68be69ceb39246204e738106057c0ae80fb01fe05d45f38e6b809e04b2733c267186139861438e61170631ac61680e50356365272ece6b1cce39747394e679cce39ac7308e73997e39c665d8e6f84d22f22730c1a70106017c1438e6119b630ec18881f302021b8612a86e10e913986143805f0106398418881f31cdb09543a487ab0e7a3612730c287034e398461c4e6b99ee3394734c26917b5399e6358e65977e09a46324e639bea0952730cb8d01ca365272fc4cb0a5137d66fa87269cbb0b6c61d8c391c3f09a45d94759850e017c0d38e1f0eb2361272dc287034e0c446c283530eb31cf43d587589cb3331c16d8c3c9caf1eb43904e5581fa04ea729c02f07cd39460d980d69c9f00c41f34e4d880613ea6eccdd904a934e60468d389c97017c10e4e4981da122405d4e478e0602ea722c17502b1383e02f8e0e92a724ec1a089529c8707bc10d4e418556035a71fc2ad01ad1c3e3d2870e9c7b1dac3734e3b82ea078271cc00700d938de1408d848ef31ebc3bc476f811a0a3406b445f811e117a380c0bb0dfa1c043d687ab0dce1dbc037800907e5118e04784629c6b10842584e3380ea38c66e981d29c5f0b6c6ca4e2d84aa004c0ac42dd85ba19f2715c77b09651c1e38380ba8e331d243d587191c4d38a605d86fd0f5a1b9c0384e2780b604f2712c33b039934fe2ae8d3e9c4737443bf4d89862619f23a0c6fd01751c766c4821c82871d043ca871d0285388602a812c9c33016c70c4e1f86220d3a70ec0e31c37016c03a4e19807601b270bc0e304f6365270ac3810551384e2ae84b69b2b016c6dc87950e82086c00980071b2936e602d86ef0e3a36e2708c05b02811d6e3d2875a9b3f02ec6cf81d29c1f04040d2808506220b6c0ac8dfd1c1b36dc3924da5803202ec6d286dc9c171e543a64e0985221952703c1a70106381a3b2c7ab0ec9377e0828dde8eeb1d7c3ba4e07869e05643aec75d0f2a1ca2702c6ff017534fe05d84b71a7e1bf2701c2910cd138066e981cc9bff374437b4dfd820204ea6fdcb3f088a2bda6fcc0bb0a5e07426fbcdb70e6137d63d2874a9be71e143af86fa9be302240798dc89bdf36dc3a447058e0a02ea6f6c2bd05a537ae0dd837c9bd317443594de785860d2c18b4db381e236ca6f2c70b0f5e1ba26f1c4a10aa9378607786e49b0302fc0628d809bbf01940df82ef029937761c780f503c1376e15e82d09bb302ec6d287468e8b1eb43a24dd786fe0aa26eac7ab0e79374e3988dd18f561baa6e6c05f1b99373e2ab81d08dc31b8438c81429abb01246ae4dcd807201b26e5c7af0de9055e37e87450176055c12a4dc980a2027a6e3c7af0e8d371602f8dba9b6b06740bc80bb012e1bf43d686f28dcb0224023809e8db71ce43a086db0dca1b9c3b98db49b871c0405d4db59b6a01c26e0c7ab0edd36fe2aa84f49b7b1d043ca87729b7707cc10e4db980da001409d4db78f561c623aac6e50ea936d600483f49b6702240c88d809b631eb438a4d9d80ba36726c1c0bb1b061b9a6d7c7a50e4d364e6c987389b5b069409d4dab85320bfa6d4c7ad0e71369e3d787228ed71eb43b54da58f5e1bfa6d1c72d039d36860e680bb1b3f360c3964171811605c26cec1011b3702ec3808d998dc21c6409e4d97820a053238dc71b0f4a1cfa6cac13b00da1c546c9c7ad0dcd36463978d8f8f5e1c2a6c3c08d1b0d35460478d509b1b1b943a04d8b8ae217aa6c4c74101761b943824d87852a09820b9c08b02e536160f9821a82e704340b94d838f5a1bf26c0c04f013d35fe05f80c106f935f634a86c29af7022c0b943778d1e1aca1bac37701a20dd26bcc6330da1080e1e684de84030804101868a8137026c2404d77876612026bac68f0d8935ce35086b49ae307f40194d6f8d2e1b126b6c1cb070935ae18486b89ad300b4017858c9acf081c14b825e9acb0a5412e4d638526097a6b0c3d908f12e9634b834105c12e7600f802f07c12e6e0fc825c8d030eb43404b05811e125c1d68462960704140964afb95f62c0658085cf0bb62c0a580cb050ba22c0257dcafd15f6175457b4417973a2e9420b8b9a973b10a42088b9c9aab355427d4d5f80d21aa42044d5d80c603d403e4d5b80120014000848708220fcc09e8d598ee2355e3d2871a9aab06dc35285549aa70324067803283fb07ec0fe868a89ef1aa427b8069092e10226a8c49908c5353e34f86b49a9b03d46a5c1b303c1352633486710522351e25080d69a8b19fc34284f88f1f03d40d981e283d71eb43c741e583d602fc0f24d43872a03e415b4d4189621dac69fc7ad0ef534f614886528d03023c24b845a89fb13f434084f69a77111428a4d39852e098269bc1ff04b934d622285ee9a67111428c4d31822a05ba697c4c7099200ca696c2c306760c52695c2a504dd) (q (ReplayFast.packedGroup 6 0x1ca405d8e771cf2321c0bc815d029a07043818cfc80e301c473281a71ce2017c0fb8b8d179a32140728037070205e4036ce0100d907de02f808304fa019418881f307da3a1c12a87490f561bac0fa80e503ee0874731800500d90876072817500be01b401a812c83ef09a45d641f584d22df2038c07118ca2f3465d8b8d19aa303410e81f503ee05ec65d8b8d01ca017c0d38083007203fc13e8dcd0dce1ba437587ad0f5e1eac37e87210e721bd43858753017605640ad8097024e12f418782a9067619f410f85b319d90c3e2528ce8843b05ec072805f034e020c01c80ff04fa373437387ad0db21c8439c801902b2056c260830f043901c67368cd503660194737814d04fa021418881f304aa1d1c3d786ff0e921eac39e86eb0dbe017c0d3802f01f6398c69480e5017636ec24185a9183e05ec01c801900e20fc4205840917bd307e2d48483175a00dc00c807107e2102c2048c1e9a532dfc0bd8b7c99ab06cc1a8c0651b2d0b76372861505ba31ac5c78cbf19b6020c0d3831100b60a1c0f982550e8e1d343d787950dfe1cbc3948351190e038c05d862118220414071808300ca05340e08e6b19fa05d40ae87038a5e073a310c08301fe05dc0ac435180ca06cc0a6801f01f637e216ec6e50c2a0d446328cbb171a020c0d3805f05ba32141c086210e0630323a8c55f085638ca391c58900651c0e0828065029a0704675838101ca1c0c2ad81d28e0709f439987a50e063924674462181ca05dc7008dcc85bb06cc65d8065029a007c74881b300ca05340828c0d02ea03ec01c80e5034e020c13e8dcd0dce1ba43d687af0db21c8439c870b02b2056c093830f097a08740f78dda843b017c00c821b043a15d416e43518dca185474b80650e46017c1a88b83189e129c5f78105029a070463c810507020684072808504fa39ac0ba8da10c23122463b44a787020684072805f010a09f46e686e70dd61eb43d586fd0e621d4c05d81d31c2a129c63b435183e6017c042827d00ca069c18882550e921d1c3a687ab0f5e1e5439e86ff0ea21d5c39483ed0c2204140a681c119aa039405d8dbb06a20e0464b8e4919290d462d480d301a2069c13e835105521af431086571b02194c0ba8d290a6a057266ac1c1034e09f45d08e49173d0fb613e808503e60c4412a87470f5e1bfc3a487ab0e7a1bac36f81a700be03fc7318177170a039401c80bb1b76006403884830b520e6c1f6840b0812324a308c27d010a07cc18882550e8e1ebc3ab87510dfe1d243d5873d034e017c0328b7f17ee03941c080bb1b7638541a884830b52195c30886bd184e194c06080d11d1e0532391c08504fa01945c58c5d190203940d3831107023a6c6048105029a02fc0e08cd51d3a1ebc391874704aa37240098e449d3b016c37f872f0eae02ec1a8853303a53a6e0bb8e2d03993a5e74b86149d3303946e64e97836601940a6801f1d2b06547484df981e237e2749c03901ca016c0d9808506fe07840ba81590e4a1eac375806c9d2303c404fc089013d3a3e07d801f04fa37e60448e6302ea027a372c6150dca31ac65f8cdb1bf22f3c1358ca3048233ca73cc0650366053273bc08301f604140ac817b182137e666d8287010607cc18882550e8e1ebc37f87490f561cf40d38df9190e017c6dd8cff0b6a33e467d80eb017612242788cfc9bf301940d98e79029a05d407d8e628dcb185473b8df91d1e1b9466f4e7d891233a2372c0ef0dca0cd473e4e8f979a3a3666f8e8b848209b46504e7d9a9e0c2a6fcce7d1bf23a0e7418e8984d22f4a743c0fb020a398c742ce8502f205dc5d64e85978605ec5fb4e8384d23a061338241178937e673081f3010a017c13e81a7062209543a3874d0f5e1e5437f872f0e5238e4731815d01f637e413e8065191603a41c081d1029a02ec0e0852f1a2d37e63a387af0e5e1bfc042805f04fa01940a682670482070463e8cb301d20e046fc4e3981de38e273fcc8b02ee305273ec0650366053407d81051cfa39b40f9827d1cc605d46a6839317a605ec60a4e7d80ca06cc0a680fb03e609f473c81751cc6398273dc24104ce315a731c085034e0c4473181589cf303d43724e77997639ce7398cc69ceb157466a4e2d810a1ccc39787a50f5e1d2c3918e2c9ce709041338c9e8dc303d40ca86e48c2b18543708e6799ee37f46724e1f995609046824dfd9a0a09041338caa8dc337f46358cbf19b630ec04181a70622040402f828703e60b6c3704dfd84fa1c9c7388e671c3e37f4736c269177d37f616d81f3010a017c13e83111cd91c9e13e87271bfa399e6328c39034e0b6c66f81010287017c0a18e4380be09047218ca09bfb37f4730c2671cbb315c1208c6c9c7305d43724dfd83e6021413e831104aa1d243d5873d00be09f46c28e5905b609047334d99834e017c16d8dfc8e4f317461a8101034e32ec188808504fa37840ba81590e4e1e943a5825503e2327c1208cc68c2b18546688cf718e22e5c61f805f00ea1c5608081a50dce1eb438a8e2680eb039403a842b1a3d311e018802f042e358409a47199c9212242ae86fd0f5a1cb43bd81d3054a12d230ace5d0c2a32fc65d8b8b18ba30d40428311034e040462381591b32320438c80e500b6021413e8255000e334c0368cd70dd6197c3d587531c2936660ba805b04fa03c46e48d990e91) (ReplayFast.packedGroup 6 0x1a943674d37848a34c60ca86149a4309a45e14cf7834a040409e4cd78536311e24f80d6983f065c6f04b9b866a3782485c30117211ebe3bd84b08f5b069409e47ab8d9a0a6c1bd47a98ce224c23d3c6df0e361ae239fc29b01ad129e2538c81006a39cc5c5873f198d1e960ce8177007201b239fc73f1812377c61a80e90e2a386c669842d19ad1e861d283e48f0b013c09b812d014e00b46b082168eaf04046e786e71b621da239fc05b01d2067413c808502ee03fc01c8dcf0dce1ba43768e570e82363c37a815b024e073c25e87278a5e1452253c4a71cdd0eae1d583a90d151b960d48740894f129c66344b98cba122c25944a7806a0c061c780f1036a06540f041f18d4a151436741ed8dce01c66d8813c806b01c40f6803518d6336c67b81f305060c440a1c2d9097101d60bd879c806b01c40f6807518ca00d45e6814319ca3a345c6803701be07c46c686ef094d07c60d3827b05b2086c00981ef194207c418044a780de10bc6764301806e037c6e786e71cae376c0ac41f182ea05ec0f88c0c8287339417c8c3905b2037c13d81a70202050c6ca8b8c82771cfc6ab813a828709ec0a141f1820a388203ac1ed006a01c416c8e6d03e609ec1808255062239a201ac1ed00e20b6439381f103da01c403a8c6519ca2e340d38035190a0e0437284a718191cee0ba809e894f0b643b18c3919ca0e0413d873b0436001c0f784a700d91cee16c8763187233941c080e50e7e363437a86ef039a3864253c1750eae328201ac2d9006a07bc650815780a23a5201ac27b0436363437780e51d32373c606803502ad0d3e356830280eb07b40f8807105b20d3c2538b970dbe36343778074894f07cc13d82d90dbe1cec39f8dc70dea095418882671706313c62b80e5094e0e043b181a117de30b43ab817503991d5e082805102591d3e35682fa869f0b641a78b970dbe36343778db31d3230721a7c2d901e207cc13d86df0e76371c12a831104ce315c0288195013d07c60f6807105b21c9c0f881ed00e20b643ab8c8519ca337c074827b0482328467681ef043636a43a7834f0f091d5e3ab8e608f3b03fc3c9475783e609ec36f873b1b8e09541888dfc83e307b403882d903e21c9e67b8c6b19b60a0c18881f309730954180c7491baa086a17cc2f90d060c020f8c04701de07b403882d904f607c46728727036601f4205879d0eae0dfc66f81e91c86155c3a18ced0e5233a432f84b90f3f1194051479d81da33a23cbcdbd07e91d5e66f827b1c8636a4676874f05520d3e32f8ce883e307b413d807105b207cc36f873b1b8e09541338dfd062239720f6ccbb197e39bc62e8cd1034e32ec1418311197e01c416c80890f3e2e2c0728db9186a01943d08c8107020d3c3ce87571812371c027810504aa07b400981f10066381c64f81750f2e029a3d0cc5d1b7230d40d981a706221e943d0819118111e8662e8311034e36e461a81b30f421e96078828303c237241bf874b0eb60d3a3d0cc5d01fe03c46dc8c35034e0a0c18881751d26381a3cfccbb1ce632fa03ac05b00e91c6607687188f3b067474d479b835236723a8c05b0ea11e5e0118c468e3b017c38e479581ba36d236dc0610db513de27b84f88f270a0c731478d80be396a3c5c0e71c691e262448e128f0b09f470a4777833e39523b4c19f1c4d1d8e0cf8e1680e7016c039406f80b601ba0acc08302b1086e02f821a82b7020c0ad415f8106057a1fac06107e91126043844887e701841f943f980c20fe21fbc06107ed0576041815c8443017c110413d80ba04f209fc05d027d050602e81408277017409d4447810e111a04bc081012d095604282548ebf1eac3cd47538f561e22386c7ab0e191d063d687408db31eb436c474d8f5a1e823a3c7ad0eed1cf63af87a88e731d7c3cf47338ebe1e5a397c75f0f191ca63af87848e431d7c3b4470b8f2a1e9a381c7950f391bfe3d287928dfb1e943c546f58f4a1cca36ec7af0db91b8e3d7876280331b8c00c46dd8dba006236cc6d9003101b6071805b00d91bae18881a705060d3a372c05b033a039401c817700d91b7e02f8e368d73040402e8dac8c4306743104615836a37722d9c69f0d7112960468d6688c302346b1445d811a359222dc08d17351026047845a814f022405340a38112028a1f6c08f08b90c3e0478460845f019c1174265811a099212ec08d04b9097e046825e84c3023413042dd811a34da131c08d04c5087e0348408829b01940a6407d80c601f2050c0890141029604480a4843b022c698416f811605ba0b6c08b02d907de34e86b482af064474840718c2a01c46688cf719ca39a467b8157191e31c40ce8ce51cce2e5c05d8c1d020a017c032814d038234846c0817501d201d437587ab0e62156c0e740bb81d206740f9808304f6017c07f81770072373437387ad0db21c8439c8019017618820abcce519ee39a466a8c1d18e2399c5cb8cf701ca06cc67281f3010609ec02f8065029a00b400f8111021e3a440ba852903ee02e40d48d2109e61a2c6e686e70f5a055c48582670afa085c65541f78072039407f81f3010609ec02f8dcd0dce1eb436c87210e7200640ac80bb82b636ec6c2857509820c4c34c867c80e3185403286e505ba01c46358b8f197e336c5e78083034e016c143831103e6036c12a87470e9a1ebc3ca86ff0e5e))) (q (q (ReplayFast.packedGroup 6 0x331a142c2851b851bae1bf83970dd60b6466a8e5880e300d4079808900e22e2c62e8cbb179e32040718c11000e33441478c35007600e464f8c09032e37c261ac0e3033a016c0418dcf0dce1bb46e88db10dea073c61d8d851869321e0e18372987701940df80d70906370c1428cd903ea39d46694c2780b61c9c3a0400780261b9c6e78005000e1e4a009c3110506395c3a28c6b00260952608c0f302ea05dc6de8c08979f331c61d8071171630440c88c090072309c3738bce984f317407f8cbb1cae309c635c311034e056261dc175198e304601a8c5d197601c46088c2786023342608cb8b1be2327c01d80f305060c446e487491ba22f3e6e780e719a501c60388cc6971f070c0fa47a98986080a3d2c55f09611e1631780d680e3090c01ac071006a33ca3b1c05907c11c562d4821e894f0b6436f403580e200d466f406d806e05e4036438f85ee0bc434541f58536351a06fc57d0c0100d61348071006a31b205dce1b1c4612c201ac07117a607d42538071006a037c5c8819d01760e3c074827b187a06fc6fa80c11a623452381c42b0abe386c6e981ce871f03a438a8e1b0856345205dc0bb1829037e3d4807180e2037c1c78cbe8ddf395c0ad438f99b62f3c1c78b8f006e036c0f982811b9e1b9c3a2825504d6376a1c7ccdb179e09041358ca281bf01c401a84a701be39941c786ef179a00dc0bc819d01d20ce40368dcf0dce395c6138c0d1bbe30e408087631a5a0562377c26901762eb46ef80e91c0d0e3e1c78bcd1d162e322f2c46d012d0e3e1348e8116f9037e0388e6500e200d40fa8bcd190a3a2c5c68037071e037c6e786ef0e061e9461c82ef1cf200b400f8111021e09b41858ca10d5e1a7c10b8ced0d16163c2ce857d19ce1e1421386570bc91e9601b8dcf0e331b9c6d88cf6894f31742538cba80e300d466b8719197e31ac66d8b8f0602321c67d80e3033a02240388c3b037e377c3d28c1099f3157c0e747a58072038c0ce808305021e946e7837f0dce33e40608e1480e3040403886e71c3610b467f40199aae006267cc0e70502017c6e786e71c2a1d040668cf88e33335c01a8719197631945c68cfd181a377c61c81a5020233b46ef8c3901ca38020f6c1ed1c3133f663283390602321474c86e71cae309e31082bd06291c666138cfd19ae00d438c8b8318ee375c63d4c4585860c5a38ccc2701e2383467e8035188a1c62698c75108560dfc70d8cb19c2a1b9a622cd311bbe32c46eb8df7188937761d283e09963099c6ee8cb09a6f00c41f14d319a6e34c46ebc0d9017e030413c842d0cbe386c3738dd70ddd38360fa8c4e9bef03a4706842b1bed38360748d270e2a10bc70d4d8582021da269bc0bb1841309e67e8cd7184e2e0c69b8bef04ce377462b4d3783e609e474c82671a6d309e67e8719184e013c0288d849a4300241f94c27984e34826fbc7151c3534c605d8c249a43027c6908d849a03156c0e78df7027933f62538c5c99af00d47068cbf19f6022403180ef19f231ac0418cdb050207cc02f804700fa102c67f8d31190e067407580a308ca1c743a08cd70ef6070c258855d19f933e62448cf9038633f267cc4830916035c14d8d0099af16bc2da8d0119ae33e2706c0351c1a32ec7138ce89c571d046d14e2781da3194041827b00be011c0778063011201f42058ced0cbe027c0518465032a32140ce8e2b1cfa389c0e18cea9c571d047154e278906122c06b829b19dd383673d806b0e312e6e016821691a3136409347a9808e2e6c3d482448f0b234415289308e3300d425381f50e32065c01a84a703ea1c6460f8785048d309e0cb809e984714bc39fc13d1c1a056a39ac483184212242458c23184e070c39f4719833a07cc13c871901de2dfc5cf817701fe373418680bf018203a40ce805f04f202146fe837306fa0dfc0e6872d0e6a1d0432e8e1789122e8c3668ba09bfb0b6417787a717011cd605f80c104f21cd43968dd78eaa375c70a471983e609e438c825504ce0c4c1684d21866a1ea660088d1054a1ea2600c6010afa162c10b471983e609e43a48dd504360b6402f80e9010a06746e38e050e961bd46d7871916fe2e7c0bb86210912122c0e6830d17422e8c1bf8d208e3307cc13c87491baa086c16c8dc50e9636bc0ce805f010a011c5cd824104ce028c6008cb51962119431085af0e320c3465b8cb31a431b341ba4bf7832207820facbf71a422fdc0fa84a7006a37f40608e171d1138866e7803717a5385e0da80e504f20e3c70a86e71b9e386c01b8be397c210b45f14e1583e636a43a28e138436095416c830d06e537f65fb81f5006a37f413480e517a6377c703cbb3034a04045f18e01885e37e26fecbf703ea129c1348bad1bfa0b6436f8d8d0dde3a626fec03504d22fdc5e981b5071e0784199837506161ad634d86b49beb065c6dec04f013d2fde6de8df517ed37e60f68e1a9beb099c63e8ddd832e1e126e6c1591bea09526b3c30d02b12fde6de81f504ce129c0f982791ace2fda6dec1f5006a0c04035824a9b7707f410b4db99b261b7a6dacdd100dd36b624f8d97874a087a25cc0e5085612e26c2c1f304f2099c6008d679d3234de37387451bb609520facd371d0607d269bcd37170a322c120826718f934de01a8d371215343e68c85b51a1d35961ce83f49a6f00d40ab8d369ac7) (ReplayFast.packedGroup 6 0x6d46588e19072e055e0ab8ca6872f38640da839101e6022414786151c36120c06b8069047a32bc20d8cb4800f004c003803500e20e5c5df826b18ae08f4636439798e20e5c0d08c4f084e1b9c70c8dcf18ae00e46f8819117dd109e14081f31b521d1436f834904a90e5e6388397189e31b414081f3084e12fc37386ed1b521d1437a86df1c4a095225fce19047a315a213c0f302ea37c462b8e190dd2029404f86e308ca013c0298bef18e631ec01d8593084e048c1df439798da0e5c0798c71050207cc7178c2d036605440f4819117de00e46e786e71b521d1436f825506760d2c46b84a78d4a151436944a3806e1084236806f076b37fc04b43a3978a05e463e43138f362f4a0a8c1b302a101d65d9807517cd05560e0814c82a30e5c0f04007802601c414081f3010a017c01a84a70272001c0d38be106262f6c01b8dcf0dce1ba46d487451b96363c36f8dc504aa0b640a8815519aa025c36c8c1d0aea049c25f83b5074616d46914313834e2f8414081f31b66307401c83131b9d001e01a80710026129c14081f3010a017c00383ef04aa0c445ed80371b9e1b9c37486ed1b521d046e58d8f0dea1b7c6e282d907e2307466a8c8f02f2025c0e784a31a3d0fc672b83f087df0a04042805f0e92371c6e88dd51c0a373c70d8dc5090600f401b840b07de16a45ee8d9717bd001e01a80710026129c0038d05000e04e435c828103e63864189c6e71b521d1436f8dc504aa1a6418982e289830a040f9808500be03fc01c81771b9e1b9c3768e570db21bd40ad81cf0982309a003c28103e6021402f8311000e09540ba87491b8e37c46e88dd51c0a38646e78e1b1b8a120c01e840b07de16a46568d97195d0fc607f817b0db2056c04b81270aea0fc426083b507451d660f9875905b22f4c66a879b80ea3052253c28103e61e6c61f8311000e09540ba87491ba238646e78c31006e129a3cdc2811822365416d8d05020207b435cc23d1955129e6f88bb2802701c401a801302ba0a040f984a7017e03dc07980f916fa2e145cf8179033a1ae45c08b911bbe310c5bf830d01fe373235cc19d051e0a040f9808500be04046e6830d0f360dcc1bc82d90d72355c723848b1c2d1e6e1c68b90894f0a040f984a70f361d2e5c08b91037e0e346ef8c4316fe0c3412a874b1b5e18845c2833303c11e6e5c8879b16fa09ac11e8b8697470e340da8ba19c7614ba3cdc38d02020694147828103e602145d18dcd061a37f41b981c317421e6c2448b9e97470e345e481a5051e06d429781750c2a06d4044828f0906035c00d809e894f2e8c2534c359b62368a5c1c57d0b3d129e2538c351705310e0df828f071a0bbc1b94c35894e32ec03181bf051e022406b8483050230d40ce81a9192e07d424e8c9b192a324c2dc8dc50e861cf43128659193130d603181bf051e022406b8483071218525c1ccbb048602243938063051e0a04042805f179230d46178b830386310c6408e470dea073c2ae8d149903070c6408c42986b090c044872700c60a3c140808519162e0c0e18d1719021e6a5c1c281010a017c06b84830c2a0dfc6d04727833a069461744a7894e1c9c65d475b86660de2393c391032a353230ac28103e6021402f8dc30e0a37547058e12894f129c0ba8cd10a5f06d41c8828f050207cc0d281011b9a0c341b982d90f4d129e30a81039bc22f4a009c071050207cc042805f006a040c07b80f301f22e0c5cb8b8516fa2f845cf831102f238b46e682550026073c0028dc70de638142518096820700d4081815d9706090c636410380e20a040f9808500be00d429784a717c21d6c5d18b97170a0c443c98e2d04aa040c0e7874b1b8e36bc702872702b92e8e135823f0486329a3adc179170a08fc1358c7c894f0a040f986eb094e2e5c18880751c1e09545bf8b810e9232fc66a44a784d6387c14081f306221e4c12a80fb0e9237545c584a71cf11bae048828103e605d40bd8b99172e34a418882550e921d2c6db875b1b321bac6a58b809733328c14081f3062209543a4874b1baa1d6c5c58d4d072e1bac60a4b8b8486396436f452f80e20a040f9808500be00d45c58c3517c2327c5cb8b7d170a0c4470780891c5a09545c081cf0e96371c0328daf1c0a0574241852f1742070427880d717320a442498ba2993f01c401a8be119460a040f9808500be0c4470782550e92371c6ea8e0519a2090c6e28d0f09e2327a668c243187930d65c58071050207cc01a8c35172e2df418887931c1e095407f8b810e962dfc0d9875b03221bac0f04c35971601c414081f3186a2f6c18887931c1e095407d8bb30e9239e465fcdd5094d30d65c58071006a090c61a8191181334140f9879301fe30525c5c0351716302471c8cbb84862f4a651c2431a09327e1218d171903122468a4b8b971605d4038828103e6021402f8c35172e2df418881a7011209543a48dc71b6e38146cc8483170230ee0328e50986b01c414081f3006a37845ed831104aa1d246db8d9917660e546a64c11834e069461f4b8b82ea2e2c0384c0997922df25f0c1a7033a323a5e4c1751bc2027c5c2804f02ee2dfa5c5c28103e6017c01a8291010a2e2c5f08de1172e2f245d14be1810a2f6c5f28bc98622069c2458dd897172e7c6f08be080e300d465d807117162f225e7c56f0b312e2e1358c9f047a)) (q (ReplayFast.packedGroup 6 0x2e5e2c286ab0d150fa624b83e88a6b14d430e86c09723128469e4b8d8ade165a5c5c3090d7504de083816c826304dc00f8130970f0f3c2cf4b85898a137a1f4c3ad043d0f7e1ef802307d12e061d383e096ff0aec1684b7d898a1382485c4c509c90c6619e83188c23020404286108f5b0f6427247a78d5a13fa3cec6ad05f91e6e158866a8f27130c271475987a6139a3abc2bb06820b8a3a5c6850b42167c02c83a907c11d2610980328e7b130c27047358afa17ea393c083010a1462391c3d30b3d1bce2c080328a2f14c428b46eb8ce61652370c5810afe00ca36fc4c50a451b6e0b286d989961492310c63b01ad18560ed81d501ad184615282708b7f048c0c145758afa1682297c62d0cd1146615e831a898307e412f44bf895a11c2241c1cb0301109e2b885f0883712f428c43f1852a0cac6f543ef8d4a1b5a02fc05f0ee637046c68dc3001e392a1d1c08901e2035a1a9c05301410c461888352871b117c23183a709010e266e5876c862736c437943018b0617ea121ce3d00dd086e5e1846d192107ce02380a082bb152c0a8c4cb0a45050e0dc810d02d902be28f821c815b1a9436840758d1607f4019857f042d01ce265853d0a4501c60d9839103d101b62c58722806b16ec2df868a802715142b14007800e01b40098b8d01ce33a2009c035002601b6003806d01ce31dc003806d01b6038c05680d900e200d40578bc300e601d45ed8bd3036a0e446ef8ba1176501d60f9831104aa1d246db8dd51b32050c5d94073975a03fc03a8bdb036a0e4414780391c2a1b9c5f1807280eb07cc188879304aa05d43a48db71b3201d40a88312815f02bc00380d91be902be003806d015e039c0718c9501ce0c0468a410387560f82057c00700da039c0718c95000e01b407380ad01b201c401a81f31a3e308418880ff04aa1e4c3a481751b6e366462081511a2901b601a815d000e0364038803500da02bc081821b16fa03745c28b911bbe2e8c5c0421b8486086c06c8391036a064c0f041578986137a081c0af183e2e4406c838d02ae06d45fb40af83e602b406c8103015e34a45be80dd170a14bc3a540af848602bc10dcbd301ba322a057c243051e02bc05680d9072206d410d8d4d047e1d6c35e83331a860dcc32b82d90dbe1d0c39e862707122f941358cb6871318b431c87d30d71086e0da839101b238ec2978c3c8207040c485815682071b8408141ed87120ada0accd490ac501b60368007006a040c0abcb8501d62e7a081c243191603ac68a406d80da00d40388007015a03640ab8103172202b411f815917b609ac655415983e60c4412a87491baa2e2c0a1c6df05b23352081c1f3015a090c5cb81030622050c66a4157823206445cc8157172101b60388035000e03640368c0900e207cc01a800701b201b41218b970f3a2dfa0abc1510486040e0f98b9717020c446cc8def04a901b60ab8e7f02ae2e440ba86eb00da35341bf8de10eb22f6a036c10300d9055e0ab824316fe05dc5c2415782ea0544121806d972e2e0416d87a6800f00d4003806d02ae056466f41cd8c721b3a0accc6502b230346ef8c390202069411e81ed1941056663280391b9e1b9c72b821b179a05ec0ac81cd1871056607f838d051e06fc1778c4306f60c343108159190a06a407c8ceb0a8a07a210dc0391b9e1b9c72b8c65039a30e41808c43190a0c3431041cd8072373c3738db101fe1eb20abc00719be001c038806d006a31946728157179a00dc6e786ed0dea1ba46c78dcb034e017c04182870dce1d046d48e2f187208f465081ef039a392c16c83f1181a041466a814d190a07040bc81cf0ab633aa0abcce502ae31920e6c1ef1c32364c10d415781e6022414381a71c5e30e4032808300be08f46508ced03de38643738da90e82392c24185af19de0a4406b81c11cfa33aa036c007006a2e34009c24319bd001e03880350026001c0368c6d051e0a041c6823d18ae38640ab86e7033638520abc28f0502021402f8e190dce1d0470a8611038631e2036c06d035206740cd828f050207cc0ab81cd0e4e2f0c64b80371b9e1b9c6d487450dbe371412a82d9061a0df43668c9b0b7213c464941cd82ae0734036819b051e0a041c883a282af073403683ef02ae03cc04481a9033a02e40cd828f05021c9c64b80650d7207d424e8c9b192a324c2dc84150db637121f7c19d03360a3c1408e190dce38541c88c8a839b01b40cd828f05020e3470a86e71c32106c70d406d839a0fbc036439789121d02036c39706720a745e98c8b070601b21f7c1cd072e0a3c1408391036a0e8e70a86e71c410e5e0f9828107de0954186828f071a310c1cb823d05021304042805f084e1b9c37687411c2a1bd40e18c7d074630c425f8cb2898300ec1358bb30eae2f0a213ce191b9e00dc5e2439798860e341478281036a38541b9823d0dce0b6470c87a7186107361cb8281084e1b9c0f9874504aa0c3437686f51b521b7c16c8615191607342608c14839b0a3c079804f013e05d40e6837f0aea0dca35cc065037e035a30ac4270dce36a436f82d9050207cc3a28255061a017c04287411b6203cc044828f071a310c1b980cb0aea1cd407f84c1027a30ba2bac1971b0112fe0e781011845109e70c8dcf1c3600e420d8ca71be2065c612842d1841106e11e842f19690e5e14782810722) (ReplayFast.packedGroup 6 0x1c7c399853a882f105c20c8bb69797084416b4bb7882e01a45db42818502371220bc06900c6105a5dec19f03a52eee33b82d2976f10ac2178d2497631dc46e08d571b86003409e4b818af616823cac6850cfe13ea2e5c0830f29171e2e5867f0b8d1eb626187ac91131a3c360427b83de09ea43bc33d1ae921c61d0844690db06946ce486b8dce1dac1f943898712025a183c6a1060e1ada431c339060504ee09d822090c307a419a81e290bf0d046b7406780d2019c42dc57b0b9100263768771082a0fcc004806e8bf317dc2fc85c284f709ec38e4851873a103c1f942898512392a424c4df0265211e25888459b6a1dfa421c04701de01f241cc49f043d180e2c18602906f11dc40ac3a70811204607f817b02b5202e35386d08a3f147c6bd4805899a0ec434547fd804204b23f9c5210d011c1638286248fe30f7402a85a48fdb1a2c2f9c49b0be60ec41f647eb91261f9e09188f88fcb22ac2e888a88fc718cc3efc6a30d9d1f7626187db8d5a1a2a3e1c5710b291ed6353835f0da51ec6265852307d213fa3bbc5db0b2f165c33986b28ac306d45df453f8af6167a295c5a10b3e01645c04475812a11d2293c6ad09e9145629885148a27181c220c5730bd50df61e283d700650d2600f8e52862f0d041c2412f80a6029a08eccb9198e17a4667409388061722003c7b707261aec0498335023a001c1c987f11846023c044808d0116213c04a812f04a6220406f8349062e21ba1a4c87d109e031c062808900560074620853f10be0f9c1be888907720d2c5ec412f811202345e54093800e024c1c9812f184631044378c43109e02240458095062f054c5dd42db8d3215cc33e412f984604ba128c6a31af1060e161834b182104be1c98007012621e40978203110904be427885f011e00ac00e808d095a04bc44080df10fa0f9c1dc8d0a825f094c6704121811e022c293411d800e2054049c3930d75001e1c98c3f011e024c19a80070fba202c097811d00e6201208ec8010f62022403f808d0116054c20d8c230ffa02542208bb91762060c0c082510242047400c8776825f31044028153011e022400e808d0116317c5dd825304d620446008c52800f30fc1c98335000e04bc16d87c31bd90b6e044808d0116054c1618c5f177630ac134826b18d2314c18b82db0462316a1a3c5db0d6504be1618ddb05a62ed410581190fd6138434285a0800f024c1c98335068e001c12982c30112009c00e808d06362f2c0bd812f1815001e3e9809307260cd41a38c2305861a4c0478089011a022c2ff86010c0a1a142b685290692001c04a8bbb0c5a054c61e86c310e10d1e04780890fce1f8c1a3847d0fbd0d1e16183470fda094c608833906961fcc29f87e5097a34ec69a852d0c0a1b521a3c08f011a2ef2003c2c30112022c003884910d60d1a003c693018e023c044808d0052022c06f86010ada160c11780070692025433e8bbb0a26214443688670bb60ee42ca4349908619f425e88448127024c19a87b284070ac433840938f6a140c0ba8557072630fc161809304061584295886302a630bc6f3833906922182295c08f011630c42658861184a14aa2b0c2c3188215845f483168ac331045f48c3f0726140c101809306960ce43ed834985860c6c2c78c3f018e022400e802901161a94368863d045e085c5db420381260b0c349820318821f4c16182530ae2304418d85ed0672054c30280ad1879080e047808b10b6094c2b8831b0cfa054c25d852910a1024e2ab808f011201fc046808b0a0e024c41c80df10ae20dc62084c310ce080c0a98847068f02545dd40938586094c6088c5f186e2f2c66f8349068e024c0bc8d9d090a123c2b0483982ea0224045887710723104261886b04062fac5dd4bed85760b4a1c9c3930f6d2e9e3548e4c87270cd41c947058e161c121c9c393174d2fae04a88488f871f0462087c2974f2e9c3d94bbd81be1fac5dac2111bb52e9e013801d025a023c044808d0052022c5d4825317d62e9c5de87d301be085c3e6821117692fae6138be982a61f0a5dec26904d605f4626823d18912e9e044808b174e09a41358bed047a2fa25dbcbb704d630a462a4bb797622edc16d8bbc978315c42cb453f811e022c29f8526975302345f58ba902f205ec5f94ba997d602240468ba902ee2f02435c86b0fd93106047808b18811f063d981230f81310e19a87f0988313142944c2998a20b6c6144c3f818a009c0a64beb811202340458bb9189605f45f54c3d90e20d2c4024c398af61a2a435c15310d530c6047808b099615342954c2f8a061f8c0a98316984f023c0458e5e90c72144281886290ef216c2818876984b14b41a58d749847023c044847c984318b43374c1f895a02545ea4c1d80a6028a60ac6191af930461298314981b0814103868a9813021c247874097ef06ec195816c97cf03e45f2c1b501ad2f8e07c8be1836e035a5efc28d08b5012e025807c97bb177c2ed8ad895a317542ec85d115a10fee1fd8032979301945e44bdb8ae216625e9c2a507052f3634a86c48487090c1f94bc980d213f2173c49f0d9d0b7e16f867705cd2f1601b8469012d2f0e71184b291a301144684bbf811a0a5406b4bb389b214225d1c42509b22e8c0374bad82260ca46bd854d06e92e8e6f281269743044c6bd4b9f80ba366a5ccc0590065)))) (q (q (q (ReplayFast.packedGroup 6 0x26bc108856f076619c44cfc481053a024413a47e98666267a30eca9b1436187430fc43f15f1187636d89a3134a1fa46b9894705761a5c1a083171b320b8c16983830c3e187407e8c3c92bf0cc44af4a9b9436158c19985031121286e50d8a9b15ea048c5b48b97842233ba5b4cbed142d2bd60918af517960cc454c4af58ac6048c6b9817f16b52bb66b98b689537140c2b189169437048c5768bcb1536048c21f8bed1436287470781f714292a6e0918bcb15ea0cc46b98a9a95eb0b1421f85bf82460b5c16986790be2093c13582670b7e0e0c0a78339065d05fe6f5817e95db048c5768aef85ae0b4c33d867709b6164c3594aed8ac6140c489497f856638fa4bbc6a9080613d234cc6991bd1256e1088bce8b37166c6e78c908b370ccc2cd8977130e26046e7843f1c1e25fc4ad897d1a620fb424d8df492b710fc4c08e0f12fe373c6c586050b8e08643cd822b12b62bd44a149779c2625da4d3c3b308660ddc2118ab292ef166c4bb8aef012a2c6c1088e0b04e925de709859b087e373c4bb89a7066210fc7078aed15f3362c302866895db373c58f8b1914f637bc1f683af07622e5c6918e1913e925de4d3868f1c1e2bb404a847312ee0ecc359842308662aba576caeb15da08446c582d10c0a0aec2e3822b13cd2bd615d8ba4934f2bcc590809512ef08446c58e0104e9166e1998dcf15ea2be44bb859b1c26267a2cdc2110772166c4d7856f8b3215bc0fb89a68b37166c2e88ddf134d2be67098af51b9e10fc57c4e198c0a366257cc33315f1385e1088b7e95f3385c57c89a51c1e377c4ce4e1792ea38561088bcb09b22f6a57cc3b9084e11cc1358c8495eb384c57a81231c2e2f2c57c4af59c262bd26facb810b8e08c43364afd84162e0257acaf502462bf404a85bf029e14941d78df495fb10fc70a8e0f17962bf40fb8af695eb2bd470bc0951bd616fa57ac56315e938565e58afe95eb048c28182d704222bd2709cd311be9383e2b986190bd53836302879a9c170a743384ce58d5632aa12fcce504bd09ce04a82729c0f02542394e0585762fe2700c605053a19aa6ffc22b0b9137f610585a69bef048c66d44ff8d5613fc17a85c69beb0fb46f7c49b0cd12fe610582d097e334c41f64baf97e22fe40bc8bae9bd7053c36c4de589a605ac2924ddf899636026ecc3691baf1a9c3694cdb99b6136a5cbc2c5172d373e1d6849707d92c36219804d087527c624d865490d327c41a08b0c90b314c41a08d748837020c434841b10b1328e65184fc9b9b1a943454dc99bda0b4c15d89bc9b8b072c4894dbd82a625aa65bc08f006604b465b4db5922636a628388dc9b470c1417c483b882e20ea416c417105936860dd83789b1b00946c64d9d899a00ca6cdc6a909ea1a143264d998d2e0d043614d958d261aca6c9c22b0b8d363606784629b0b0ec42314d818d5213d26bec6a90b9934c61d88d3099cb0a346724ac78a0614145634d798d0a19fc27a4d4d86721b0a6a5c3cf0a7d35261d9859e9a8f06e4086816e9a87082c2d24d31874e167a5bccb791a2a2d225ddcbbb0d6534a624d880508c534960e581849a471a742e14ad98c12186456c4d178246226a68ac4bd0a29343e01982cd1a17133c3454c1b899e05243d34c1988063242307c60f15bd304e0918bec8d7f304c60d86bf183134161e784369a0319e41694cff8362035a67ec3db090133ee10582d699e717645a64cef82460b5a675c5010a062b4a673c4030b8d20ce20b883282ff072c0bf4ce5852e19aa149c1ff05260992670c69b0da5337e083813483cf06c40f34cdb8cf60b4a66cc2970ca1211e073884699af068c680470381ce1c0a3a8c0e70ea1334e2e88c508013039c0044cd181c6073a5d6c1c317590c46141831099331a1c64c41f5811207d2038c0f900e12f762e88bdc8bcb03842f24be7851e2f9a251c0e109451e26075878898d312146344c57837a315a65fc1bd188530060798c52971b00fc60047ab8b9e2e322fac1c30f5504560de8114815f06f405744a58bea129216ec29305b9215642a8cbb8102021413948558422215265bc3a709c932d639388209967128414b80d6996315cc2f84caf842209ca656c16518e532ae16282fa994f14f42b14ca38a4e3352650c69d1ad5327e1ac86d099370d7c40547018e02000c0088242993312941974c978d0e172264ac49b052e17dc327479f8efe19743cf84b2992712840e186cd0aa9324635284cb0a9a13d2647c54d0db129562ed85d514a9322e2ed85d516c132161dc8bda9903223c4468505113131f62ee85d70bc22d9263dc60f15ba181c571460f8c1e182456b4c798af6170a56dc8e50baa237a568c6ad09e20bfa566c5cf0bba176c56d451f95a62b445664115822a147a0fac06301de07d20f9c0ef03e531ce2628524826f06f409b4c718d160eac636c587006531a61cf8467088d317e2a1861488c307fc2304c57893214842aa4c558b12114c2fd484980460e9c424464d8d52170a325c64b01aa1932629c053013d314634886b2989f0aec33e42898b720a22626c1190f25312e08c873c989311f41f04c438a4205ba61ec19f01d22e7a61bc19f185f03f409e4c2b835a04f2614cb7d07c130961528386980305f406e809697e71c1c399853697d7094c6964be980d20194342867f09fd2f66199816e976f) (ReplayFast.packedGroup 6 0x3212656c4f909f612742aa4cab852e02b2648c6a30da131c6266868a9873363c3b64665854a1992602c37d0b3d300e3048d9897ff0a943314bfd84160ecc2d34be989320fb25e7c52d11112f2e2bd8b2a978318e43344b798d52024a5b4c2db09ae0b4a5adc4030875089611285c89657100c3264b238d56024a58dc57b012525f61aa897c962f008401883e095f301341234af5842a169a36dc54d0db52bb6281850511b52ab62838b1095372c1427a409d813a33f2549cb170a0e2ae253cca110a02278a530c2bb0d260b824f8ca790a0e29824d8c9f30a0a276a4d7c91b11ca140448047bd882e1ef24d5c68f0d261a4451149a78ae6181c2f649a38b92170c1148650933f130c6e642cb85960b3401945a3842a168a4c6c1271b22073a4c4c11905a52616304888893030b2c2c0868a92fb1ab4655497b8d5608ac2bd85c492d311147074853854a214a42ac4ad012a11c2429c1cb070d1dce01982cb18e1117e1d3830e80eb01d422f87728fdf084462582d68fc30f642cf47b18caa19b23b9cd8d066637bc2318031005e008c1d78cb68d431ec4334469b9c2e281a2dfc6ab0b0e1a2a2cdc07d049914ce01780230259120e04a84828a2f160410985a08a2b0f6426f44ff8d521a2a22fc0751bca32b4220c4c509be2df402b812c86db07842b3436b87660464272431d8d5631c20bfc11909c104d6262805900aa139203ac0750a6604d40bf807516360db41088def08c60ebc1d8831d06d50db609a817f16362cac03a836d165a1f8c6ec844086db084458282d10cf2269c2cc436b96fe27e20e6c341070505fe03a8533066205fc199813500ea2c1421f8def08c60ec40e68d230c0a362c2df897c839b37bc23183af07620c7421f86690c0a0dac34d81cd19c10dae6c58b2114f62c644fa834118290c7616286a10d1505fe19880750a660c7409a80750fc6117c1b5860502fd0dae6f7836a863b01d429980750b3604d403a843f063a15c41b68a851c1e29f42f5860500ea2c146cd436d8ae22c1421f836d16162ccc58a85311c1e17c46c58b27049e181428b851510be053c25d89fd09fe1d7e162832e86db2c1421f836d0dba362a3a4c66d0b8e08e421d46dd8c0a366a1b6ccd311f50c7609a88f8839b0c74345413580ea04d458281cd08c60ebc35284f486d7118c1d38d8d011e1b541b5836d01ae19bc079848088bf117c0e6c6a503991a763858772826b01d42cd80750d3a04d421f86dd0666265468a898c8dbb0ccc4d8469d826a01d4299859b087e0ccc57c8991134a34544c4441b80b20f921ddc6190d2a1b021cdc22b19c90afe33b82d0826b01d429981750d3a10fc03a841b0e9237bc2318031005e008c10b81351bde118c1d3839b0d5e048c582875f0422300c5ff8bfd180a122403083bb05aa0b0415f86dd0eda21423afcaed16d11d2621f874916f2158c5ad474982462f2c2b18503169d1bce0bd84728b37159c6f784630b360e3234ec123087e19a43028d010bd51a662b789f08b37008c74a45339a6237bc231444196362c8c4fc8699165505fe21f8d8b08822c6203ac0750d4a323c18f86d280eb166c6f2808f02fe14cc37980750666259c34e89850a0e158c4bd469d8fc21134228808f0d391bce299817f087e0ccc4c08af912f91a7634f86690ce215bc6f8865509021a741ed8033099607f2299c53302fe023c2cd8de500ea1144419869f02ea19c46f8874909011a7e2d385a107b61bca299c5630a6516fe3f38bed1ae627d2299c17f087e16fc29981f70d3e383c57c8b188d3f2c6c1088b7f1ae627e2299c43f0b3605fc2df8533087e1a7c1988a7e8d3f1a7c1088d8b17b618141d9899f0cd91a7e1018a7a8a6723f40ba88550a662c7c1088bc117b60ecc2118a9b156d14ce34786b30a661a7c28388d88d3f2c3c2ef8aac8a671a3c3598e0f0cae102c34f8385070e0d0c1a2829d054619b43028d8b1112214c58785e30a661d7c6e1469f839623da2dfcb2d15f22c820bfc333066216fc0bf456f9c0619c20bfc56f0d3e05fa3d8ce090ce11a7e2cd808f1bca01d43d8417f8b3615bc199808f1bca01d40bf869f0fde14144a7c50312d11fbe6f28451011e10fc4d787ef1c1e26ac2bd8b810b3e082c1ed8b7f0066253c16589a28d3f266c28089728b7f16fc2b34075866601d20bfc17f0ace0cc40ba85bf8b7e1b640b481e08b7f03e433843238d560bfa0bfc08f0b3637942b7817500ea0cc421f8af502fe16fc1918a93152a383c0fb8a908647166c2b78331011e37940ba807515ea05fc5e781231bca114404784cb0d3e1b64191868b0b022fa401983db19f6169a5e7c50114d916fe54b850114dd05fe091859b15ea023c6f2856f02ea01d421f817f179e2fb436c83230b7e35cc5064bcf97da2f3c508417f824605fa5e7c2c513451ec66b984cb0d3e1b640b4814d0f620c8c61c4af5811e166c6f2856f02ea01d41988af514cb140c2828a6495eb023c2cd8de50ade05d403a843f158e16fc19186d880eb0f3c240859f1bc21a1c682806900e91d261ed87489537120450dcde10879268e26585270d5a30e41f4495f8af61fa63558dfe8c3f1ab461c4075879e12042cf85a70d0a19fc02880748c3b03440f0456f9536286c2cd861d0fd2187c199856e8c3f187c3f4c33312bd187654d8a1b0b3618743f486db0adf)) (q (ReplayFast.packedGroup 6 0x18861e9853e8013121c00441f5838607d22e6c3af109116e602e8bb0851316e43cb82888843108401e806e8487002420a8d570ed2005400282428b47020c436459b809201f220bc6a30c921b421bcc59f0a2e0df21b1c6390c41040e1488be2819b0d8c1b080d680cf0b2416386ab00ce15ec1fe837d0b462972065cac71566141c58940658bfa0b742e6401b86660cd43348605003620b441d8417107e206c347833d0d85006e00d80650ce20acc2b786691846032c2a1849b0ace065423e40cb8c2a324c06b40658036354c28b8333066a040c1ec82090b4e167c10586850d0e19fc272812908fe00cc03280cb019a0de417e87f888ff0224047847e8207040c4198aed1075040e00d83351aa6145c081853f0b3e15fc2cd8c271c493996045808f0a51309e33f8685184e13d43ca80330a5a05247384e258036040c29f859f0afe15f42cd8d791aa211e22cdc3e908f1040e00d83351aa6145c1e48e251cca15ec2ce81030b3638647268dbf82921e522cdc67f0d0a36fc71241038616040c06082ad0b3536fe6df8103045f052427d8e4d09f1040e185822f02060acc1224e7193e22a4c42f89b09cd3052417f4e658b42082c1998e6485fb0bf411983029c6f297471b4e65935e376c51b4e25806639d40458089017a03147124e358d121e72716c2ad0c6e19b26a9c3db15e9317e1568a958c6219b24fec0ef014508262bf83cb0b3d006e00d867080570f7457a401b803600ac2bd84c30d521cf4345811905720b4a0acc7c90a0e1efa067c5810426088c163820880570ccc15882ad02b200ac2d3859f046208f4716402b82b20ccc0158e69055a006c4fe83dd07960ab415880c9019e034c52e8379152a033c1e583dd019229746a986ad02921e7411b830296bf0be411885a1153f1a1c33f82fc952b16041098223041105660ac8213042a00ac156801b152a167c342857f09ca04a46a989fc952b056410587f90426085401582ad00360f2c56580c913fb19543344159855a0acc158801b0b4e16841ee8581045e040e185807d049100ae00d83330afa167c2d083cb07ba082c1098e350056105c6ed881a80573104565401b8ce2006c2cf867f0d0e169c19982b1055a08c411e8b5f00360ccc295853f0b4e082c4fe82ad0cd2158c2a18654804b369c374401b8ce2006c54f83330056399200dc01b004a0f82015c2ad05660ac42b581d506f200ac2d086870cfe040c00e815880570854118823d07c200ac1d28c5f152939961598a9f1cf208541f0802b004a15ac0ea81589bbb0cf444e4a9f8ce239f45ce83330566399460e8a9e973b2e042bd822b1cee08546ee4a9f855a1d2c5ce82151ce22a7a713c1c306f12e7615682b1173a1d2c2d086870cfe040c02b86690caa17cc73885231c4d39f63388e79041627f273dc5230a5205740de80d69cf30ac41568b810b421a1c33f8581020608bc026830b049139de35585c893fb2dfc4d847f9882e2dfc3fc49b1936227f2716c6870cfe2d7a713c0d31c5a389a73ac057026539ce1648d7a9ce319a4250865498e31ab46384e6f84a61462736c53d0db1099e13383829cb30f2c26384e49ca718ac2fe4e359c6a394c72881f91cb1342e3548d0a9487023c5214e6b94ba1f6a70cc1631c3139a614682608fb7132c3ed4e67851a0a442fe4e65866614ae29585749cc72f441368ca49cc301642cf45e58086179272ec1f904c5396e129826e8a5715f42958e349c7306ec6bd4a43874e00ca51bce39146e14145214e398a0638e22e5c4690b95396606a825c9cab04f400687409ca715f42fe86010c5e394669884089c870ebc20449b19362141c721475d85361952188c0ff18d61d741884e4d893a087a3abc6970ead392619e83849c6b15f439a860103f238d26dfc0d101aa087c6df4e4589a6058c7228be90a513916291852507da058c6a9416182c21492721c9d713b6140c4f149d38d56297434549c5938a274a71fc33d136938ee15e8c109c73141c5194e378d5a342a71ac6010c62097252ec2c714b9341e06080c30ca9324e2a38566953f1ab41f083a509e9297616480329463236428188da8d8f1b04363869514ba0cf454f49d394620d2c4e94c899a0e157c6444b5f85f60bfc0df837896671ab426782c90d152b2e697803302521382549cb3315962a4a1a7cc930aaa07041a74a958a4e29e6356868905f527f653c89fc94cb140c4db49f193e229b45418501152927c653289f096672ba4599850116bd2b2e28285031595231e19d88c68e0301843804a2994520d2c4e549c586820cf44e24e3382961e9a717c10902161a2a716c0c301a607a2713cd7b033138960f481989c43043c27d4e1f8956199a70cc4d30a491dde1088776889711f41c6844b1aa1384e35485c49c1713ec0aa84f49c131a3c3498a2486f7030405f837a96e7158c2b585490c29012e125804b0489174e2e98b729c0715143f14dff8a5a158a6f7c4c313130aec4c44deb82322fb24c4c98909c137a620285c29bbf1aa43458c6d8b0a31b2112c587044937661e384e49b371ca439b4d938422363616b82d1023219e467084e487fb1aac115858507fa1722691ce17144934562018432868f1a4c1a34d059be612c2680c6330cd133f6159866c99f714b43624ce58806364a670c3b30b3132de1a08a16988f01a46234c858422) (ReplayFast.packedGroup 6 0x28ae44788910a062262514ca2f14be0cec51149bf943a2a7419d8a58937b26f44e7834b145926f61a0833d1379235e5178341067a26fa463c7d5118e235a3eac7d5116527164e287d394520cf43e9834114c928a65148503139a0d2c5154a85950a2a5c2818aa497531f944584aef9a2e240a522ca5d0f3926ee0a589998d5a13e244fc4870abe104425b45e988ce227c2f4877d0ef2112244fc4671d112116073842b108a12da259cdf30965215e3158998903b2e7c2dc8801802a0fca3eacddd113d1f4e19e834113751f36089816c881f136420788d88f770d0471f47b793fe291419d8a848f6703dc3acc04d00f919ee109857489ff130c27f44db8456092a23fc095024606120ccced70d0a3992062c47f018a022404584db033204641998ded0f6d136e013801d1dc511fe00e8027026611fc0628089011606643e08ed90f9a2bbc42b82d688ff031400e802702660b04044808b03321f043e987b308fe2ea416080c9018e022404585e9175e0b4c33d82bd05760b5c1058b810b4e19541d984db103a1d7c400447f811e02240458e8517dd07761ec847e818b3ba40e280c50faa30943dd40c5818a07747768bab003a009c0968ee91db21f043ac87d50bc21efa5d5c01d004e03140ee812d07260e540448bab011a302c1348c0e9ddb3ba43ea8ed90bb61f32775c68f0d85031606280bd10c1257e201895e9dd3080c0e28671053a0e1c3dd4ee784a620a2772c3b302ad3b8e096873c9dc30d7c2534e3b9c76220276fc4a706722f4a301c08f011a180a76ec3cf08fd3b6e70285a09db3353c3ec4c978d06325a3afc08d01160da43af4ed7811e02343004ed582f2073a769c331000d172611585c90d0e0bea1c9c3310725047e3518583023d3b461e78ecf8902169c6f886709d9b00c401782ce8583023404780de82370b0408d82d291172294091888a9d9717444954ec982ea0e2209fc0fd027d0b9617283f69c7b38f45894ec783ba1592762c76b0ec13b0e2438e1f9a822c4a1c4c0e1162611a41c44d49835630ba210c0e7084133ae2348846963f2c7c6758b529a6f141469b4aaf958633ac5574d378a0e2c3a58ec50516392c9e3028888963b177c47c4b198a86158a482c91f11971754491483b842224923e4c50312291f1e28189188f8b2c7c59785cf164d18ee31d866a8c9b17542ed8b188af32c742e88b248aef040c33444ab808a20ea239c6ab060511be2c1863d0bf9006635a801912350ebe1d7851d08c5006600c89131a021ddc48c42e98422165a0fbc583024b100c31e864c823f18f42e14093804234da033c5df0f85006600c857b0b3e0f6447b8b810416352c576891b1ae62dfc4534019812615ec6a7891b00ce1a8c453872311ee006448b863d0b860c04239868080330aec34987c705a6049426b811f0cfa100c2bb85790b92086400c40938af6019c351822b0125019e680891911b6019c2f081f71235019e03388eb1a02246470f88da80cf23ac0338d0112320a9446586a31ad6246c2f088db08de306448240678f92340448c82a511961a8c17488db1ad6246c76286a3060a0d7c115806705f511ce2bd87c90f8a167c5c0837907ae0f1410584d30d160b2c6ed88ba88df15ec6a48d01123212ac23784730cba340448c857b054a232c13485ef122e18f4351833108060192255c43f088a245c31e873485d334044758919095615ec35186610c0a07dc76182e90d15171607a81e285d307dc48d86a30af6171468d82e91d8b36544534ec39d86246a71bce370065040e25081029d87141426188f69d831a942a986d29d7f1a8c31e85c49d7b132c7214ebb8aba074275cc05b01ca09e47234eb78bb6267275ac5311111263607e819f131927f602389fc9d67130c39e84df00ae2c0a758c73d00ae137a729c5831ca53abe083810b0a493ab6315830095431aa41128e7f006528be5508a2f06962742755c0db00dd3aa60d080eb0e0d3a9e325864f09421b4a752c29704c921f6108887c90af084442b4ea385361942750ce2f02593a7e606825c9d3b126429088149d37126440a4e9984fa367a74bc6ed0dfa14221fac3a1091a0fd274ac1c50ad53a4e018802f059e0eaa748c7210df533e60758cf89d1f01245814e8d809204ca73ec0f503d12d965a68b190a062d9238ec011002e1c7244dc8d7123a072c44d47a588221e9234ec3a717d10b9634e862480330b9473e805d00313a2e22a85289c9f016472782169d1312142594e8789860f4c26f4e8380f610ea740c059042d148e29685229cff161420285c887631a14292852907622fa273ec2e105ca06ac09e4e798d4a1b3c2a68e2589321022650c6890d0613e24ccc5830b89265e69784de92bb0d741cc430992ba38941018997061226641bb8e710bb6264c5c089908613328418486b7132619fc2d089910422173c6544e2584163892738c5d506ed38a626784fa9c4b0cc46ed89549537354454d4c9380b2290a0a8c54d02a131ae39d8c6a984f016c7144025807203fc0bb80e302b600940374bb1835a30ba428c49110a12e8e2438850962712341d083f2958f03fc0ce815a9567098412e82070bf521b62ad81a319a121260868cbe907f00e45d1483b873a103c419c4d907790a262be85fc83df124c0f78288905b17dc1f6481b82460b4a3fcc2c306760b823cbc62d0e69))) (q (q (ReplayFast.packedGroup 6 0x15f422a860104b63a2c79a83db17053a2e22a857d0c020c947454099813211f23f8c3dd0fe213927a5c06d0d150b36166812c80db018c0364f498c5a1e6a3efc63d0fbd3d1e2a684f8878f0f1c26f4f45865605c21cec39d07793d0e24383f28f7b1754359406380c61ef27a0c33b04ce34b238cc7191d5501a60d181ce80c701a4031843a9e7f0f4c5c14f3d8d160cb474f4f3b8bf6180414b8e9e930326046874e439c5e13746b84d3f86e23b02367c6cf019a02b267fc47903e520760458cfe8b731cf41f2cb8107c9004640e80110b71147628e84991c85299669f813c8e3b157438e46299e662994245827f0cba18a2074c48b01d11e5635684fb0f2a1a2471b4f399a5e139271bcc711c6d3cde0ba8cbe9e6b134c26880329e67122c32e84b69a8b03e41c882b68aef15ac0db8562860315f41808576996719644918ecb12692f665ec832e905b126c4164a7d9a8a384a4acc08d19651b9604186e48e3b1214075871d0f5d1f360dd83290f99254e4a98a7d12b117ae23385ea8db3059c2a786d89cfb01341f34b7b8246225a5bbc38b036a053c7368e7c96e32ddc5bd85cf16e135666ac8cf69e63021413c8dc29e5f19c423e80f308fa314c23c4f2d89362052795c4df09ce13240964f298416376a793c1bd02e13ace75984f885cf1a941d282e7043d3c961e78b829e47140c45c4f218f7629022c5ca5d0066162c3ee4f1f8a6235d278ec49b08113c6e08c873d1335054e0a98de69e33151c4dd4f178e7a3c5608c8dec9e27009c0964a87950e1aca180c641060136ae6d58730948b031c52e8a449e2324ec09189b692a3254409189fe92a729f44a94dab9b6e33da53eca7d1e222592522c6ad1b562912788c34b1279266e48081231131261e4cd8503130d3c3626584f89bbb1a1c7094a7d867a0cec4a849bf94fa186453f42878996153464786a5028613e2141c287050632e24dec9bd137d1c6e7578f0c862b1a0c3448ddc8503311418a8cf70e360a02173c55105cd3b560ce8ed4804b06740124c7d807a31f26b2c0eb1ac938460cf8e10913f03ac44f4eb9810a3ae2072c0e51c3539160168e4490e312344384c0b88ce302a523c557148d161635485849d7f160c75f4eab806e3aaa73fc6a91cfd2b1e0bb8ac69673064459c4b3b830e2cea3cfc4c31d6105ce0dc817281d303a43cf46c791121b1a1a7c4a1069d391600f8e448623069c1884cab86c232aa2dfc2c70b7d3c3e07883529ae301546b84ed581ba3b52786c12d0262015c5c24f0b8a423542784c2970bee1302783c635080237d2782c12b025231b2643c3cf08f116563f18c8704a10dae35986730cee16541b582d29e0718144bd42b5856a19c23bac7751811080610082469e03089c115864e8ca312843284eff8456368a77ec4030d52130c27a4b9d973a14fa77dc3d90a7d2c9e593866c9df31aa427d4e7b9cf6115c06b8ef78a9e058277ac09504e93bce08782ce979315f45c3801a8aef18042fd82970ca513de2bb8670863b1314620873d0a7a39b40398eb1020e2f241d384f70ad233540a18ca3058a0c741f44ef189f6041470542d5857a0b52777cd751ddb156c1c24e9180860ef4748809695cb2b943428e8a9ad301b430045dd8bba176c5744243890e090a602c19f039d1ff634382c9058e30122c6c5330b1a35a43fe46cf819a3b041b145498d46152432386ce9bd30f3c2d343fb9332149c0a483fa990f0a64643461d818218726cec895024623ea6c8c6a30da529be19d834b14dd31f6212886d90da374c6f94c5599f23644468483f81fe20fa5e9c10b1b392db6083816e9677041c0d8816e967303c459bc04f0141174e31680ac8a3f147c63e85d30bbe17645b145d398fa2db42c78c7d0ba52bd6018825d04c60a5c62a4a8b8b162b9208ac32b0229198625686608f0b18b436845f99d5a394c34085f88c770ab431d437986f2145c370837d15e918c63188784950f291c3488b3700322a1a523ca87148e07c22c2c5851bd1291e5238a878d1e2442523cbd30c662cec54586b100262ce43028bff150e19cc2f6833104a6291a5e9c69100262cda545c6910d2618f43168b4714062cdc2a284a70f6a0ce45e98a8a9677004c59d47c98f9223ea5f0c08f09322f82739c2c51ce523ae47488eb0a0623ca774c4c30a293b661e684e697f31c340934be585762fe42ba4bdd84b60df45c1473f82021cfa572c4550c012b36343867f05f5231e24481af0e810a6e14d8be4916b018c565445f88ee117a3eac7d5118e0d041a588b4872f03ac1cb451f8a3e2f745668ae49daf192c329849b0c0114ee2ae853a988f0a446234d65890e067c2088d65002220726b2c411033e16e2604c487081a35922d2c57d0b491c760d18c0887f335cc4d7405f80be1c741fc45f586fe17d2744cdc116251b26364868a9d0b11841974bef83462fba72ac4b108ca1a0471fc50f0a6d37ce071806e8b7316e41f94ddd981a099269fc71f0eea0fda68bc0e7184d303e07c8c3a981712141cf844882770034007813a97df122469f4baf8efe1dec6db8e54975702141418dc297330eac5cc4aed882200ec073806e954b03b432f84b6953b124c1fb43af89320eba54bc52116092a3e3738e1a94cb1c2c3c14a5f856619c24d7c9af146328c45768a598a0e23da517c4c309f128b6547850314f5) (ReplayFast.packedGroup 6 0x4be09789fd087901de1cd838f00ed1a6633486991e5d31b62ef8cf2988b18144054b619bf62d8203bc39b00ee2f3e0628b279a7e2f0443bc97f0ce101de03b891300ee249c43b8333179e311403b889303961ab41cd8b27098614b47594877979e01dc43b88bc979f01dc5e788cc988b01dc220c9130a0623e203bc0770ba224bc2e88077122a31b42e88077188a1f2403b839b08820ccc44a453187862b2a220c4c302ea072c593852d0a6226644848149088131b62e8807718da294478b87c898db174403b892f0ba201dc6228877117d31162e88bcf00ee233a593c387053a2c9a5e7c20307352be62ec8b668b1b16347504ab389963bda2e1cab30bfd101e31a84070b852b0e10887ea8fb718ac33445bd87aa16f421e46379a5e274a2e0c3d5087a012427345bd8092138a1b2c36506ce035a239c2c505f60bfc1b286b888731a1427485c285e717042de8ef902960bcc3ed8de2871f03141a7c56309ee15aa03bc39b071e08ac03b85c7080e031470986851e320baa03bc39b071e380c1a7860515862f3c1cd834f071e380c56186050d62353411586ab00ee11cc31b803509e901de1158e7f018a297403b8ca0871f0d3c1cd822b0d560314518838f1bba171c21c840709e20c0c0e182ea871f0d3c1cd8a310c0a18cc5618bcf098608ac73f86ab018a13e427a85bb006a274c1c7807685d725fc335407785d601da1f1c79f07c6055a21cc22b0b8e101c70986851cfe1aac06284f9137605244bf8c6d08721e4c0958d711d1e091a31bc68509da39da26dcd7109c910e602c8af880ef18dc31a822b018a0be40a580d712fe01dc26d434f873608ac062840319ca311464b86330c6e10e41a78e8301ad0d3e2a3854f069d10e651986850456311420180c5183638cc550897f00f210e2639c6150ad5311631a84010b8d2b0e49385df11cd0e6e1cd8ac31647176c7654ad3878600ca561c39b0bbe3d4451986850456100c64b80c51b7e2c346ef4abd9a52035a431c7b50942326a1cdc39b12451e560a488628ca305243ca439b8736175448f439b8bc223741cd86510806129c2a28d7909fa0bd473b465188061ab4062822b07fa28cc67282250b0636fc6bc80330ca201e41488439887201641234a6f83be0c14157839887370e6c489422d845a39da1cdc39b1245299e324864701ad0e6e2ea891f0bc20e6c35780c50a0636a447c8a330fcf3c1439e439b8fce244a1aac355060a0e6a3f3c92311261f9c198885311991f9e44988bd1bda046439e87e69473297471b4a3384562c8a513c22b0b062c8a16ecebf05ba11ba320c4cd1bbd17762ee83310c8117766de85dd1b2a147c51389e31e99289e53389e386820aec51349678b0613fa45bc3330c830a044f18e1715a50b8e315879a8503259c639828105c6190470b834b15863c7c6228abc8c83385c51c42e392ce31cc14082e30fde28e2171c34b0d2633ec2b1428198e6259c45b8c8114660a0455782c306961a4c53782e305c2334c6b786c3027208643208ab094df0b0c1a586930a060b8c1708cd31ade1b0c09c8219158a19062968640850332045198a6f05860d2c34982e305c2334c1404a6f94de379a519cc13146531ce4b38a3f1c2e2b524dac53d1e19259e4ee8bb5136915961c281c50ac9253e4a7896694df053c7368a6e916f0cd445b487790ee156c72448b7916e228470b8c728acb33ec2b24c7394ce3d046ed4c45869635bc2968c45029e31ca6deca3f13ca27747a783768bbb17746ca4a7d86ee2902537cdbd1579289e34b86c50a5a0b8417186c3043204e4320c60514f9177651f8ad50bba2b9a31fc63f0c82035a3ddc7bb13921eec5378a268f773c8419d87bb13c93a1616281c1037a3a141814a3f9a9e28fa6c9c4c51b2528fe0098a3f0fde36a27acc3b318993a9e75386d086d7130c1b54f578186034c0f04e438aa2035a6bdce391d8235ea6d4cad31b522b0a36bcd391b0e1b5a3d9c2490f660912446c12311191b3e5e086ce9c830abc7204d2983be15aa23dcd2908f5018e0318e429e73018c79c495980c6256240ec06310391e5603187949e6b018c79a4e3780c638da4c0c0631301162e031858a9ae3018c6b84a4580c62912782c0631e0939ee0318e7a89ef018c27b497f80c625fa6b4c0631ad12f760318bdc8ffb018c3fe4be180c62f825e9c06317a531b60318c6c9bbf018c6ef43fb80c60fea318c0630c611b3e03186ce9733018c5cc4c9380c6324a14dc0630535274e03189d28dc3018c3704d0f80c6343a720c0631c81265e03189969543018c55040cd80c603321b1c06306c5040e031810286f3018c1bc4a4380c6290a735c0631cd52b2e0318aca94bb018c52e42cb80c60b2a3b9c0630ee51a7e031869e86fb018c1be456180c615823b7c0630edd2f8e0318be2977f018c5df4be780c62f9a1d1c063074518560318614971f018c5c740d780c6035a019c063006534be0318d2e9cdf35cc4504b7380c62dca647ce6f029e323a7aac54d0f6928fe35a8f54946f28dc51f4f55802626ba74fc4e91d3d3a961328ea51ea70a5436840658b0601922e4c6a306be1ed418285c89ea3176c47145c98b9213c477f47f985860cec34987f905020b8a7a7c9e10bb6278a7a6ca6b0bb629b26c4c6330f35109e2b88445097a0ee43e18d33084e1ac46c44e8b80c6)) (q (ReplayFast.packedGroup 6 0x10141768063040601dc09186af0d52100c112830b02623a045fd440580c612046f08403086d0bb603b82ed0422251a176c0631bee0ecc50d8d7681971aa458d406380c6032c17689890d0a3b6a176c07705da2282031c0630ba20bb40658077159e277416dc2bb05b60c7625d898880c70bb403188de85db17642f0806312560bb4357831d080a004c00d44058bb2177c031891e863b032c17680c50c1208241b284de85db032c03182ed063a17642118429112a11d4477431d87b23b3a176c0630a0e0e3c63640cb81960ccc1768063063a136c2028c130a550c761c78a3085db018c2f085d90a0a141c592838f1621032e065831d00c60e3c26d82ed0576101440d852b066a15cc2ea8adf17d629aa2b9cad717d629a2295c96d0baa25ba176c2ed0baa28ea26dc07713be17544f0431d8196018c2f085d90a0a0e3c59240cb80c601dc357831d136228dc06584db17d60cd44f844db84a61abc03b89b10576253c5628c11103617542b9833b156a17b470689f0880b2ac42ea8ab4863b018c2ec8aac80c7018c295807709862624450415390be0d04776406380c617842ef852b018a054c3a5892282a71ec420280630bc2177c29580770d5e031449181531186234c49888af04a61aa400984c30e7a1e7c0ab833b06160dd409483cb19ba3034019415380c614ac2ef85e1080a248c77d8429084601dc3d384db00260c7449b890d1186054c44b47b1866a018c2f084290846177c29587b11df6248a3d8c8f108ea225a3d3c9ef08ea25323a5c57b0d52130c3cf815707962602332c0131c11101603185e10a0e2462031c4050a5614fc104857b1702031435484c300c61382202c38f0c110f8e35484c30e7a0f8c2028ef08c6f273c4a38d6d1411182628385df122514ae295860900ee18dc4eb46098a5618242f0807713f618de70286648a5714ac28280770c6e228235fce19080d19965c0852a8c6f38145c046098406340403b838f0d5e26c44f889e3152516161a085648a5701dc58e88a105e7385c46e42ef8a0a23e2176ca5b0bb228f2173ce73060508be14480df0c8610220a2c4eb060501de03b822f1d0e05141798637002609363e485d50ec5091e12682ed048d08be17384c300ee18241ee80c5079629743ee86e105e608ba173c07705e6051435380c50c1214ac253854505ce306c1778213080e2e6426682f10f4d0bbe60d858505de1d2c3d342ef85de0bd43d9452b85e614ac31bcbcf0289182603b859f0b4e03142bf840705e61a141174237879608da2f5c3d309b703142574145828a01dc06284db1d0e055c264c3dd0796132426fc51715951326261822f1dc512be26f85a7098e132420342f389b601da0a2c077028a136c31b87c70baa17843d8864b0d5e24bc56d892905e623bc304868f0d860ce44c281af0a5a1f3c3e885570bd605d476388cf0cca30941a18489095e38aa2f5c8fb0c1204c46ce82d319b61afc33c85eb060a199446742f38d5a03141798379029226d23e3c7c70416051447f8cef1bb6225c19988c28f8f1ec403b8637028a136c49585d9126e24c44718e0f1bd210fc478807312d224323d8c07709b61ec42ea87c88f6305143b1c7c711fd18de35680c50afa15d45c18a390a2e101c6498b9907520b1479d452b8a5617542f08ac48a5714ac5648503156914ae2ec850716ad136e2bd822b1cfe2ccc06284739702101e28b821500650bce1e78c8717062c14219410b821639d211bc57b07ba18da0a2c077046e0bcc33880c506f21ff42b78145099e28e40a489990a861a820a2c2b306f21aac5c08f07045608f40a280d687f70e542b3438d8a82159a1b2c01f07ba0e3465042f380ee0bcc10486af0036031428b802b1a5e0d94062857b13a50e3610480c50b3e1a1433f84da86cb0824261873d0f3e0bfe117812c85e70e3403b8671047a1abc00d82f304620acc3348365018a1ab417f862f08e614aa17fc0770ade19a4357801b05e60d943a58655093e12842934145828a0bfa1c6c0770cd21abc00d82f30aea1a8425083650b4e36b43a5852686cb145c06286690ce23cbc6a9869905620acc24d8c970aea18c411e8337028a0d945af42f38a7e2e741e48b810ce237c43ed853f00b21ab42bd8407018a1d8c735838d1e5d090609484e4846f0bcc03b8e870f6201dc17982031a7e03141bc802f003e145c12087fd0d5a05242678333113628e472283fb09f632b41ff80d10386195418182370cd928e62be8b32913703143fe837902921e74017801f148a133c28b8e2707f51ec635782f300ee03141bc8149099e1ab427d83ff09f214b435882031a7e00bc00f85170ffa04c451c81170afa06f44bf889b06720c0c11387b091371b14542889b070934fe179895f00ed33ce062837d0dc2167a42dc62f102908d6218823510b5090606287fd079e2e1c6f4867f06f210f412082351cd10bce17980770a2e1abc06289af041200ac6978033045f1ab41174ac5958a140c5584aad8a0a2ab23b1c59f0ec61682672cbe900e9328606285a70b420f743704c97818a320601986e10d3f0f242cf4585818a13d62d383c90d3d0c460bd831085e701dc29f8b8100b215ec06282f30a7e2e0402c80c50792297402c857b018a084c71b42f385e6082426189d285e71aac1f0874b1cfe161420282f309e90e6e449809511d9) (ReplayFast.packedGroup 6 0x137c495893105762da2106c20d00c608965ad86a91a2a08d45c0420d8476176c03b87eb0196026c03180c51a2a2d6c3548403041a0f04026807b044a00cc00984cf12ee13ec2a1853d0a8e351c4d180d70452171c7518c991b9108ee04d88970196026c03180c505da08ec1e083d116b61aa4201801300f6089401984cf12ee13ec2a1853d0a8e351c08780d70452171c66c8ea3065e230c15e881b11fd0bb611d806300ee08361a48b5b0d52100c1068e7c8477345403140cb81960bb42ea806300ee0ea403b80630a6a032a097c3591b21032e04d824d0196018c6a583868197026c126838705da018c2a082bb019623dc357881b1455032e09786af0a06032c5ad8a2b11d208ec60f454180ee11fe453850311490e1e1b282ed85da018c1c383d308fe137a176c3870a820bb426f45418136248a291c9a90ba226821d4c3a907a63ba45c2847f1292282c4f68a1f0a46280a1d4c5d50bb6026c03180770d5e28545a6899d07522fb457d811910aa2df45b04523888a215226fc09b00ee22ba25ec07714321744510447f857637f416844439b3a2fb21d4cdeb1db1060615d8931124615c40c0438781361d8a1b2c5db08810b6e504850313e90ad615d89c2855b01dc4fd85db13e90a661e985a684c7100c55042418aa6358a106c3a91c15080634986911429057e46b8a288137026c5e08063041a057c120809b04c60acc03d80c50d4a130c0ab85c1078636ec1008aca84c7057c031809b041a090403b86af018a1a9426186cf013a3ac4131830b1b760ab414c824482bf083404d8063018a057c3918a5f178218ec3428263813a1a9415a415f841a026c0af8262856b035c35c855309f1098e35284c30e7a3ac42c6420f856a1b3a106ca5f070e018c062837901362f0431d84cf0d4a035c2a9814709f1027676083630159026e0af826300c6083416d8241013a0ccc03b815f0d5e031404d820f06f2007c05184db16fe082c101837506162a1426f8e630705026e031820d05b6090404e833300ee1abc1e78b87190e026c342867f0afe0cd41ba830b09b62a1454d84df156607a4644891c8483031439183d306ca1a1412086e0813b057c04e82638cd21a842508562813b027416d820d066601dc0af89ab00c61abc06287c9041e0de428b801f04c6028c101837506161f4c3618bd119ba16bc134826b198233c41188ca4813b0b6c106815f00c603145c3809d0dc237a41e78c87066a0ccc357843d086608fc582866d1c32181429686c685b70e1c0af82c31c2e0b6c48f4387818a0d3c1c34437897a34ea1c3c15f06db1f242e88440841b057c10686710cd21a8468384a101a60ac41b6434380ee28742e88a22841b018c10685eb02be0b0c10683430ba20b6e16d892086870b0c176891e858701dc3f2420f9a0e33f2106c077041a261c26d8c1312050836031815f0a8215cc21b87c9058603141bc802f00ee33941068343099e083c53889bf14fe25a4444852314ed083e281820e86870d046cc831d8b5e2982107cc130611083607d8387041a27cc4fc89e71dde0eec4b4852d1bca21a2106c503063a20245068945100e0eec7078cef182a083c106847f035e123c22183430392369221bc54100ee057c3e485d1086e0eec2ad85e393222c3c6098a088ab7140c2ad89f5062e29ea2b9c15f0d3110de21b8cb71531150619882c28a7f282c202c50313ed0b0e03b86af04060b0c4c384db150a137c6b68b5d17d6294a161c6af040601dc0af89ab138a1b0c20286190b5e14fc17082c3118114fe1c3894b1ada283221bc637169e054c54c44058d5e26ac4e286c3080a14fc6b68a0b0ff22942202ca910a0626fa0afc06302be100603b853484cf15044bf415f82be099c03180c51c5a31cc31a84010e91099e0af806300ee0ccc21b8573086e057c1338b81041601dc2028b7f09b5099e031807702be0ccc21b826689b7284c28189fe880b1ac4199806300ee1abc4e284051ae910de19a815e84cf136c716826106ea1abc21b8a8509be1aa42018b0d044a0c2c10b8cdd04ce329221bc5e3086d136e1c385e3138e136c6ed45e38d5e1a3c4e283830b2b3804361438d83ae0e322b9c6330b2a339a29fc953070a1b142ad8945132a060c4aa45358d52130c2018ef10e7914ae076862889bf0cec3db850314a510de35783870d262a144e28d6f080b1b0c201852d0db90e1e4e6850313950d1602a8032863b140c4f4415f80c6057c06283791702082c29f83c507ae01dc18e8b7f0af6376c49d86a9099e260218ec06302be2e041058d4b0c422dfc10580770ce20a746778ef513cd057e2028def02be101403b8947086e252a0afc15f1bde1012176c2bb0d260a8e168859103030c7433e415f9a02137c17685a90cae018c20580770a56178c50e89eb142e203c40689cf0f321ce4347811b012a369c2b983871c920e140c0829f05460d140af85350e0d15ce0e281cb0ad62822295c7ef0809137e2028077115201dc10884371bb60cc44e0443784222f6c1d98c4d05ad101621b8077114a0aec2028b7e886f137c17680770a562dfc03b82ed09be10dc295c941128e32144a544df80c6048c66d83b31a29136e1088a1c85db018c3d482ed09b62dfc176843709b701dc45242ed8d5e0bb41c78a2a886f0aec202cac305a50bb6609807705da251c70a894a85db))))) (q (q (q (ReplayFast.packedGroup 6 0x3340ac82e900c6176c2978e170979033635883e302b20d0c1b2879b019911d603b87d2819b01dc35786eb1246244c48288ed1126033425684748f371ac403b806302b21abc1b282e3098626245d446b182b223c41a1c2e900c6176c358807702b20d0c1718d228687385c1a146b185d217442ef88fb00c601dc1b286b1049b130c5d3824d021e259a358c5d10bb601dc35886c19c2e2882358c6b107c61e6c30286c10a5a1c6c48a8eb5121123ee03b806302b2156c17188de86cb0f8c0ac88fb11d20d943b148fb87c6056447480630f3618ac1b643e387c63b8447d83e302b223f603b88f08ffb1ab40ab85770f3e1cf41e1812d005a009c08287fd148a150c55e48fb87c623e603b82e891e30ddc49345c180ee0dda1f1c20302b223c42e0873d07c604641698bed057a12f41988a548b8317040ac87eb11eb2fb445445c1840623c42ed85c117da22ba478c1590d320f8c475c15905d21fac5dd48e986ee2bbc5dd469980261a6229dc6af0a76177c57c45bf85823a2a263c58f0b7d0f1e26383c691af03ac5f744bb873e12ea180c0d5060110361e1840c8e371c6c5be4661969a2d8c3308af6900b02541278cae8fbb18f464847c98a062c822dfc3b9076e1632264cecd100908de62084c5170a16fc11b41599702056414c87dd0f910566264815709921f740ac87f889931f74518415982b213223eec013114a1f7234fc2c10b4a15f41ee869e90b715f4300885b05111f2645287c885cf05cc17348d38a0e2472467cdff0d810bfe39e879f098614cc17f469f87961a7a460c62d05110d8e0eb836291730ddc4a88bba88eb0ecc23a48b58d52343a456c5031239089611288e687c714d41f148a58aea018a44dc2890e6a097406a88148f9331443e443718d4e03441b88ea6912f18cc59548958c7a0a22444c90f088a23ca434c4f10869105e6068ea486c30d8420b47cf8f9e1aca42acb8300c520e6655845a901b132c6e642238446089c36e45fb8c0217ec322845a900f34e46c386d08da705c40dd81bd0da50cee462833b11611ff60198bd3020a13e23fcc57503011aae355822b10ad114e036845300651f9601984591ad11f766288377125d1f4e50c85d514291f3e34886930a7d026e52a809a8f8f14bc0c043478ec60d1c23f47c38c5a07c23dbc63d03e11ec631587988f4f115479747a595c22a9c2228ac085db0bb435947998b062caa379c6f311310bae31882ea89a31aec4d7434f98460d3a0b2c16509a2116429442db9b2a0b6a3a5c58908a72bd4229474985220ada39ccaaf1a6e2c7a29dcadd15d2174429d4723868227c22bcc579165d0bb61768b708b9f173c49a47078f9224b2379c91b03962352375cdb512490bb617685d50bb62d9a36ec25d0db9114e229860082bb115c0ae46419a16190401946cf87d220e439a4415882a2e2235cc6cf0731183e35c860e8b6b345c61380db17a916be37585af0b6a344a375ccc50b5a333a20accc5082a332236eced70bf90d8e0ef836281bb03746cf426b993a2f1c1358cb88d9f030406881e28d7331ec35c46c781c6074a35ccad915cd193e148864e8c1f183c57144af87a612ba34fca5d0fb9112e22585628c131bac35940738a7a01cc26586088d3326ac35946378416165a0bfc4c302fe2eea31ac06306ed18a626586a51e8d18860b283b08c13373c6c041818c120604456460980c60604304847f06ee004c45946098302018c30486b306ee1a4445988ab0026006445083d3019918260c0806311521acc348868f115622cc0098019114203341d987c28bd70ddc4ff45e98af613fa2eec915095a23ba2e6cd5100e917065bd88fe8aa7154c721458d947e2ae22c2c0eb131915ce4498dc511990d9e1b38e848ab71abc2ee44398d5210e2140c6af050115460768f32827702cc09d43c189120f021d4c0eb07510e1e07583868487038c121410b89ba042a2a3c1bb1e8915061478d448a7728fc56a45238afe1a7a26fc4c71bb112ee24285e8805f00bc2e6444380ba2eba206c04d116910062658e7a879b02345ee413b816204ea1cbc1a3072d0f060d1853a8753121c3d2438783463aea1a4cd0d1a22103468d424d8d52100c2618e0a84771abc6ca89b0844b141448141839b2a282200cc507003106060318d94819b100c35484c31de21e4a065c0630d6502b605685510199026e52d85d114ad018e11d85d5013601dc4558063044a08ec03b809b0bb622a204dcdef01360e1c0c0809b0476176c19a80131242233460189268137032c03186210135032e03183490136032c1998d4b0d5e2f2c302824d11d622e447e818304a6240c69a8c1911e909362818917117600640c1891c8137018c2f5809b049a0d260318225030208ec2ea8013125e0cd446781cd0cb63662176cb6f0ba22dd211dc2ed0136018c03b8349047637bc176434980c617ac176c09b05da1d8a0b1c1631cd90bb603b81810136004c19a8665115e234c2c28936847714d425e42359d96248a114ce210d15083629185d51d6d060611481810bb6175410680630b82026c03b86af0bd63cac645899d142a0ecc1e68bed13122bec25d84c5167e2d843798d32830308a403b80cb0136199410680630bd6060425e422980c61004106c20d00ee08a42ea8235088627da11ac5d500ee22ac60988948453026c47f809b041a) (q (ReplayFast.packedGroup 6 0x82c03b859687a307e431b83dd07a201442404637970e15f412f45ed8c5e19a22d2c33303f209745ef8a951cb90f760fc82168603037c180845a8797130c1e583dd1301164612988c48b1313ac27981fc8a7f11b46a08c088a631214233878a89eb0ca45d044919b621dac24888011855137e01e806f0842038c64144db9dce2202164c6ad059111f604f801f00a213d222ecb1901ad113e1d9820b0b4910d615e8253182217b419c8c4487c72e0c2ba8a39078a101a1eac5171aa632021cec6a70f0a23041b4845c86eb167c2d080591c6d0d2e318866885c30ac41708a6f0c6219ba164c2c91cd10c8e29984de8503034c06886530b86102401885890db904ae140812b07aa139217fc2ff0e7a1e7c191812c85ff0cd43fe82fe86470b24082822b0645015602a8216862f154c3da42eb9d8a0e72170c1d712b90ad61e88434850314c44cb41db81f220720e3c2b5038e0e3c14041d583aa076c17042818d5e060c1568181056a071c18587c306660c5a0e3c1830b1e0bac0e385df06660a021a1ce231c350bae15a81810d5e163c0e389af0f620db2170c19508fa023c22782ea838f0ad40c0852f038d0ad615a858f0ab6177c17442b5856a06046118183068607540ed82e905c22c8a1a1c56b05690c5e1ba87d51a110b8631f8798856b163c17485df0ab6176c15a42c3915a240a15ac7a90ec50ab619a8182838f0ddc3598693038d072679188ba838f284c26d85070f5227920c1ce1705d2060c2ed894d0bb6163c25e82110559060e0c0852f03021f6c17485d1039206042f381250b1e0ad40c187a705860e3c17081c716b2140c3d48b28838f0d0477785d10fa2176c43a81c685c326b44c588591325060e0c182e8856b174470b89d08393072417485db04060ad470441c985d2072415ac58f0bb6018c2ef8a3f0a5e174415a830d03ee0c5a15ac0630a5e0b741a141c985d2177c092858f03920b8415a43438ba2176c36042e186620a063d48280856b0ba42ed82030ec5072619882e90392176c1018d2283930ba42ed8203118622bc2b1834b19f5054e3a387ae824b163c09281530bb617442ef81c9041b381400c41c98a7e27ba092c1250392006410585970bb608345bf82ad12990836105818116fe0b4415c87b10d5e259c4d841c98032082c15a8596824b006410581250b2e0d0c105820d0b2e0dfc0e482e0841b165c2ed8cd304190d0e0c086710cd218bc06282e38aee25fa092c153024a006417185df0ba2082c1a182ad04162dfc2c889c886872dfc4e843178662296a171c12502a617442ed801904160b8c10682ad80c633bc1688b7f0572259c15642e380c60b8c15ac6af16fe2ea2106cb7f1441072e5cd812c82ff0af415a409381263a02092c12502a6176c2e8817f12ca258c680896082ff018c00c820b02fe0d946ed833112ad05fe4d682e31365054e31b8018824b18d41bb85db0032082c6698b7f127a2524171894c80330564092801912ea05fc03b8153177505fe00c8159024a25d44f58bed02a70464091873d15d5046e21f824f0c0100661a1801900c605fa00cc343003204940ac8661023601dc1bb89271126244c0e58d6d0672174c106411b803204940ac811b062e054c35e812502b2072c5048d950a5e2d442f085d507c6156a18bc52f041b30944914153824a05644a38d9502b2049429789a1041a17842c1863d165625aa08dc153124e025408d81cb1896061208dc11b10e6282418b81cd0eae217c6cc829f0dd5054e4c8894702a62692330c661068519e603b8bba8ccb14f438d46618e7a0464092815917760e3c39e81190986262416984750572259a1f1cb5503ee2d321dbc2010d650d0e09281590fd623ac151c07711e9006600c8159024a2332126c07706d5049647c80190302179c0ac86af0686093415185db0ba2177c5808a7313de25e4426884b0ab6160c0e38125160d0a8e1268d95114509361518343076e385c2ed81590bbe156c25e824d03010ede6ca834302b218241db855b06ee06044598cd303ee22aa1a1c34307c60ba229fc18113da1ec44ea43439c2e0a8c17481810ba2177c1a187b10ba21fbc29f459183021ec44e84343927e277c4028e5285470d0c2c886990bb627bc4bc8c1315e2199415145918cc21a640ac80190fde0b820e4c2d705a2046433c8ce109cd071e18b83410706071c0e48eeb1aea09fc24a870485c3176c33281810b221e6c1568b3105761f7475f833904320b823cdc79b18261edc512479b8f6e26ca2c8c5db0b222a04156898310ba073442f87571b32046c18b827f0dd7125461e45918772336c6fb84d7129a313c2c88b7e8d3318241d981570cc2060435986930f6e22e2330c1590d5e1a642ed84bd041a1994609857905470aec151434386860ba21f1c5d103021f6c70b89ec868706043ed83430ba20604334862d1c2e288a1a1c6690c0a1a3c46741838bbe174470b89de819b141c0c1401982b20f8c0668661003205641a183e30cc21abc22085350dd519861f18159068603343cd8077060a0d7c64d86051d821f4c62886608fa70ac41cc8a5f10c11e6e0ac80cd068608043cd89050d651e6e10086b18d660d962978062868703341f1815906860d9400cc35f060a08ac5668019146628fa1b2c15907c603341a18d89003228fc17480630bb6093612687628687) (ReplayFast.packedGroup 6 0x227c15081d08c37332424380f518fe000c21a83a90efe1df46e087791b96348429cc0ef178e03d463f8b8d180e036405f80970a7205d40bc850f0c2f2db462d461381ea31fc0778bc7199211b41d4877f1b822e8a2e1c66d11c516b665e826d193915b662d853f9d3a331a29cc0d9017e2e3404b88710865149e0778b89198a10d406c803d00de1b9c66483458ed62e8a17dc435199203646668eab0cbe2f0a001c00301cb3324665855d18fe03d407c824a8007332c0018cc505f62f1c0728c7f01ea01e42298cc680f303d45c4803700f233242448435108e03e465e8cc905ff0d141348cb881cb02040308cc9091210d406c81a305fe235c6e180e5171203dc65e84cd8cbe333217fc0791992122421a82ff171203dc65e82791972113c3bf8dc1099a2c4c66344cd818217dc13684c119390d16232846d105a0e9c66142ff83463324244843501b2030c072877f0f2212c4232846908da331c6618e3f1029039601b84351ba237ca03cc0611992122421a80d9199e039465e80f918fe0bfc66383a108d212c438e877f0efa0d143bc807885ff333c0728cbd01f231fc030843519920bfc26687890efe1dec1a281eb0c460f02266c0e5197a03e463f81a31992122421a80d90186184c30b853f19860d143bf8791096214e4232850f10290d1621a8dc115390bfe63f8ccf0102332421a88d705ef196466640e5810201846648489086a036406180bf04fe19742a888d70efe1df43bd8c7f1ba2372c3a088c70dca03d407281ad1982316c5c48453186600dc663810d05fe1194236814d19860bdc75e81fd19250bee07980ef049503965c48aed1939000e6648ccb0912000c0728cc7075a0bec5e380ef01e62e2465e827f04f2113c6678cb90efe20b46e8847709990bee6658cc909120d1437b86fb1ba21ca42278cbd01f203dc17d8b88868b332c00180e5198e0eb405e8527171203dc07a8cbd18fe09fc13c8ccf197220b42fb8465160a09b45c68c9d180e3abc0fc83448a4f3324244856d197a03e4293456d886a113c3bf85479ba23aaa293c0e5198e02dc6648489086a036417d86e70de207ac3948e5488bb05e462d42fb98fe00dc21a8df281cb3324244843508ba1dfc3be8dd10ef2372c0728cbd01e603e407b8bc718fe2e2401b8df281cb10d4664827d04fe09e46608ccf197203945e3846904da32740fc8547198601647558b8901ea149c17d8c7e8a8f31a42f2850f0a2205d42a38c5a8a4f030c05e83a5086200cc10f8d5f0b7638ba072c43501de03945c444cd8842330a22ec435199203642588469178e03cc22e8cbc800733246658489086a104c5e380ef01e603c465e845d171231fc664843501b2016c3bf877b1ba20e5c001806e889f10d422e8cc8882733246658489086a0364040844f186601740d68412889f33246658489086a036406180c1017a113c63f80f5181e2e2465e803700de1bc4394845d954a3332229cb89006e3324244843519d5113e66581a301023324244843501b2113c209c74117e61dec28784b108ca11a4209444f838a10d402d8b8900f615a441a4435999210a62148ccc8867301c217c309198d104e3408cc687f705f461a8c3686bb104c6664317885e3332184c17502f2316c0838c42860f09b41348c9d1e1232e217fc09704d205d45fb8cb885f72e3460342e1983226ba163c88d11b1045e7ab861d103a30ec08b42b594ba1d3a157ccdb17fa33ba155ccdb089e33ba142c5a10ada10d2140c16b0fc908e62908e248447021414241ef87d6088c11c823f0b5e32a466681ef1a39088e5ca85ad172501e630d844880530b041f183070afa0b0401483310d5a28e403c8407099a3cec1608379060e00a403c8d31080d01e634f89ae80970abc18b83e3066a0ac4198804b09861ea403c8e4107fe149c5c884990b8501e626183310502153c4dd404b8d5a35ac158807900960d740a5822280f3266c2e08aee809700a415781e3060a04c40148bf50d5a35ac60b837f0d32157c2e08309162a2e5c5a9402980960d6c1ae80291a521172025ca6f060a1ab401482fb0556075c0258da31c6a13ec113849701ad012e0a4830505560cc419a8a6f00520bec1ca82e1044e1d3c16381431cda158c278804b00f23a6c219407988a601e415a42e197c2158a155c30500520b8417d8ee114de0e6415582230296035c24c83fa84470c141988da3153e3bfc111402980520c14160801d042e009c35d833505fe1f040968c2317f6006443e42fb8d5a0cc417d86890d0e3cea17dc3050d5a29bc3ce82fb0296089c22e45f99a3211a45eb45f384160afe15f86b289a70da436842678d660ddc3488adc83b7023c69881db061e102406180d30695076e33882b109a6099c0ed85f918ae34c404786bf066e134c13381db0bf2315c698808f1bca101a269c5a10be619a2133c6c10b4234c4047826709a51b0669886850afa2fa42924699858624e2337ce6b0299134e29284d3080d099e2a782668adf0b2c19742678932023c4bf41db811e19c4334856f093617cc2cf85a1102a0164133852103b6159a133c2670a4a084c79a466183f63bca329cbdf0cd518fe34581fd0226324a2fcc52f1a620fb45f4849b0da907fe08283ab1ae104ae2c786af06d6031403180770bbe394c354885703fe04ac0e385f8825722dc262812a8c6f))) (q (q (ReplayFast.packedGroup 6 0x12405f817502f2185a03cccc908da01e466140b9999200d4665803b18fe1574244843501b200fc0be80bd198601e4682809680f3012466480c308ca11a440a8cc6807700d46658003018602fc06083a301f22f1c65e8079180e02e43928269007632e462d81a9040a09740bd80ff1acd02e605f80c101860e8c5e380f5171202de21a854680f3012401a8ccb1676316c0d4800300f207ec05f80c101860e8c5e3808101ea2e2401b80f9197a332401a8ccb091210d42da827d04f2330465c832704b901e605f80c101860e8c5e380f90b59012601a80030d12143c292807902ea332401a8ccb0912000c05f81130f9a05b4660832d035e32e40248bc701de03cc0788b89197a31fc75c855d07021bd43634049800601e40ba8113017e05b41968cb9010a1f346608283006a332c0d780b7171203d463f817d180e012416640b7999200d46658489086a00dc68b407980f200d4072407981ee31fc07a80b9178e00d4665810f016e104c2298cc500f2331a087ccc9086a00d4665848901722f1c07b8c7f01ea2e2429b85470f2103de66480351996122406c855d034614dc3998737039d02f62368d050bc902e666480351996122400180bf01e603c465e8c7f0aba068c05c80bd19820e041c3872d03d614da05ec10f05e2053205cccc9006a332c0788c7f0aba03bc06c8c33180a1cc46e88142804b009462d403b80061a1c3418689018209a40aa40358006332401d8cc301722e2421086e70dda1bc43b58db10e8e1bd43948ba3198a13c4619803519ee330462d8d490356044c60380bd18fe037659d850f0a4231a466340bd8abe33442988175197e331a05cc03b198610d466480d901ee03bc07a80b9197a2f1c63f8cc509e230cc2af819f07f6301c02480bd0dee1be46db87530dea33dc2848c0518b613540ba8cde817b33242f2817502f209a462d8cb9064a04da05cc03b198603bc5e38043199211b45d1876d0ef2372c29c403b999200ec05c8487090a331466384f1199a30cc06e82f902a633041d28003086a332405e80f701ea01342188cbd073231fc1658e4d0702197c3dd825114d5054e00186870d061a2421a80d9018602fc06080bd1712054c63f83a317c62f1c65e8df9020209a462d81559e7a32e20a9cb891992157c0a186e70dda36c437a876919ee334407d8f3718b5050e5c484351c390376664803b090e33142788c330916333c666843501b2050c5c48153006a31fc38f8db70abe1cbc398850d177a01dc2fa403b807603740a1c0030d061a2421a8cc9017a03dc07a804d197a31fc2af814309f60e9421882cb14ba39346bf85a90d7a1b342958cce81bb00ec0018b8902aa0374619415582a631fc21a80351aae1bb470e403582a631fc0cf8003086a332406c8e110ed233dc16c800518b62eb41bf803482a7000c21a80c3017e03041d18bc71d561b9c6d88143186633dc62d87cd065213d40ec854d1b41050e00180dd85e2043c0aa403b80061a1c3418689086a030c06080bd198200ec5e380dd18fe03d45f18b89197a09f40a181a70356316c61984f1198a3aac373876b1626331c31f85ac82872e2401b8081086a036461340dd998207140a18b8901ee0e640a18b8901ee32f41c0827d034200ec5e38cc90abe02043dc80dc8287068401d8bc70102000c21a8cc901b2016c01b855f006a37cc37386ed1b621d0437a8283067e3b54668814118b605d4619832d028500ee66480ef01e603c45c48cbd18fe0e040d08750806b157c7188df2800733240018153178e0bec66180350916121c2428ccf198a331c27484ef08ee1fb201ac153178e00d45c480f118fe33242af80f3197a00ec266884480770bec6618153178e03c463f80351712000c66480bd000a00e401d8c07193a0bfc6628243186613cc27581fe85ff054c5e380f118fe00d45c48003086a03642788c33033e37e217dc0351712054c5e380f118fe33242af80f3197a000c21a852709be1bb437886f50e521544667844f01721b1c1bf838119821b34568837a82a70bfc05e80c3000603040a98c7f17c632f401a8b89086a332475586f104da09a43948c9d197212e42608ccf0bee0bec217c485198d0c266b885ac85ff02f406180030182054c63f8be3197a00d45c4808100b614b421a8cc901b21194234846d198e330c1d3869d0472179c62d82ff199e122c13f865d1d561b9c3a687410c4e18940d38bcc85ff000c6648469198e02f406180c102a631fc5f182ff1979054e01a8b89006e000c21a8cc90abe37cc37486ed0de2372c37a87291daa316c0a98cc306121194234853e861310d466480d9017e2e3404b84b1180e12142174153806a2e2401b84351be61bc439486e91b9633242af8003017e11b42f28531171a10ca01ac003086a332406c80bf01de03d45e38c7f0abe00d4661846d0a3a05d40be8179180e316c1848b6d198e143c242815318d114760778bc7199200d4661846d01ea31fc2af843501b2179437c86fb0dea1ca425880b919f107462788c32806b074466280f7197a000c21a8cc9074a10c472684e9199a00d432f85c283a303bc5e3808101ea31fc07b8cbd0006332406c80bd0c26330c026861b08ca11a466383a70a3a1a7474d82390a1e316c0bc819d03a2056c07d81011e9613cc61941d1890e01842af872b1b5e395c3948e470e5a) (ReplayFast.packedGroup 6 0x30cc05e806d171102f62518cc880db055c0a94043808605d405e87710df201b404b8cc508ca11ac66386810a1e063462d81a50e7d02f60ba80050aae355c37a8cf7180a316c0c38c7e80db2e8c664404f9d56036c1da400984ee035a002c00900da330c02b80e501ee30cc06e804f199201b466180bd0abe31fc0948005199606dc0048001199a078c0f48b8b0322061c0858bc718b62e9c07085a30e0e09dc2d784a101ad037666480bd0abe31fc06e81298916121401d8ccf198e32f41838db3178d0396082813281bb001466581b700da330c664804f000210c424e8ccd1712031407380d704ee168c07240bd800a332c05e81b70002218205ec00918fe02f40a981371865034e3b58db107e6005409e40bd999231fc0368cc300ae013c2058b8901a6037405e8bc681bb03ac0008b370177119423b8cc7090a02ea069cb89199231fc0028ccb00da330c027840b02ea03640698bc681b303ac01b8eab0dd21bb46e586f5012e2f1476a84650ad9034e0ba8b891992062c62d819d0e0500160048005186604140368e75198500160698175199212242ac804f081606b40948b8901b236c406e813d18fe00144364129827214b40368cc3009e10c427e40d98816036206ec1ad1b6207ac67b853718b6143c59d40d981ce2a3a05ec00919be1174448406d9992013c205800901ba332c2ac848900da31fc05e8c3302a62e242108c7d0de205d439480d90f1502f60d180eb0912156409483c10a6e143c05e8c5b020233dc66b871f02ea1ca406c84b0817b041c05e80d902de12c40dd877f088633046db834d028102f60ba818b017a2f1a094c0eb0dfe1ccc3c08737096204a4602406d800201b4072cc5b030e06c40f1406d81ba332c664806d186612242ac83b3009e102c00481a919ee039438f8cc50e5e1ccc28685370a1e14446638b05199a34545c1836c80db002400081b302a6078c0368b8881bb0ecc664804f001204b463f81b702da30cc06e85c502ea06440c38bc718b617941898cf681bb002402783b3025a31fc0b68c3319922e2421086e71b621d1c06e8154825b0ecc0278009025a30cc0b6c86902a70414746412d825a2e2409bc19f199200240988e8d02ea041c67c8dab18b504b6664855f01d6002421086ed0dea30140ba8130825305d406c40e59ab22e8a06cc00108ca11b459b8bc681a70024098406d82ea06442518bc6809f0024268402f831a316a004ccc900da10a446d8009198a034c1d284dd1992013c5c4806d005e30cc21480010abe156463f8ccb093a06dc7268d5f01b2316c67b8d570dda3aac5e3819103c5036602b808b030e041c3b9813681a7013c5c48cc9005e30cc21484d519862e1421086e71b62034c2af812c81a73a5c210404f80da00042cd402f999210a4664806d001233142788ccb0ab2236a004c06d1992135400084110986002408281290abe156463f8ccb1aba06dc0278cd509e62e245e387bf03c6034c01b815302ea330c0178cc700e20362004c0e5199201b40008c330012166c5c440098012090c6ab812d98fe33dc59d8c5a81cb3324208848707d601b40008c4101ca30cc27e854f0a96035c13b8d6518fe35745c480e70e02168c0d58c5b1982061c09b835703cd03965c28057188201b466480010252157c2ac8c7f199635740db804f19aa152c5e381e901ca035c1ad82b482533324208806d11b5034e5d1804308da0baa036c7a902ae0f0c1e984dd00ae3334062840b1992135400085b300da034c662843b090e04b474780fb020e30cc27e8ef918b607640d281e114ca331c2d781c51c4a1a7436c863081a700041a98bc7081610c45c48eab0dda1bf4285807703060e6a036c5b30f52055c1e183d300ae3334664812901a610ec5ad83ff03b201b46638469178e2ce463f855f122624542e8891a80db16cc66680c500021a046e78ab3080201b43378629199a33241258c5f1a7a32cc66740d3825216cc3d4815707860f4c02b8ccd018a102c66484d5000210c45508cc503b2078466380d3156605b41f680d718be07142ee892a82db115c24d816c81a710241878e2501a6162c1a884fc83c32c4c2348771178e1bf459c85090abe31fa0ecc8ed11e6174447741c5838a232c49241c58ba2173a0bcc6570bce0314662800101ae18c413b8ccf0b5e124c172416d999a1aec2e385af00c624b20aaccf718b5054e20c83a1091a21ac75541438936331a027c04f03222c0a087cbe70495040e2348e1e81ef031466640f5971203c6218807c81df0a4424d8c3a81cb2e2401b8057074e0e946638cc5082a3b24581407180ae06cc15a828f072201c40f08b730eb500be01783a5198e0e2466240d9811e0c2205fc7630d7624d205cc0e10966025a03cc431009a041458181330216328c2c4840c8093107c666403b891612246678103199500d61a28760800711b4748400180022f1c0778b8901e632f401a8ccb007631fc664843501b201240018cb88093016c0d184891e62374470e400380022f1c0778b8900b603cc65e8035199600ec63f81a31992157424480030d0e1a0c34480d90182081412e8f3d064e316c660808307023a62000c035199600ec63f8cc90aba122421a80d9010201e4258877d0ef61e046e586f500920e1c04b8001008200dc1cb8c9d171208fc14f8cbc809302e4603803b18fe)) (q (ReplayFast.packedGroup 6 0x966638005180e2e2401c8cc908561564244806f108a1b9c37686fd007e00945d98cc2807f1dac2ac8cc7092e126c6628ccf0cb22a742db86b30a1900966648559171210ac2448005180e00e403786f10e5212c423286e71b622ec461986ed0dfa023c02d8001102a143c5be802501ae09dc3728c5b021a00fc1ef8b17192602fa01fcb89199210ac0028c07007201bc3738db1176230cc01286f10e521564244843b00e23332012c005180e06cc0dc802518fd005671e806e8007025c12580971712332403480971712000c0258059000a301c00a80ff18b6022c07e8c33001603ec0218cc901c200fc000804f1d5611942348dd1198e0e9c521823903f2332c65c848901ea31fc0778541199e33040d78222812f012c0028c07002a03f461980ff18b603ec0218cc9199a08fc65e865f0372053435d80771269012e0028c07002a03f461980ff18b606e404580fb0006010c0488001193a0924026826b04da32f414682b70f660534131897d0096098200ac003000a301c01f8015074e01b404b8b89009e3aac23286e91b1e049c26a81050492016421d83e0820b0014603803f00060054036809717123aac3748d8f024e13543738e57009e11941d3808f092e373c34082491c9e1674125850f000a301c0008e6701ae066c203881102ce316a05fc1590a19025e6648003002a01b40218005009a025c21883e911c61cf43d08b81199a08fc32f8cbc81730e9c6148680812f3324001801500da0014603803f012e119405c81270e121c4c72b872f017e332c081c5590a1102fe1d38005180e08e474d8c5b0a1e2b1c4088c7f034e2ddc66040b99992010c00a8003074e025c23284d50172333473e8005180e135c05f86590cbe333c65e849b07da08fc2ba40bf999233142438003002a01b41d3808f0086038400084b7020a1dfc3be8c7f1b821d4c6e383f71e8614342d485af0b5616c400b80630936325414d867d0bce32e466082bd0506095205cc4d50aae12b405f4097999233142438003002a01b40708005180e00fc000809701721bdc37d8dc10e5212c41d4855918fe332c1fb8be1199a197c2d782911979005666480e1000a301c01f8cc708d2025c37b870d024e10a40018005180e00fc6648cc708d200545c4804d09aa02441c48cc5074a10c462440158856013a001ccc9198610746648cc3000a301c2f286f70e1a038426c88d1002a000a021ccc901c20014603803f0086330c20e84d90bca000c37b801517f1010e32b8cc9000a301c01f8043198e11a424284290171010e08183a50cae33240028c07007e01b40218ccb0ab2122405c884508ca2e24340804d086230a2021c10300da3324000810718fe157c0218b8901e301340784107820601b41d2800117c201e45c484311c5a0fa203cc08f000a301c01f8eab009e119434082390a1e01e462d41039992195c6628487000a301c01f8411017211a4663846501c2040a082c487000a301c01f8411017211a4663846501c2157c44f87810dea073c76a81a318b608e4665410399923314208848702060e9c04786570002353c66681051996156425b877f1b821d4c1fb850d0a1216bc03184d50936158c796863114563af40b0410589322fa40e0817882070e9c27e84991d362fa42a78179199904060008477183903de796889a81eb0014603817d0aba010a072cdb7186d01b620580010eb201b206ec081000a301c00080fd035a2e7c61782770e2e20746e58b8d18fd01e60028c0702f603fc3738e5702b600040d481a71996330424c856117ce01e206cc0fd176e30aa069c85118722342038c0c5000212dc5528659197a311c6674057800a301c0e081b7037a30cc63f8c5b02ee301201ec4211c4614c201bc423199900be01e8df2800b034c0ab8cc9006e034c6628411090e00bc00285570002015c1d383c7198e0d4c5e380e10205015e26e84d5198a104424380050aae14243c387530ed61dfc5898cc700e214f402b4071994615a202bc4991c4a20dc2328bc701c212c201bc057000203d466480d9178e00dc03880050aae10ac75586f10e5203742328469198e023c24b868101ca211432b80f705ee333a07bc557000233345528cbd0522035c1c6874881cb122429e8cca81bb10ac75586f10e521bb437a80db005e00142ab84b10912122c2428ccb199e331c65f808f060e316c65e8ed5007631fa06cccc901ba2e24073842b0686036206ec005086235742b5407180ae00bc0028557000203ec08281071866316c0d28071178e2cdc66480bb027a1c7c39480d900fa2e2206cc02f1992000459b80050aae039c21580b68177102c2188b8901ce02ea038c1051866041c62d8071081610c438c8b8880e30414619810718b6069407d80050aae04f46db8d570e621bb476a8c7f1aba01c45c440d3826200be0178197178d02de2328477085e12c2034c42d1999010e06d8eab01b21bb466586f500d100be021802e80f332e41348cbc8087064c63f8043171200142ab8ed5016e1cc2038c3171d5501b6664842b1711010e0218cc302ea0014000806d1992034c63f81871aba316c2058431199a3314062848700e230cc0d281010022356c5328277071216bc0a1861480e335740a98cd500f20f0c038824481a73a5400240bd833e3014069872c8087010c036c0e11991010e1d981750086) (ReplayFast.packedGroup 6 0x4398873b039d00be0278bc7004a330c0058cc90aba03ac0d1802f197a00dc6db8731039e05d46004037800a30dc603403584ee000414581ed198100be0028c07001633242ae80eb0012331c247802f096a03943bf402f800a301c07e800b1992157407581a30542074c3988db7185500960278bc7001633242ae8009198e123c0d18467007a2e2402483b301d612c43c086f5039e05d467f4017801633242ae80eb0012331c2478005180e102c00b8cc3008a0e7c23384b10efe1d944194017805e3314205804f178e002c664855d03460014603800108622e2400b80bb004900be205804f178e002c664855d01d6068c0048cc700020e840178cc31e861dc46e086f50efe00dc67c402f8012331c1d0800b19921574075848f08ce12c43bf8dc11e8500960ba8352802f00e46f98dd319a1002e0048cc700161214664400b80160c5c5c4804f004a2f1a005c00b199e005c66081a1199600246638087000a301c000802f171200e40718df300761bb414186f512b2015c2af8cc8805f00146038ccb0016333c0008017198200d4021803f050625640de8c5b02ee03fc0e08c3303423324027855f18aa2f1c05e8cc3005e3312021cccb00c2331402e81d0807f005c6608001009e2f1c023873b0342002466380870e821cb467c8cc88017002c0278bc68077016c01d400b80160c5c0128b888017005c660828b034200246638087000a301c0058b8900b600e4071803b9b0637ca005c00b1986005c660828b005e33140308cc9034200246638087000203ac2af8ea91c561ca401bc175016e0d4a017c4311085002e0048cc7000a301c26c802f00ba002c61980370076119c664403b8012331c1cf8005180e01141de87610ece1d1c3878447024e143c0ba81771a8e316a017c037002e3304017803581d63322017c009198e021c0d0828b005e2e241cf8005180e13640228dc30eca0ef4232846b13fa2f1a017c05b084a038c6c1802e802f00246638005180e0004664804f01d6157c5e38017171200e401e842b1be6330c37880530e5202dc05140178012331c6658cc901d6157c0278bc7004a005c66283a100d600040448b8f199e00d40f78ccd07ea19646e0877f113d00d60278bc719963324075855f004a005c6628047000202245c78ccf0012331c65e8e8901d1005e0008089171e333c0e18009198e127400b80d7177e09dc1478cb9197a154432e878309761c2c6618625074a10c438a40258816210a00bc009000207d40e18bbf023900460688cc91712039c02d8001021e33040d5824b00761dbc5d58cb8801300140088bc7004a011c00b8009198611dc21880b8801300fc0ba800918b600d46658005180e03fc26c88d10e261cbc664841d020500fe0088bc71bc2009200bc011178e00940238005180e0004662803f0142119423b8cc9002e330a01fc035199633140028c070012316c07f8011178e05d406981011985009601a8ccb087e00946644035800a301c0088bc7006a11dc66184d9008a332420e84650012316c07f80010086027c0ba88d1007e1c2438887130e1e31fc72b87550e421bb45f083bf084209dc2c78b89009608fc1ee8cbd197233340768c6b0cbe0e14154404b800a00445e3803508ee330c0008c070012316c07f84651992010c04f817511a2011420e84d90e261c841df8c9d0b263332021c005180e1364022841d008e01445c48c9d08421ba43718211077d00d624c8005180e002462d80ff00222f1c00080351986029405189fd02ea008c5c488d1107e102438480ab0a1e1bba01fc005180e002462d80ff033a31546644035802204045e34017806a12aa004c011178e00040048ccb002e05d465f801f013d005e6648011178e002466584990a4220dc661841d000a301c26c8045037a000404780d7007e30cc07e88d10e121c4c3a2876b0e422e8c6628681152e11941de801700863c9c0c48c7f0abe1612021c5e704ee0c3412c8255197100fe0088bc70012332c0c78848801333240088bc7087e00146038559004a010c025818918fe068c07581cf0e6236dc5d88c3303720024661847713f9002607585590346073c39b87290e621d4c386872d011e10fc0028c070002107446887890016003401f8009072d012e0218011178e10fc6648025000a301c0f984771986139c26c888e808733240088bc702ea10fc6f080259712039c0124011800a301c008804b18fd00460028c070022316c0bd8002802310fc0268043199614845c48069198a10640db849901b633240018175043a21246aa8011186501a621f804d0086332c0db80011712023c002806918b614840018175043a05bc0b881130662045a034c3ad01b60014603817b107e01e40368cc2809b01f40268cc3092e02440028c071992000c236817502f6316c0348c33012e332c24087f2812f038424480dc809b0eb40478005180e10c4026800307d21cf40bd87a118b611cc2bd802d0226190203eccc5012e0014603800100fa01346618793081d025e2058cc5000a301c664800301c205d40bd8c5b00d230cc00880af1996156404b40af8a4212640578d548023121c0028c070002155c04b8ccb0a422f847938277002206ac18f8cc0812f03f424381ad0922299406c877b0f0e12dc738850c80d321242b1878e809f0014603804b82fa000a021cb8901b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c64628071117a0ba403185d10bbe176c45f80570f62230a038c8c502b2082c01982d1113a19dc017406f86460f6400f847880af015c470807111ba01d44718575042601bc450839d003501c6108807900e2239203cc0790b1e01f203cc0771c2e228203ac07511ca01e446e85db00fb28fc1bb88e680f301d4472807904160afc03b8b7f114101e603a815911c901d6737806f85e6015c5f288e080af015c03786b511cd01be03788c900ea163c35e801b00f2300c471407980f201d42c786bd003601bc4648d990c0a186433588df047a2e0203cc0750b1e1af400d80570d6e19fc76d407591ba015c108807196fe39ba037cb8b00af179c472806300ae239c51f82bf0416056202bc5e70c69012e1a081cd070a0a9c02b401f80963392001c01f000501b616083e280d7161c11640698d4e134a032c24f1a5500ce349802596fe082c032401b914223740348d7300da006c01983b3004a0f64035807706ee2eec4b98123157101ae4b88df7156d00ce1998068804b0ccc1d9802502b2084c31a81590b3a0b144208374804b0b145748971154e2b84703843f0f4a37dc55b86df098a14b430f83bb1259006e46e88a10b3e35cc2c080330036169c10582d70232009416340338b4e15ec036864b0c1e15fc33f8d7300d20b1410a806b00de347467a80c504620b24019406f847a08cc68180c500ee00cc574892d0d2a1e54361406b8c96183c4718071060a01ac03740719a3a0cc403b806f854a29b2036c06914720b042be82c518e2101c2d040699ae601a4472406b80ee099a034c07714fa376c1058b8104cd019645286b280c33ca42ba405d82460aba02dccdb0766350c16b40578576366442f8b7f174a12540d1827a807f00fc2ba40278c7a1a8c64f802680a709cc08d8e0680a30844152827505ae05f4612404f866a0cc4143404d8bc21764495403b807615aa025c0210b9901262be87e0808f3c4416b4041911224ca01ace610b41002e2b58d4f006a01042b184f70ce20234044808f018a308c11e8231047e002c0c0884f0bf2346a005c2d91a362e4c5eb8ce3000210ac005404598a2376c411403597020104334856309ee00d425380c701921952020c671008e03e402083950afa0b042cf8d530cd207541e4834b1e5e0cdc0da81b10089011e2be80410582159c338859f1aa619a415882b3079214bc6a7834b171e2f240de8f2f066e01162fb856e808723cc04a889880830b0433880410e6a18bc17140418ce2010416080431cda05a40ae897e808717b472840418afa15d4338859f194e2f7c42d403f8ca60a2201ec9b10e462a4a010c333004200f422a80430b7e0f741e88023026a011201ec03f1e5e0ebc010803d00463c2c2268047008236ec02880590901011e0fc825e808b106c23c403f80ea3cba01ec03d024237941ea403d8042084c12f84cb0a46008410a8e6505960f540b58529065e113401f4021804200f4021c45503322b9454585ff050205a404c8630807b00f41998f2e808301d40478683065e00fe0e18876807b01d4226808f0a9e21da010c03d08aa097c103820500ea0ebc01086c90cd1008601e845508a201d412f820708c2113433886a116f2081c10280210a9e1dbc07984ff07ca120201ec3251cbd00ee0ef81d706c2152406b40278c7a0d843ef86a3004d00e6165880c806f006431b812480632154359402f80ee1aca013c8951d3e0192012c6850b3a1392011c0310046085a00bcf2902b100561a086970b2a0732008c2a504a6179c031866304de1acc333860b0c1a19cc33b8c250be209c418d80410b95002e6dc8eaa801302340628881109e30c4437875f088a136c6764005815a358a001c027005a1942000ccc9199a00146038015171200e4001800b18fe0024663848501ce10b403786f10e52000461981b309e201c42ac8cca800300545c48ccd085a0014603803901ce01bc3738db11ba20314001800b18fe00046178cf7035a316c665849d0022207200ac001000603c46648009198e00146038cc3008a0e7c20e846709b20ef43b087670e8e1bf460585e7199a018c2854003802a002c63f8175000606545e34015802e33140058c7f0012331c0028c07199200943c78b89082a00e40738014804b33246628009198e155c0128de1178e0384234835d1d8500966648009198e33142468b89082a002c63f8009198e0014603803901ce00f40378cc30de21ca4258846508d23c3c5e34017998a00246638c33002e00940178b12806b1284366875c805f10446644025800a301c07e8009198e0e8424680010eda1dc43bc8d57089204fc6158cf71a92179c16c8ccb18b633040458b8f023a04541f8832b0d96105a00bccc908ca0024663800108d2119c5e38c1d1985002e0278bc7004a330c000800b08ca3072005c04f178e005c005805b10862e22005c00b199215740758009198e123c0d18087005e38ac0ba8001009e2f1c0128c53198500be0278bc7004a330c02980170112002c664855d01d60024663848f034614b4002800104ee00bc6198037007e00ec667827f197a00d4600865702ea12d46cd81ce807f005c0278bc7198a00fc4218414807f002466383a11b823d0c664403b874a36b424f86a90b76035c276868b1376051c2dc82cb03f60b3a01bc04f178e00946618053001633242ae80eb0346) (ReplayFast.packedGroup 6 0x24941bf87d91202028c050862100361404185806d11c9028e0438071058a028c4584039801e24e4009808700e201fc492837f0afa00e405082c506161b6c00d40a1801e203449c4039801e24e4043807100fe24942be87d9098a1fc401c8e5902ca14ca043c0871266003c6478938810f01fc030892480ff364c2c7807f066620ec052407f92022e5c44c400f801e24d4043892500fe014444c407f80fe023e1998070810f01fc0388333001e24d444c80830cca0174480408386fe1bcc612400f80fe01c41bf802111e6020c005891b0666226402186f3001e120c0c28339029e266c26281db0a51020e492807f00e2084416b83330422266c2628d8c810320ec6ed407f867a0af46088933005b376c10580a0803704c40f286f3011d003e46a86f30709003600680cf02b2082c65d400d819e00342e08077001e0ba443f400f819e003401786910fa200b43db803d0f95003600686110035003603f80cf001a003c05e880e801f0034409802d019e002c40485070a061fec79f87fe801b006c04083411b32020c01685e7001e003405a80b1016618943d18db71baa392c09e82de8107033c349831d0d650206067802d01021f446698083010e14bc43f40878066033a042ce051149020e06780810fa2334c019887a8103033c0168081110e3afc10c8a6106721f72040c0cf1a02385c019887e80ff033c00d807f0e4e20ac016808107060ce404188270c5a094401f87d119a62082041c0cf00fe1c9c3fa86930d6620ac01685d505ba1f42040c02d00360a7461082a5104d01fe03f8083010a0c6400d407f819e1abc038402d819e018c17480cf030201fc01685c1110501fe067818100fe19cc017407f810e02142f8405f8016022a016c0cf030200bc34887d10026017c01682c5019e01fc02287ca80ff28c42f48db480bf1abc60c82e1046e36d2016c0cf030200bc34887d1005a08ac0678181005e1a4403f80cf03020b6400780b30106021c04080851772319462c845f160a08846308c6318ce1dd43a1402d819e0604353829300be00b4068836f05cd00b60b9829304ca0c540168e390605017e1498261019e060401786910fa20b6405480b5016202cc041808701aa0dbc32483ef018e317409d8c2d00be13c463a40c7960a36146be407f819e060403186a7010e02140b98d7b1c522c14676401b8036034c0638083010a146419888268037033c06380d9005e0ab43e580c7019e036401782ad0d661784070807f004a006a03fc0cf01b21acc2ea87d100c6160c03f83790d52100c04c40d9819e1a443e8868f0d2619d406c80c70106021c39380dd1006205c3fa80db025d037639380cf0d221f440638355018e033c347867501b2020c043882b103e1ed406dc52d0a3503660638331019e031c06c82ad196a034c06c80cf018e0ab406d80dd0d260384393882681c3031c06786b300c6175401387d081bb020c04285190fe9036e06780db0d1e32d40678083010a146401287f481b3031c06780770b82036435986910fa20d5406dc727105503667aa80c681a7080c063401f9a62007a063c0d3019e01dc174882f01a6031c16280cf00ee1abc2e086b310621a441b487d1094e17a402289f081a71fdc0678e17006620ba067cd4f0fad031e04180850a32206205ec3330305022604a87ce807b00f401b8ee5038e01dc3044037806e022405e8cd3125e00f4174812b0b1e01dc2ef85350ab5022604480c1976a01e2044c68f066600bc0c1403d91f20d1c06080890d52022405e82ad0302215c10c86af007a29844d840c183021ec4044c21119a6165c70b8405011102f62c786af017a0ba403185df147e14bc28180c103ee0252060c2e900c601dc297858f0bbe28fc2ed8535046902fe47c82ac817b163c05d82e919a6018c2ed85df16ae07dc51f40bb91f21f1a05cc35b0d71007600e8f12816f0c2c0f28c8d0de6060c2b940af8d662dfc04b40ab8bfa3c74300408f93362fd2045cb27001300240ee804507f100263348633001101166a7806d0ebe022c19c8044811b15ec44b40458582011471d8828811701b46118d4f00da02ac618875f011e023404586bd05b202bc022887910de20a4442884f057a111425682d319d231dc25f83111a3d01164af8044815f0b044128017110102ae03682511dba01b4004cd4f05821d7c0478009008b03140ac820b008901b6055806d0b4d02ae055806d02ad02ae6a7820b01560ccc056899b05ad02b603b82be815702946ed81c8814b376c462406d815e0f5c1e280a501561604735806c81570f5c1e28a5d0d4e0df40a484cf060613e4113855280db02ac35383d7078a29742c0868b014a01b40678293028a1b5a055c02d015a0f5c1e28a5d014a02ac03680b706e22f6205bc6a704ae3a9a057c0ad014a02ac03686a701823a9a056c3d7078a2974201857b00d61902055ca5f013902961eb83c514ba0da40528e37019e01b46c340a586de0d7c19c8d4f07a60f5c1e786a70d0a1b842be859d0292056427c852d0a9a154c03d8247053a0e0c5418a8d154610dc53a40a38666266c5f640a18aea20ea04fcded00f102662678228812f12f42ed8474812b15e432687c481230714495891f0bb624b202cc0591b7502266a78a110302177c2ed85d113b6283c3d88a0a80fb3cfc0c040799a9e01c203ac30102b1)) (q (ReplayFast.packedGroup 6 0xc03b8377005e1a444978077057e082c001837700022e043bb89268003000c000807706ee24da001c013000600043b14003946201143bb844080030044004800b005e1a4403b837700021f6c00d40018002007c008800900ee00bc348868d06ee24bc162800b1a2a0d3c2018b0d07560f9c261873d0006377c199801c803f004403b83770042093411240018012007c0008563194e112c2b585770a8638b41d1400180020084008807706ee007c004800b00e62444126802b15522b8c2c68427148100ae2828af3165a131c03340218022002400588fc80030044004800b00ee00bc33a83770816329c1a780010ac614b40108aff1a762daa010c01f001201dc1b58d1516b60d3c00583fd1cf9007e008802f0d2201dc1bb80090016006e47c8b668023004c004c011003600240ac401b803601dc017869106ee0084283802b003e00f45b3402b807a2372010c03d16a9007e2618efd08062e9c03580030296007c0648c410aa9007e26185bd15a6345200dc07706ee0b0a008c02f0d22022c008801b11ee141451f801f007a2d3200dc08b00ee00bc34883770a06141c2c6801b003f18cc12887e30806339c21c82f51df1006e357803d16c90046045802f0d1a1abc261800d0022141c51f87a900320ccc2708f1500e10046045802f0d2200f46808b4c801b07f402c805509c5002610580ac80032444000801100121ad45a540099222000400880091a9e2d144378b270d3500260048d4f001900260058331041e002400340118036004400f8013149a376c1058159007a2d0a00fc01f007228fa00fc0bb003e29240468a4b0d220084065401f803e291c358401f8176376c1058159003214bc59a886700c61acc3488503167e2c243f388968023007c51f80110f520d941748b090a062a1a00fc03100562e1c6438bc10a5e361200dc01f005a004429781810d4e0da43af880b1bae18e41b3887680232d0c00d8010805b007c016803191c6352c5a38691079e00c2016c3331da200ae0058abb1a02140c55f8aab0d220f64018401f803e238c51f815904160d9415f401f803e056401583690082202a015c1810a5e007c0ac820b16fe281200fc01f0f8e2d0c0098036803f01dc1b4801104a223e4015401185d22d0a000c9111a9e0004008801f151a3b7c59e833310a6263a00fc911000200443bb802d007e181400f8a89008601dc5ff40438eee0604500863d1b2a175459f401f82b201040c0863d003d010635382c506d20bf402083331a8e0cba020c4a5052e1a2c2608111079900fe0348777030200fc5008d950baa07dc59f403f830215f439a8b870d02047c00fc0331406007c3de402d947e00b403b88a51c0a2762016ca63147e2ffc30286b30d261a444ec897b157d007e3488a47008a280a008cd4f007e004400f8b45149e2a3410882a516fe396c3d58a071692289c49640119a9e00fc00f877715122194524802d18a22cfc16e8011168100b603185d505ba2cfa00fc01f02b200360068a8c803f082c00f8a4f151a0a9472d802d169100fe51a8f291a9e2b0451f88a518a22e0455f40019222353c0008ac1147e0cc401cc0171469000619883350001007e0ac820b042600e415f4001803e0004527898f007e0102016c2130afa00b45c14041857a0a6440d8b0a807f21bc1058213042a0b5408c812316160f4c79c4001803e24440ac820b0426000401cc06310aa15f4016c5fb079e03da000c9110cae2dfc01686a710c60d7c64d830500521b4c4038d0919c63c04637878d000100b66ed8b7f1371007e00f89068057314459f401f86621ddc5da8a4e803701dc0e3400f801a235419a800d11aa003c78d8dec801f0cc4038400d803624d40068933001e0dfc01688f3008200e401f88990086381c23883b30092002c00f891b0de6079410d8d25014e00ac4cd4049924a20ec6c58e011de900fe1998039801a003c0168041126601e42c880c11bb632c4492820b170224b2016c00d126600b44928039066601e415e8ddb18220cf4105833b050a24e201cc00d003624d4016892511320174480806f0f5a046404f402d801a24cc2b8821101820ccc44c8b9705ae16647ac890080370034499801b124a20ec15280511cb6023c44c401b801a24cc00782a5003601e42c88d2d1162396c0168041134e17bc781892c80370a9400d88f3005a0b5c612827502fa00fa016c00d1266082c5c08de9125a015c30385d717fd006e0068933001e243c2228513125a2bf4025400d803623cc0168071007224d400680490aea082c025c2a51dea00fa024c92d126a249441d87aa801b003c00d8039126a0124492800d0d0215d406f820b00c9012601c8935005a01c4028803f86662262006c00d0b0616a408f893900961fa44584039801e006c01c8ead0c561a046fa89251c2e1aac4584039925a003c00d803911e6249441d895b05ae0ecc1dc81190f26240201cc8f30afa15d42cf820b0766216c02985a51131006e00d80790102006c0308078804318b401f401b8666006c48080490fde249200dc89900362e5c492401b82460aaa007c00f1272021c038801b004224d400986db0105006e0078939010e01c403f89250fb200e400d806d101a0ae434182d302320f2c485406d8c422264479801312360ec40a78482803700e400789390026246c043807100fe) (ReplayFast.packedGroup 5 0x7341a0801105b2060c49140118cb63baa006c12312790016008800d000a007400980030a5e00840c185e280431abc0108503012900860c183b6800b00840068005066d008633d857d0d4a0b0401080df006a34c468740218afa1a9416080350b3e343c19083aa803b1a9400e857b002218f430188950e6a31e41d6802104b622d4011c21502b1008616e8010803b004c00e8007147d00760fb801180060602006c3330026000c01e800d000600440c082c10afa05642fd8459080e153470c400d8d5e00340c0873903ee00743578b65012a17542818b5080231abc009800d0006060401e802100460b740088b650baa2d42011c01300060072010c00303020b042be80210d4a2e0c2ba82dd1d26116c144822f0c862e1c6cb8099080d008600181810d4a19140108f530511008600280030302004c006803d003a0b741008097013602bc7a08a2c803b00f416d40118d5e140c044400d80061f1a003c50514b10016006801d00420014431835f1936017c7708045060a3c0453c8515146100160028545094e0e2c2b34005801a00740028007079e01ec21e4007801a007402786a50662008400280c3002200aa002c00d003a0cc4003804f00420cd435280050046009c015cd6100c608ea013c49b0021008e1e78b870d0e11f423d4021801a00a4198800d02b20034109800d003a00843a582c1099e101a010c01d0e960034013857d0d4a1a2c1678661170e1b3c714401d801a007400fc15900c617ca00ec04f001a056419888390d4a15f42fd822f00521322006c335000600347a4800d003a07dc15682010d5e0244359400d80c6003400f82ad076d007e006820310c6326c32786a706be3a9c00983050171003600e801f06be00342a2840309fa30fc01d400d803e0d7c15686a300c6007416d87a90986003400c401f9d821a8c368801d003e299c03d8b5a803f1a8c368864704a23b4c1c98f01159a2de200ec3310042007400f800703e215141b18566803b1abc00f82ad003a147c1db4021803e0ab46da401f90c601dc00e8a3f003e008c01083ad1b2e11e2011c01d10c601dc10f8021947e0c1468884111a35007e03b80190046024c182821f0691007600985c9055a007c1ac8a3f05ba007200fca3f0d46172415686d10c7a007603180cc80371cf417740118992118a004c0091dd22f045f881510012002c04581811dd2353c5e08bf11d0e0044062883d10de220443c884f088a12a469340118d4a18ec52f8bc1013a154c06b81bf145d00262be859f1e921e5c698862d118215f4160800b0d4a174c04582411cf20a541b983db04b6343a001c0010986138408c86788003))) (q (q (ReplayFast.packedGroup 4 0x14000802b00061fe470289fe800318d4015857d001600b400a805702b23c945c1820b076600044f380531bb6250c19989b6802b1a3c001801513f500ae0178333000600c40028011006a26f4015868f0aca2332015c011005500d619a802e80630044220402f802200143f582a311d1009e0b58e6c803b178402b8333004d006e5bf8ddb008d004e3d48006802302fc00180130eee0844008817f05a1004e0088003030200f43ed80131356158c669852d125e057c362401186660072004c0111151001e00485f300ae006c0c082c1000e013410484730bd2042439e400982b2006a003c0570036002c003801b0012002c00d80570a0e234c453802d8d1e009200dc02d0036015c2ef802f0a0a00142f5402f8bbe3652016c01b00ae177c1b5402b800a249a00dc057003637ac45440278afa05645c380751706084c07b40218afa037c05583a717050076001818280230b640c18011119900562f086b280230b6435780150022083400e8013016d007600285d90f52015a008c20d002200542d48693003a0b640c186930d6614ec1c787a90f922d5200ec6af05d9005600882d90306249c6ca82d90302004400a863d0d4600142c1846f133e0b7419386d0802b0b640c18b670a5e0b640c18b67000a1abc28f87a90419004634986b3002a) (ReplayFast.packedGroup 3 0x60158033000a01dc000847e800b000c00b802a800300ac00f800500520cd4005857d0002222c02d400b805600b400a4005802a0ddc0158005010a01dc00588ae800b00ac452820b00ee007c2be80150d1e00042f080571e4a001400d8021049e016c1378025054a003200dc01b0056008c28b85e100ae009c679401b800a00ac452820b00ee006a002c02b003e008c28b85e100ae33cc005800502c6007200fc635002b00ac00a801e802f17cc3fc40158056000428280571706001400581590416145c1e282c10afa008c00a88b5125e24dc2ea82be802b00ac00280030ff2082c00a8b7f138d005600b802a8003)) (q (ReplayFast.packedGroup 1 0x6001800100fa001a002c001000a000c00340058002001400883330006312c6e4400b800600040038ed3095e004c39e879f066a072c00c40059d0e) (ReplayFast.packedGroup 0 0x353c00780050016004400080030011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26367 : (runProg 6 (evenMask 217) (s26367,get4 s26367 0) p26367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h12 h22 h26 h28 h30 h44 h46 h54 h61 h64 h76 h84 h90 h94 h104 h107 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26367 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4332,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),Z5482,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,Z7089,Z1797,Z1797⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4716,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5614,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7417,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4866 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,Z5744,Z1392,Z1392⟩,⟨(R u44 Z2253 44),Z7722,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3385⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5017,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1614,Z6758,Z1614,Z1614⟩,(R u121 Z2542 121),Z3692⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4399,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z5500,Z943,Z943⟩,⟨Z1831,(R Z7158 u104 104),Z1831,Z1831⟩,Z2842⟩,⟨⟨Z295,(R (R Z4801 u12 12) u76 76),Z295,Z295⟩,⟨Z1191,Z5646,Z1191,Z1191⟩,⟨(R u71 Z2023 71),Z7506,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z458,(R (R Z4890 u12 12) u76 76),Z458,Z458⟩,⟨(R u94 Z1478 94),Z5778,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2336,Z7784,Z2336,Z2336⟩,Z3441⟩,⟨⟨(R u7 Z713 7),Z5044,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z6871,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4512,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),Z5531,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1876,(R Z7278 u104 104),Z1876,Z1876⟩,Z2864⟩,⟨⟨(R u71 Z321 71),(R (R Z4822 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5685,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u57 Z2100 57),(R Z7588 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4955,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1560,Z5824,Z1560,Z1560⟩,Z2431,Z3505⟩,⟨⟨(R u71 Z749 71),Z5427,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,Z6934,Z1739,Z1739⟩,Z2658,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4588,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1073 u86 86),Z5588,(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨Z1922,Z7335,Z1922,Z1922⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z338 7),(R (R Z4845 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5703,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z7647 u28 28) u104 104),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3322⟩,⟨⟨Z629,Z4986,Z629,Z629⟩,⟨Z1588,Z5853,Z1588,Z1588⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3632⟩,⟨⟨(R Z805 u76 76),Z5451,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1760,(R Z7022 u104 104),Z1760,Z1760⟩,Z2683,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4343,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,Z5488,Z859,Z859⟩,⟨Z1814,Z7101,Z1814,Z1814⟩,Z2827⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4732,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5626,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R Z7444 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4878 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1438 84),Z5762,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 (R (R Z2264 u12 12) u43 43) 44),(R (R Z7739 u28 28) u116 116),(R u44 (R (R Z2264 u12 12) u43 43) 44),(R u44 (R (R Z2264 u12 12) u43 43) 44)⟩,Z3412⟩,⟨⟨Z680,Z5030,Z680,Z680⟩,⟨(R u94 Z1634 94),(R Z6808 u28 28),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u121 Z2550 121),Z3727⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4416,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),Z5511,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u44 Z1835 44),Z7174,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2850⟩,⟨⟨(R u7 Z302 7),(R (R Z4807 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1207 u20 20),Z5662,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2041,(R (R Z7529 u28 28) u116 116),Z2041,Z2041⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z473,(R (R Z4894 u12 12) u76 76),Z473,Z473⟩,⟨Z1485,Z5782,Z1485,Z1485⟩,⟨(R (R Z2346 u110 110) u125 125),Z7841,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3447⟩,⟨⟨(R u7 Z720 7),Z5048,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z6889,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2613,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4540,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5560,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1894,Z7293,Z1894,Z1894⟩,Z2869⟩,⟨⟨(R u71 Z326 71),(R (R Z4826 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z5690,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3254⟩,⟨⟨(R u107 Z535 107),Z4961,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1565,Z5833,Z1565,Z1565⟩,Z2435,Z3521⟩,⟨⟨Z772,Z5431,Z772,Z772⟩,⟨Z1744,Z6965,Z1744,Z1744⟩,(R Z2663 u116 116),(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z1079 22),Z5593,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1928,(R Z7343 u28 28),Z1928,Z1928⟩,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z4849 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,Z5707,Z1369,Z1369⟩,⟨(R u107 Z2226 107),(R Z7673 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3352⟩,⟨⟨Z641,Z4995,Z641,Z641⟩,⟨Z1592,Z5858,Z1592,Z1592⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3641⟩,⟨⟨(R Z809 u76 76),Z5457,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1764,Z7054,Z1764,Z1764⟩,Z2735,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4356,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 (R u22 Z882 22) 26),Z5492,(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨(R u44 Z1823 44),Z7122,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2831⟩,⟨⟨Z247,(R (R Z4744 u12 12) u76 76),Z247,Z247⟩,⟨(R u71 Z1165 71),Z5633,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z7462,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4882 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z5769,Z1461,Z1461⟩,⟨Z2310,(R (R Z7752 u28 28) u116 116),Z2310,Z2310⟩,Z3418⟩,⟨⟨Z689,Z5036,Z689,Z689⟩,⟨Z1640,(R Z6842 u28 28),Z1640,Z1640⟩,Z2564,Z3753⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4467,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),Z5519,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1848,Z7209,Z1848,Z1848⟩,Z2855⟩,⟨⟨(R u7 Z308 7),(R (R Z4811 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1226 84),Z5667,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2052,(R Z7552 u104 104),Z2052,Z2052⟩,(R u44 Z3079 44)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4898 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5787,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2404,Z3471⟩,⟨⟨(R u71 Z733 71),Z5053,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z6901,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2621,Z3914⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4560,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1028 22),Z5567,(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨Z1902,Z7307,Z1902,Z1902⟩,Z2875⟩,⟨⟨(R u71 Z330 71),(R (R Z4834 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z5695,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),Z7599,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z602,Z4965,Z602,Z602⟩,⟨Z1577,Z5840,Z1577,Z1577⟩,(R u107 Z2444 107),Z3546⟩,⟨⟨Z782,Z5438,Z782,Z782⟩,⟨Z1751,(R Z6992 u28 28),Z1751,Z1751⟩,Z2668,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4648,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R (R u22 Z1100 22) u30 30) u54 54) u150 150),Z5598,(R (R (R (R u22 Z1100 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1100 22) u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7364,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z362 71),(R (R Z4856 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1379,Z5714,Z1379,Z1379⟩,⟨(R u107 Z2233 107),(R Z7688 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3359⟩,⟨⟨Z649,Z5000,Z649,Z649⟩,⟨Z1598,Z5862,Z1598,Z1598⟩,(R u57 Z2512 57),Z3647⟩,⟨⟨(R u1 Z817 1),Z5465,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1777,Z7067,Z1777,Z1777⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4371,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5496,Z917,Z917⟩,⟨(R u44 Z1827 44),(R Z7134 u28 28),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2836⟩,⟨⟨Z286,(R (R Z4749 u12 12) u76 76),Z286,Z286⟩,⟨(R u71 Z1172 71),Z5639,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),(R Z7477 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z440,(R (R Z4886 u12 12) u76 76),Z440,Z440⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5774,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7757 u28 28) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3425⟩,⟨⟨(R Z700 u110 110),Z5040,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1657 u128 128),Z6863,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4500,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),Z5526,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z7232,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2859⟩,⟨⟨(R u7 Z315 7),(R (R Z4816 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z5671,Z1235,Z1235⟩,⟨Z2056,(R Z7568 u28 28),Z2056,Z2056⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨Z493,(R (R Z4903 u12 12) u76 76),Z493,Z493⟩,⟨Z1553,Z5819,Z1553,Z1553⟩,Z2425,Z3498⟩,⟨⟨(R u71 Z742 71),Z5423,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z6920,Z1729,Z1729⟩,Z2632,(R (R Z3997 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1064,Z5576,Z1064,Z1064⟩,⟨Z1914,Z7320,Z1914,Z1914⟩,Z2884⟩,⟨⟨Z334,(R (R Z4839 u12 12) u76 76),Z334,Z334⟩,⟨Z1341,Z5699,Z1341,Z1341⟩,⟨(R u44 Z2151 44),Z7622,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3317⟩,⟨⟨Z620,Z4978,Z620,Z620⟩,⟨Z1583,Z5846,Z1583,Z1583⟩,(R u44 Z2459 44),Z3609⟩,⟨⟨Z798,Z5446,Z798,Z798⟩,⟨Z1755,Z7001,Z1755,Z1755⟩,Z2674,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4668,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1132 7),Z5610,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z7385,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z4862 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,Z5739,Z1388,Z1388⟩,⟨(R (R u107 Z2238 107) u108 108),Z7712,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3376⟩,⟨⟨Z654,Z5009,Z654,Z654⟩,⟨Z1603,Z5871,Z1603,Z1603⟩,(R u57 Z2525 57),Z3663⟩,⟨⟨(R u65 Z843 65),Z5469,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),Z7081,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2764,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4339,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z5483,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1799 107),(R Z7090 u104 104),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4719,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5615,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R Z7418 u104 104),Z1977,Z1977⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z405 1),(R (R Z4867 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1393,Z5745,Z1393,Z1393⟩,⟨(R u44 Z2254 44),(R Z7732 u116 116),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3386⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5018,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6773,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2544 121),Z3694⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4404,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),Z5502,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u44 Z1832 44),Z7160,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2843⟩,⟨⟨(R Z296 u86 86),(R (R Z4802 u12 12) u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u22 Z1196 22),Z5648,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2032,Z7516,Z2032,Z2032⟩,(R u121 Z3055 121)⟩,⟨⟨(R u26 Z459 26),(R (R Z4891 u12 12) u76 76),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u94 Z1479 94),Z5779,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7785 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3443⟩,⟨⟨(R u7 Z714 7),Z5045,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1680 u161 161),Z6873,(R Z1680 u161 161),(R Z1680 u161 161)⟩,(R (R Z2610 u116 116) u122 122),Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4516,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),Z5544,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1877,Z7280,Z1877,Z1877⟩,Z2865⟩,⟨⟨(R u71 Z322 71),(R (R Z4823 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z5687,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7589 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z519 u43 43),Z4956,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1562,Z5825,Z1562,Z1562⟩,(R u107 Z2432 107),Z3506⟩,⟨⟨(R u71 Z751 71),Z5428,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,Z6940,Z1740,Z1740⟩,(R Z2660 u116 116),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4624,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1074 u86 86),Z5590,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1923,Z7336,Z1923,Z1923⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z339 7),(R (R Z4846 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5704,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z7650 u28 28) u116 116),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3323⟩,⟨⟨Z632,Z4988,Z632,Z632⟩,⟨Z1589,Z5854,Z1589,Z1589⟩,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z3633⟩,⟨⟨(R Z806 u76 76),Z5452,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1761,(R Z7025 u116 116),Z1761,Z1761⟩,(R Z2689 u20 20),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4344,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z864,Z5489,Z864,Z864⟩,⟨Z1818,(R Z7108 u28 28),Z1818,Z1818⟩,Z2828⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4736 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5627,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),(R Z7447 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z422 65),(R (R Z4879 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5766,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 (R (R Z2266 u12 12) u43 43) 44),(R (R Z7743 u28 28) u104 104),(R u44 (R (R Z2266 u12 12) u43 43) 44),(R u44 (R (R Z2266 u12 12) u43 43) 44)⟩,Z3413⟩,⟨⟨Z683,Z5031,Z683,Z683⟩,⟨(R u94 Z1635 94),Z6812,(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u121 Z2551 121),Z3729⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4419,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),Z5514,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 Z1836 44),(R Z7178 u28 28),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2852⟩,⟨⟨(R u7 Z304 7),(R (R Z4808 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1213 84),Z5664,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2042,Z7533,Z2042,Z2042⟩,(R u121 Z3059 121)⟩,⟨⟨Z484,(R (R Z4895 u12 12) u76 76),Z484,Z484⟩,⟨Z1487,Z5784,Z1487,Z1487⟩,(R Z2347 u125 125),Z3449⟩,⟨⟨(R u7 Z722 7),Z5049,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z6891 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2616,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4541,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5561,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1898,Z7295,Z1898,Z1898⟩,Z2872⟩,⟨⟨(R u71 Z327 71),(R (R Z4831 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),Z5692,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7594 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3256⟩,⟨⟨(R u107 Z538 107),Z4962,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1566,Z5835,Z1566,Z1566⟩,(R u107 Z2438 107),Z3522⟩,⟨⟨Z774,Z5433,Z774,Z774⟩,⟨Z1746,(R Z6972 u28 28),Z1746,Z1746⟩,(R Z2664 u116 116),(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4636,Z141,Z141⟩,⟨(R u22 Z1082 22),Z5595,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1931,Z7347,Z1931,Z1931⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z343 7),(R (R Z4852 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1370,Z5711,Z1370,Z1370⟩,⟨(R u107 Z2228 107),Z7675,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3353⟩,⟨⟨Z644,Z4996,Z644,Z644⟩,⟨Z1594,Z5859,Z1594,Z1594⟩,(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),Z3642⟩,⟨⟨(R Z810 u76 76),Z5458,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1765,Z7056,Z1765,Z1765⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4359,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),Z5493,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1824,(R Z7128 u28 28),Z1824,Z1824⟩,Z2832⟩,⟨⟨(R u22 Z261 22),(R (R Z4745 u12 12) u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u71 Z1167 71),Z5634,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z7468,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4883 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,Z5770,Z1464,Z1464⟩,⟨Z2313,(R Z7753 u28 28),Z2313,Z2313⟩,Z3420⟩,⟨⟨(R u94 Z690 94),Z5037,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u94 Z1644 94),(R (R Z6846 u28 28) u116 116),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2576,Z3754⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4474,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z5522,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z7217 u28 28),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,Z2856⟩,⟨⟨(R u7 Z309 7),(R (R Z4812 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1227 84),Z5668,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2053,Z7554,Z2053,Z2053⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4899 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5788,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2409,Z3472⟩,⟨⟨(R u71 Z736 71),Z5055,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z6911,Z1712,Z1712⟩,Z2622,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4565,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1032 22),Z5571,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1903,(R Z7310 u28 28),Z1903,Z1903⟩,Z2876⟩,⟨⟨(R u71 Z331 71),(R (R Z4835 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z5696,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),(R Z7618 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z609,Z4966,Z609,Z609⟩,⟨Z1579,Z5841,Z1579,Z1579⟩,(R u107 Z2446 107),Z3547⟩,⟨⟨(R Z783 u12 12),Z5441,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1752,(R Z6995 u28 28),Z1752,Z1752⟩,Z2669,(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4651,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R (R u22 Z1101 22) u30 30) u54 54) u150 150),Z5605,(R (R (R (R u22 Z1101 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1101 22) u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7371,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4857 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,Z5716,Z1381,Z1381⟩,⟨(R u107 Z2234 107),(R Z7691 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3372⟩,⟨⟨Z651,Z5001,Z651,Z651⟩,⟨Z1600,Z5866,Z1600,Z1600⟩,(R u57 Z2518 57),Z3649⟩,⟨⟨(R u1 Z823 1),Z5466,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u43 43),Z7070,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2757,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4374,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),Z5497,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1828,(R Z7136 u28 28),Z1828,Z1828⟩,Z2838⟩,⟨⟨Z288,(R (R Z4750 u12 12) u76 76),Z288,Z288⟩,⟨(R u71 Z1175 71),Z5641,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z7478,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u26 Z446 26),(R (R Z4887 u12 12) u76 76),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5775,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2321 u61 61) u173 173),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3427⟩,⟨⟨Z705,Z5041,Z705,Z705⟩,⟨Z1659,(R Z6864 u104 104),Z1659,Z1659⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z3795⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),Z5527,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z7242,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,Z2860⟩,⟨⟨(R u7 Z317 7),(R (R Z4819 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5680,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2083,Z7572,Z2083,Z2083⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z514 u12 12),Z4952,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1554,Z5820,Z1554,Z1554⟩,(R Z2426 u43 43),Z3500⟩,⟨⟨(R u71 Z745 71),Z5424,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1732,(R Z6922 u28 28),Z1732,Z1732⟩,Z2651,(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4576,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,Z5578,Z1067,Z1067⟩,⟨Z1919,(R Z7322 u28 28),Z1919,Z1919⟩,Z2885⟩,⟨⟨(R u7 Z335 7),(R (R Z4842 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z5700,Z1358,Z1358⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7637,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3318⟩,⟨⟨Z621,Z4981,Z621,Z621⟩,⟨Z1584,Z5848,Z1584,Z1584⟩,(R u44 Z2461 44),Z3610⟩,⟨⟨Z799,Z5447,Z799,Z799⟩,⟨Z1757,Z7003,Z1757,Z1757⟩,Z2677,(R (R Z4048 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4683,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1135 7),Z5611,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7386 u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u57 Z2947 57)⟩,⟨⟨Z387,(R (R Z4863 u12 12) u76 76),Z387,Z387⟩,⟨Z1389,Z5740,Z1389,Z1389⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7718 u104 104),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3380⟩,⟨⟨Z657,Z5014,Z657,Z657⟩,⟨Z1604,Z5872,Z1604,Z1604⟩,(R u121 Z2535 121),Z3689⟩,⟨⟨(R u65 Z845 65),Z5470,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1793 107),(R Z7085 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R (R Z2766 u118 118) u125 125),Z4323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4340,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z5485,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),Z7092,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2825⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4724,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5616,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z7428,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4876 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1425 84),Z5750,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2256 44),(R Z7735 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3388⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5019,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6787,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2547 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4408,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z947 84),Z5507,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u44 Z1833 44),(R Z7161 u116 116),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2848⟩,⟨⟨(R Z297 u86 86),(R (R Z4803 u12 12) u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u22 Z1197 22),Z5652,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2033,(R Z7522 u28 28),Z2033,Z2033⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u26 Z460 26),(R (R Z4892 u12 12) u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u94 Z1481 94),Z5780,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7825 u104 104) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3445⟩,⟨⟨(R u7 Z716 7),Z5046,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R (R Z6876 u104 104) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2611 u118 118) u122 122),Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5550,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1879,(R Z7281 u116 116),Z1879,Z1879⟩,Z2866⟩,⟨⟨(R u71 Z324 71),(R (R Z4824 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),Z5688,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),(R Z7590 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z531,Z4959,Z531,Z531⟩,⟨Z1563,Z5826,Z1563,Z1563⟩,(R u107 Z2433 107),Z3517⟩,⟨⟨Z758,Z5429,Z758,Z758⟩,⟨Z1741,Z6953,Z1741,Z1741⟩,(R Z2661 u116 116),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4625,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,Z5591,Z1075,Z1075⟩,⟨Z1924,Z7337,Z1924,Z1924⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),(R (R Z4847 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5705,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7654,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3326⟩,⟨⟨Z635,Z4990,Z635,Z635⟩,⟨Z1590,Z5855,Z1590,Z1590⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3635⟩,⟨⟨(R Z807 u76 76),Z5453,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1762,Z7026,Z1762,Z1762⟩,(R Z2692 u20 20),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4345,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 (R u22 Z869 22) 26),Z5490,(R u26 (R u22 Z869 22) 26),(R u26 (R u22 Z869 22) 26)⟩,⟨Z1819,Z7112,Z1819,Z1819⟩,Z2829⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4739 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5630,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),(R (R Z7451 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3018⟩,⟨⟨(R u65 Z424 65),(R (R Z4880 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z5767,Z1447,Z1447⟩,⟨(R u44 (R (R Z2267 u12 12) u43 43) 44),(R (R Z7746 u28 28) u116 116),(R u44 (R (R Z2267 u12 12) u43 43) 44),(R u44 (R (R Z2267 u12 12) u43 43) 44)⟩,Z3415⟩,⟨⟨(R u94 Z684 94),Z5032,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1637,Z6823,Z1637,Z1637⟩,Z2556,Z3732⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z5515,Z958,Z958⟩,⟨Z1837,Z7182,Z1837,Z1837⟩,Z2853⟩,⟨⟨(R u7 Z305 7),(R (R Z4809 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1215 84),Z5665,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2044,Z7540,Z2044,Z2044⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4896 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1490,Z5785,Z1490,Z1490⟩,Z2401,Z3469⟩,⟨⟨(R u7 Z723 7),Z5050,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z6895,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2619,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4543,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5563,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1899,Z7296,Z1899,Z1899⟩,Z2873⟩,⟨⟨(R u71 Z328 71),(R (R Z4832 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z5693,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7595 u28 28) u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3257⟩,⟨⟨(R Z540 u76 76),Z4963,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1571,Z5838,Z1571,Z1571⟩,(R u107 Z2439 107),Z3524⟩,⟨⟨(R Z779 u12 12),Z5436,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1749,Z6976,Z1749,Z1749⟩,Z2665,(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4640,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u22 Z1088 22),Z5596,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1937,(R Z7356 u28 28),Z1937,Z1937⟩,(R (R (R Z2927 u104 104) u116 116) u118 118)⟩,⟨⟨(R u7 Z344 7),(R (R Z4853 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z5712,Z1372,Z1372⟩,⟨(R u107 Z2230 107),(R Z7676 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3355⟩,⟨⟨Z646,Z4997,Z646,Z646⟩,⟨Z1595,Z5860,Z1595,Z1595⟩,Z2507,Z3644⟩,⟨⟨Z811,Z5459,Z811,Z811⟩,⟨Z1768,Z7057,Z1768,Z1768⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4364,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z906 84),Z5494,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1825,(R Z7131 u28 28),Z1825,Z1825⟩,Z2833⟩,⟨⟨(R u22 Z267 22),(R (R Z4746 u12 12) u76 76),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u71 Z1169 71),Z5636,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R Z7474 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4884 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5772,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7754 u28 28) u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3422⟩,⟨⟨(R u94 Z692 94),Z5038,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u94 Z1646 94),(R Z6847 u28 28),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨Z35,Z4485,Z35,Z35⟩,⟨(R u84 Z999 84),Z5524,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7221,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2857⟩,⟨⟨(R u7 Z310 7),(R (R Z4813 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1228,Z5669,Z1228,Z1228⟩,⟨Z2054,(R Z7555 u116 116),Z2054,Z2054⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z491 u90 90),(R (R Z4901 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5817,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2415,Z3473⟩,⟨⟨(R u71 Z739 71),Z5419,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1717,Z6918,Z1717,Z1717⟩,Z2623,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4567,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,Z5572,Z1049,Z1049⟩,⟨Z1905,Z7311,Z1905,Z1905⟩,Z2877⟩,⟨⟨(R u71 Z332 71),(R (R Z4836 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z5697,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨Z2136,Z7620,Z2136,Z2136⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z611,Z4972,Z611,Z611⟩,⟨Z1580,Z5842,Z1580,Z1580⟩,Z2451,Z3550⟩,⟨⟨Z788,Z5443,Z788,Z788⟩,⟨Z1753,(R (R Z6996 u28 28) u104 104),Z1753,Z1753⟩,Z2671,(R (R Z4040 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4653,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R (R (R u22 Z1102 22) u30 30) u54 54) u150 150),Z5606,(R (R (R (R u22 Z1102 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1102 22) u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7377,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z4860 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1384,Z5732,Z1384,Z1384⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7696 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3373⟩,⟨⟨Z652,Z5006,Z652,Z652⟩,⟨Z1601,Z5867,Z1601,Z1601⟩,(R u57 Z2521 57),Z3651⟩,⟨⟨(R u1 Z825 1),Z5467,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,(R Z7072 u28 28),Z1788,Z1788⟩,Z2758,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4384,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),Z5498,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z1829 44),Z7139,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2839⟩,⟨⟨Z291,(R (R Z4799 u12 12) u76 76),Z291,Z291⟩,⟨Z1182,Z5642,Z1182,Z1182⟩,⟨(R u71 Z2021 71),(R Z7491 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z447,(R (R Z4888 u12 12) u76 76),Z447,Z447⟩,⟨(R u94 Z1474 94),Z5776,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2332,(R (R Z7768 u28 28) u116 116),Z2332,Z2332⟩,Z3428⟩,⟨⟨(R u7 Z707 7),Z5042,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z6867 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2596,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4508,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),Z5529,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z7251 u28 28),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,Z2862⟩,⟨⟨(R u71 Z318 71),(R (R Z4820 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5681,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u57 Z2089 57),(R Z7578 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3211⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4953,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1557,Z5821,Z1557,Z1557⟩,(R u107 Z2428 107),Z3501⟩,⟨⟨(R u71 Z746 71),Z5425,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,Z6923,Z1734,Z1734⟩,Z2652,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4579,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u86 86),Z5579,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1920,Z7326,Z1920,Z1920⟩,Z2888⟩,⟨⟨(R u7 Z336 7),(R (R Z4843 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1359,Z5701,Z1359,Z1359⟩,⟨Z2171,(R Z7643 u28 28),Z2171,Z2171⟩,Z3319⟩,⟨⟨Z623,Z4984,Z623,Z623⟩,⟨Z1585,Z5849,Z1585,Z1585⟩,Z2463,Z3611⟩,⟨⟨Z800,Z5448,Z800,Z800⟩,⟨Z1758,Z7010,Z1758,Z1758⟩,Z2678,Z4064⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4688,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),Z5612,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7405,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u1 Z389 1),(R (R Z4864 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,Z5741,Z1390,Z1390⟩,⟨(R (R u107 Z2240 107) u108 108),Z7720,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3382⟩,⟨⟨Z663,Z5015,Z663,Z663⟩,⟨Z1605,Z6725,Z1605,Z1605⟩,(R u121 Z2538 121),Z3690⟩,⟨⟨(R u65 Z847 65),Z5471,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,Z7087,Z1794,Z1794⟩,(R (R Z2767 u118 118) u125 125),Z4328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4341,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z5486,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1808 107),(R Z7097 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2826⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4727,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5625,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z7438,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4877 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,Z5751,Z1427,Z1427⟩,⟨(R u44 Z2259 44),(R (R Z7736 u28 28) u104 104),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3390⟩,⟨⟨Z679,Z5020,Z679,Z679⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6800,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2548 121),Z3725⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4411,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),Z5509,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1834,Z7162,Z1834,Z1834⟩,Z2849⟩,⟨⟨(R Z298 u86 86),(R (R Z4806 u12 12) u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1202,Z5661,Z1202,Z1202⟩,⟨Z2038,(R Z7525 u28 28),Z2038,Z2038⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z462 u12 12),(R (R Z4893 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1484,Z5781,Z1484,Z1484⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7835 u104 104) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3446⟩,⟨⟨(R u7 Z719 7),Z5047,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z6885,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4532,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5559,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1893,Z7282,Z1893,Z1893⟩,Z2868⟩,⟨⟨(R u71 Z325 71),(R (R Z4825 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z5689,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R Z7591 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u107 Z532 107),Z4960,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1564,Z5829,Z1564,Z1564⟩,(R u107 Z2434 107),Z3519⟩,⟨⟨Z761,Z5430,Z761,Z761⟩,⟨Z1743,(R Z6961 u28 28),Z1743,Z1743⟩,(R Z2662 u116 116),(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4628,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 Z1077 22),Z5592,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1925,(R Z7338 u104 104),Z1925,Z1925⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),(R (R Z4848 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1366 u28 28) u155 155),Z5706,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7661,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3351⟩,⟨⟨Z638,Z4992,Z638,Z638⟩,⟨Z1591,Z5856,Z1591,Z1591⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3637⟩,⟨⟨Z808,Z5454,Z808,Z808⟩,⟨Z1763,Z7047,Z1763,Z1763⟩,Z2719,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4347,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 (R u22 Z881 22) 26),Z5491,(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨(R u44 Z1820 44),(R Z7118 u28 28),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2830⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4741 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z5632,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),Z7455,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4881 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,Z5768,Z1459,Z1459⟩,⟨Z2295,(R Z7748 u28 28),Z2295,Z2295⟩,Z3417⟩,⟨⟨(R u94 Z686 94),Z5034,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1638,Z6833,Z1638,Z1638⟩,Z2560,Z3750⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4447,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5516,Z969,Z969⟩,⟨(R u44 Z1838 44),Z7196,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2854⟩,⟨⟨(R u7 Z306 7),(R (R Z4810 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1225 84),Z5666,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2046,Z7546,Z2046,Z2046⟩,Z3071⟩,⟨⟨(R Z488 u76 76),(R (R Z4897 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1499 u125 125),Z5786,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2403,Z3470⟩,⟨⟨(R u7 Z725 7),Z5052,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z6900,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2620,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4548,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5564,Z1023,Z1023⟩,⟨Z1900,Z7301,Z1900,Z1900⟩,Z2874⟩,⟨⟨(R u71 Z329 71),(R (R Z4833 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1282 u90 90),Z5694,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z599,Z4964,Z599,Z599⟩,⟨Z1574,Z5839,Z1574,Z1574⟩,(R u107 Z2440 107),Z3545⟩,⟨⟨(R Z780 u12 12),Z5437,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1750,Z6986,Z1750,Z1750⟩,Z2667,(R (R Z4029 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4644,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R (R u22 Z1098 22) u30 30) u54 54) u150 150),Z5597,(R (R (R (R u22 Z1098 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1098 22) u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z7360 u28 28) u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨⟨(R u71 Z361 71),(R (R Z4854 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,Z5713,Z1373,Z1373⟩,⟨(R u107 Z2232 107),Z7677,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3357⟩,⟨⟨Z647,Z4999,Z647,Z647⟩,⟨Z1597,Z5861,Z1597,Z1597⟩,(R u57 Z2509 57),Z3645⟩,⟨⟨(R u1 Z814 1),Z5461,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z7062,Z1771,Z1771⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4367,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z5495,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u44 Z1826 44),(R (R Z7132 u28 28) u104 104),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2834⟩,⟨⟨Z269,(R (R Z4748 u12 12) u76 76),Z269,Z269⟩,⟨(R u71 Z1171 71),Z5637,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z7476,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3031 57)⟩,⟨⟨Z436,(R (R Z4885 u12 12) u76 76),Z436,Z436⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5773,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7756 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3424⟩,⟨⟨(R u94 Z695 94),Z5039,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1649,Z6850,Z1649,Z1649⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4492,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),Z5525,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7228 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z2858⟩,⟨⟨(R u7 Z314 7),(R (R Z4814 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1232 u86 86),Z5670,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2055,Z7556,Z2055,Z2055⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4902 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5818,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,(R Z2423 u43 43),Z3475⟩,⟨⟨(R u71 Z740 71),Z5421,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,Z6919,Z1724,Z1724⟩,Z2630,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4568,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1060,Z5574,Z1060,Z1060⟩,⟨Z1911,Z7314,Z1911,Z1911⟩,Z2878⟩,⟨⟨(R u71 Z333 71),(R (R Z4837 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z5698,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u44 Z2140 44),(R Z7621 u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R Z3263 u125 125)⟩,⟨⟨Z615,Z4976,Z615,Z615⟩,⟨Z1581,Z5844,Z1581,Z1581⟩,Z2454,Z3608⟩,⟨⟨Z794,Z5444,Z794,Z794⟩,⟨Z1754,(R (R Z6999 u28 28) u116 116),Z1754,Z1754⟩,Z2672,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4660,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1129,Z5609,Z1129,Z1129⟩,⟨Z1957,(R Z7383 u104 104),Z1957,Z1957⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z4861 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,Z5738,Z1386,Z1386⟩,⟨(R (R u107 Z2237 107) u108 108),Z7699,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3375⟩,⟨⟨Z653,Z5008,Z653,Z653⟩,⟨Z1602,Z5868,Z1602,Z1602⟩,(R u57 Z2524 57),Z3661⟩,⟨⟨(R u1 Z827 1),Z5468,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1790 u43 43),Z7076,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2761,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4391,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),Z5499,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1830,Z7152,Z1830,Z1830⟩,Z2840⟩,⟨⟨(R Z294 u86 86),(R (R Z4800 u12 12) u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1184 22),Z5645,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u71 Z2022 71),Z7495,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u26 Z450 26),(R (R Z4889 u12 12) u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u94 Z1476 94),Z5777,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2334,(R Z7782 u104 104),Z2334,Z2334⟩,Z3430⟩,⟨⟨(R u7 Z710 7),Z5043,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z6869 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4510,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),Z5530,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,Z7259,Z1871,Z1871⟩,Z2863⟩,⟨⟨(R u71 Z320 71),(R (R Z4821 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5682,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u57 Z2091 57),Z7582,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3231⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4954,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1558,Z5823,Z1558,Z1558⟩,Z2430,Z3503⟩,⟨⟨(R u71 Z748 71),Z5426,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1738,Z6926,Z1738,Z1738⟩,Z2656,(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4584,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u86 86),Z5580,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1921,(R Z7333 u28 28),Z1921,Z1921⟩,Z2897⟩,⟨⟨(R u7 Z337 7),(R (R Z4844 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1362 u28 28) u155 155),Z5702,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7646 u28 28),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3321⟩,⟨⟨Z625,Z4985,Z625,Z625⟩,⟨Z1586,Z5852,Z1586,Z1586⟩,(R u44 Z2472 44),Z3613⟩,⟨⟨Z804,Z5449,Z804,Z804⟩,⟨Z1759,Z7016,Z1759,Z1759⟩,Z2680,Z4080⟩⟩,⟨⟨⟨Z194,Z4691,Z194,Z194⟩,⟨(R u7 Z1139 7),Z5613,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7413 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4865 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,Z5742,Z1391,Z1391⟩,⟨(R u107 Z2241 107),(R Z7721 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3384⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5016,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1606,Z6742,Z1606,Z1606⟩,(R u121 Z2541 121),Z3691⟩,⟨⟨(R u65 Z849 65),Z5472,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1796 107),Z7088,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R Z2769 u118 118) u125 125),Z4331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26367 ok26367)
