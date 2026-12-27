import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s37270 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 7453340366678639755276) (lf 57349)) (node (lf 12148056197) (lf 8412526029114077249560) (lf 12148056197) (lf 12148056197)) (node (lf 5570617411) (lf 9371864823832450269238) (lf 5570617411) (lf 5570617411)) (node (lf 7047258149) (lf 1103469878763061256) (lf 7047258149) (lf 7047258149))) (node (node (lf 106507) (lf 837753097467133963) (lf 6494001596149522546714) (lf 106507)) (node (lf 3288702989) (lf 8412679151501408124952) (lf 3288702989) (lf 3288702989)) (node (lf 58829979639883) (lf 981886980462428218) (lf 58829979639883) (lf 58829979639883)) (node (lf 1949872) (lf 1130494776270176282) (lf 1949872) (lf 1949872))) (node (node (lf 12147957909) (lf 963872583899070522) (lf 7453376411968333201450) (lf 12147957909)) (node (lf 12550824099) (lf 1008916279237279788) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 963886881912307796) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 134703463465030) (lf 2007261) (lf 2007261))) (node (node (lf 14832279693) (lf 1008923973335646294) (lf 14832279693) (lf 14832279693)) (node (lf 105015911276715) (lf 1144024268595511348) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853197) (lf 9371909876321398472788) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 7010483398720960593928) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335429) (lf 3391835) (lf 909808493555531796) (lf 1335429)) (node (lf 15503515811) (lf 7084387477402337886232) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565911115702276) (lf 981884781439172662) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131407143526599) (lf 137997836943368) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 13758734477) (lf 1143997876691730443) (lf 909828290133966874) (lf 13758734477)) (node (lf 4228243499) (lf 1026904285038542872) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 1026930679088971840) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 138001058627616) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 981890277923356683) (lf 104465953521726) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 8265096202707324796972) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376054855) (lf 1026940575230492762) (lf 6376054855) (lf 6376054855)) (node (lf 9445881521099197104318) (lf 1130512371275055172) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6375858207) (lf 119853881704459) (lf 6375858207) (lf 6375858207)) (node (lf 12685058221) (lf 8265123228703135580212) (lf 12685058221) (lf 12685058221)) (node (lf 69825364418591) (lf 1117009263874359380) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162407) (lf 5682263784414951669772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3391851) (lf 999887084514967574) (lf 4630618117)) (node (lf 828759099600830600) (lf 8412580072309605793816) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7822338331541218279556) (lf 8043645209526441345082) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 197920146923620) (lf 1130525561656688652) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 9731940489) (lf 864790088797028363) (lf 7305766425083811184672) (lf 9731940489)) (node (lf 35737416622125) (lf 6863008545114027376684) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 954868681233039424) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 1130514568150859812) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302635262088) (lf 126457259802635) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1107989974287311014) (lf 9371927868729675431980) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5839167513) (lf 1144050658216755320) (lf 5839167513) (lf 5839167513)) (node (lf 3260675) (lf 138004682096720) (lf 3260675) (lf 3260675))) (node (node (lf 1008911880453030032) (lf 1117018060974129252) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 140200686117039) (lf 7527109351664846848054) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621446862) (lf 1117010363385987158) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3375413) (lf 765688905285681164) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3424633) (lf 111063023042582) (lf 319495)) (node (lf 102816082665643) (lf 8043699234030272217112) (lf 102816082665643) (lf 102816082665643)) (node (lf 127008023044291) (lf 918836585679126586) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438291535) (lf 137999715434518) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013756563) (lf 109963377696822) (lf 891813892429758502) (lf 12013756563)) (node (lf 1581233) (lf 9150422824656682041388) (lf 1581233) (lf 1581233)) (node (lf 184723389923404) (lf 1008911876761583680) (lf 184723389923404) (lf 184723389923404)) (node (lf 2039929) (lf 1130534359494672422) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 112157300195339) (lf 14698373275) (lf 14698373275)) (node (lf 16711622837) (lf 900822192135553076) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224209946) (lf 8486511192379956658252) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260685) (lf 693629111150755848) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 7527046284777389129752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389105) (lf 9150449851752004452406) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 9371981940512506298464) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 7010510422517748121612) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548869) (lf 3211601) (lf 8781541968785162420236) (lf 548869)) (node (lf 125906229502117) (lf 9371756720948718764056) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 8412670160794827784246) (lf 13624713411) (lf 13624713411)) (node (lf 134155788370116) (lf 1130494775062216712) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1155085) (lf 109961364430872) (lf 8781397861293667696666) (lf 1155085)) (node (lf 103915460059301) (lf 9371909843336049639448) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291233317385855918090) (lf 9150593969139103825978) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 1130507970409906202) (lf 974947) (lf 974947))) (node (node (lf 117110136316053) (lf 1035930175722176523) (lf 8781559999676346351658) (lf 117110136316053)) (node (lf 169328347856932) (lf 1117002670294368300) (lf 169328347856932) (lf 169328347856932)) (node (lf 1744981) (lf 1035944475950366804) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 16443179088) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990895282853200012) (lf 1035945571099918422) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224227824150620029098) (lf 8265060178308352278580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843421) (lf 9371927890719907987540) (lf 1843421) (lf 1843421)) (node (lf 3162395) (lf 7453232278088559411208) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3211615) (lf 828750302298767380) (lf 1597575)) (node (lf 127005875364007) (lf 7896044216647034552344) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289283) (lf 9150593966940080570422) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 1130484879725854732) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647179) (lf 963864884028997643) (lf 909811792493494298) (lf 647179)) (node (lf 7449600047) (lf 9371981900930087698456) (lf 7449600047) (lf 7449600047)) (node (lf 5436448781) (lf 7822338327135587500096) (lf 5436448781) (lf 5436448781)) (node (lf 2056371) (lf 137999447359520) (lf 2056371) (lf 2056371))) (node (node (lf 13745439023113) (lf 105560230330375) (lf 122058139566174) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 9150539918246993887276) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 47834326425623) (lf 123158724952160) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249067201) (lf 1130514570432561222) (lf 17249067201) (lf 17249067201))) (node (node (lf 1297089471455674392) (lf 1026943867054456843) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 35738356244535) (lf 8412724202890844700724) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195735) (lf 981902373625217110) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309863) (lf 6272559594774731063308) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 855775192826560534) (lf 9463472261)) (node (lf 101166882275464) (lf 9371810764144247308312) (lf 101166882275464) (lf 101166882275464)) (node (lf 1630279) (lf 9150449853951027707962) (lf 1630279) (lf 1630279)) (node (lf 61030076801067) (lf 1130493676355878932) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 11879456905) (lf 954862086109429812) (lf 828753601907441700) (lf 11879456905)) (node (lf 167130062790702) (lf 7822239236948668891180) (lf 167130062790702) (lf 167130062790702)) (node (lf 6375989319) (lf 8265105220901695832128) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 1130534359360454692) (lf 7986798647) (lf 7986798647))) (node (node (lf 101165808427144) (lf 139651399606398) (lf 101165808427144) (lf 101165808427144)) (node (lf 101717107974297) (lf 9371954890327439704108) (lf 101717107974297) (lf 101717107974297)) (node (lf 8120967253) (lf 954875278302806092) (lf 8120967253) (lf 8120967253)) (node (lf 3449251) (lf 630578716099051528) (lf 3449251) (lf 3449251))) (node (node (lf 2886000675) (lf 1117019159478976523) (lf 2886000675) (lf 2886000675)) (node (lf 140200551833775) (lf 8264979114614571089974) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510338081) (lf 1026940568922259546) (lf 6510338081) (lf 6510338081)) (node (lf 3522869) (lf 6125012663782550487052) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3187075) (lf 891817184522125334) (lf 1630343)) (node (lf 102266259734699) (lf 918817893981454360) (lf 102266259734699) (lf 102266259734699)) (node (lf 8486466154191170060422) (lf 8043735281518988918842) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110621361574202983892762670) (lf 16443179030) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46732801122323) (lf 1026920779659116598) (lf 101166210678822) (lf 46732801122323)) (node (lf 3691421747) (lf 7822284272944942678060) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 9371972915721065496640) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 1130512369530224682) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805797005) (lf 963886877550231636) (lf 10805797005) (lf 10805797005)) (node (lf 136902151184537) (lf 7822284277342989189172) (lf 136902151184537) (lf 136902151184537)) (node (lf 121510733373595) (lf 9150611993433217990732) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 855758700152012808) (lf 3211535) (lf 3211535))) (node (node (lf 55528894275589) (lf 8264916047727113371672) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197744801) (lf 1008916279908368438) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913024067) (lf 9150621013826612281444) (lf 6913024067) (lf 6913024067)) (node (lf 3547567) (lf 7010528436916257636364) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 8781559983183671934988) (lf 286731)) (node (lf 1368103) (lf 7527091320773662916632) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 8043744286519220420662) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 138001058430984) (lf 1892455) (lf 1892455))) (node (node (lf 1207006484530044938) (lf 981868287690473479) (lf 7453250302382673575962) (lf 1207006484530044938)) (node (lf 846771849111306380) (lf 981868288764755992) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410282221763) (lf 9371972912422530613306) (lf 120410282221763) (lf 120410282221763)) (node (lf 1666396739890462770) (lf 137999044706330) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136283269) (lf 1116994970222805003) (lf 7453367408067613327408) (lf 117110136283269)) (node (lf 101716973625493) (lf 8265060173910305767468) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 981902379933450326) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884494345342271550) (lf 16845832296) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2214846487) (lf 1117010364392734806) (lf 2214846487) (lf 2214846487)) (node (lf 9224227823600260169882) (lf 8265096207105371308084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 9150593983432754987092) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 909828288926007304) (lf 3293467) (lf 3293467)))) (node (node (node (lf 873787397950718084) (lf 3490145) (lf 7453277320681902964756) (lf 873787397950718084)) (node (lf 11208532105) (lf 837753100688637976) (lf 11208532105) (lf 11208532105)) (node (lf 125907840344261) (lf 9371972910223507357750) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846502) (lf 1130494775330652172) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9961593105864873558022) (lf 1026915282100977708) (lf 7010510433512864399392) (lf 9961593105864873558022)) (node (lf 16040468655) (lf 6715425585324827770924) (lf 16040468655) (lf 16040468655)) (node (lf 112713499443340) (lf 8412634137495366893632) (lf 112713499443340) (lf 112713499443340)) (node (lf 9224480056518695862450) (lf 1130494776941264932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910025) (lf 112163608911948) (lf 1677910025) (lf 1677910025)) (node (lf 135802505339063) (lf 8412679162496524402732) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553951430) (lf 125357748207716) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105569) (lf 1130534361642156102) (lf 2105569) (lf 2105569))) (node (node (lf 12953329817) (lf 1117015861950873696) (lf 12953329817) (lf 12953329817)) (node (lf 34638576148511) (lf 1026919678201331764) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202833862871) (lf 1008923971389489238) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244331) (lf 7231790286609372577804) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 909820588183601174) (lf 10000375941)) (node (lf 58827026571307) (lf 1008916277895102488) (lf 58827026571307) (lf 58827026571307)) (node (lf 12027736546106338197510) (lf 1008916280176803898) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 876621) (lf 1130507970007253012) (lf 876621) (lf 876621))) (node (node (lf 1543675923) (lf 1026919677798285323) (lf 855785095276511268) (lf 1543675923)) (node (lf 1450159) (lf 819749697295401004) (lf 1450159) (lf 1450159)) (node (lf 14966972619) (lf 9371909865326282195008) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 138001058676774) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738740763) (lf 963882479503720524) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184567) (lf 1035922479409578028) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549291054145634328) (lf 8412679180088710447180) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3211529) (lf 8781280757807751200776) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 139647037456490) (lf 11476967587) (lf 11476967587)) (node (lf 1144019871287656622) (lf 900825490804703286) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025212065) (lf 9371981937213971415130) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522871) (lf 7010456379322219577356) (lf 3522871) (lf 3522871)))) (node (node (node (lf 145136138895364) (lf 3383707) (lf 999907975236206614) (lf 145136138895364)) (node (lf 26941055131685) (lf 8265096191712208519192) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514207752328) (lf 9371900854828492554298) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114718415) (lf 138002265882646) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 1116992772206690358) (lf 8191246172719034187814) (lf 83418980840614172431630340)) (node (lf 3959840787) (lf 8412580083304722071596) (lf 3959840787) (lf 3959840787)) (node (lf 6107619411) (lf 9372062987713613070400) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 1130534359763107882) (lf 2056411) (lf 2056411))) (node (node (lf 14832328853) (lf 116555346771975) (lf 14832328853) (lf 14832328853)) (node (lf 34638576050203) (lf 8412580087702768582708) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 1144026463994724428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 1071931485487022088) (lf 3326223) (lf 3326223))) (node (node (lf 12148056227) (lf 9150359763266782461976) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933595545760) (lf 1144024268729729078) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789603) (lf 9372063007504822370404) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 8191120057635816423436) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3539285) (lf 765693303332192276) (lf 548899)) (node (lf 10847144912192639614982) (lf 8412535036313332006936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8338874188302428700867) (lf 9150548930943806783542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1130514566271811592) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552868493) (lf 83569997447179) (lf 7453277323980437848090) (lf 112711552868493)) (node (lf 3288719399) (lf 1008889886529028120) (lf 3288719399) (lf 3288719399)) (node (lf 119860593524939) (lf 9372062984415078187066) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007251) (lf 1130493677161185312) (lf 2007251) (lf 2007251))) (node (node (lf 47832447000599) (lf 954868683179196480) (lf 8781560002974881234992) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 9150503889449974857772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 117661166813270) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773386943) (lf 138001460625470) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112411) (lf 1008926169741606919) (lf 4228112411) (lf 4228112411)) (node (lf 1548475) (lf 8265105214304626065460) (lf 1548475) (lf 1548475)) (node (lf 69825498701911) (lf 9150611997831264501844) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 909801896888844296) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 1071941381091704854) (lf 2483101701)) (node (lf 12416589989) (lf 7822284261949826400280) (lf 12416589989) (lf 12416589989)) (node (lf 125908377247941) (lf 900825491073138746) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 1130507969470382092) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 1116987273641295883) (lf 855785095008075808) (lf 1433735)) (node (lf 12819226791) (lf 8264952087519248678956) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 9371864829330008408128) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 138001058660388) (lf 2007221) (lf 2007221))) (node (node (lf 2214797321) (lf 123158725189728) (lf 2214797321) (lf 2214797321)) (node (lf 855785096552530086) (lf 9371909854331165917228) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 135254830145734) (lf 1117019164847833190) (lf 135254830145734) (lf 135254830145734)) (node (lf 3187075) (lf 138003608223824) (lf 3187075) (lf 3187075))) (node (node (lf 15101075617) (lf 1035953267681312868) (lf 15101075617) (lf 15101075617)) (node (lf 96114251527134608588390430) (lf 1144013269855191092) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699579599) (lf 1026938369899003990) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211569) (lf 8191020978444014092300) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3539315) (lf 909823886718533654) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1117002668952191000) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127007083520195) (lf 7822338323837052616762) (lf 127007083520195) (lf 127007083520195)) (node (lf 630829) (lf 137998642053140) (lf 630829) (lf 630829))) (node (node (lf 5570224147) (lf 1116991671687872523) (lf 828759099599880230) (lf 5570224147)) (node (lf 1450157) (lf 8043618180232095678508) (lf 1450157) (lf 1450157)) (node (lf 16040845519) (lf 981890278997311552) (lf 16040845519) (lf 16040845519)) (node (lf 17114783927) (lf 1130514568285077542) (lf 17114783927) (lf 17114783927))) (node (node (lf 10404369013426501148682) (lf 1026932871938015243) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12953526453) (lf 9372062976718496792620) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 981896876067078220) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 828743704423596040) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 6641602569237720039448) (lf 12013854883) (lf 12013854883)) (node (lf 175926223028272) (lf 8043645207327418089526) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564941984) (lf 8486529217773582450784) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506491) (lf 6272613637970259607564) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110511187435657) (lf 3539327) (lf 7453205266386399789082) (lf 110511187435657)) (node (lf 3020251173) (lf 9150539907251877609496) (lf 3020251173) (lf 3020251173)) (node (lf 1663051) (lf 9371909862027747311674) (lf 1663051) (lf 1663051)) (node (lf 1144045712428351662) (lf 16845176854) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12147925139) (lf 864793387331960843) (lf 855785095679164458) (lf 12147925139)) (node (lf 12148170899) (lf 9371810775139363586092) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 1026932878649098316) (lf 14698586323) (lf 14698586323)) (node (lf 2056381) (lf 1130514568956166192) (lf 2056381) (lf 2056381))) (node (node (lf 12684894357) (lf 1117009263874179083) (lf 12684894357) (lf 12684894357)) (node (lf 1414164371814563866) (lf 963880283500363828) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224362949183415074970) (lf 8412679184486756958292) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 7453178234893030866952) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436579) (lf 7527082313574408159256) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 8265060179407863906358) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1130484879457419272) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 8781442889593360089100) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 8781505939988143390732) (lf 90117)) (node (lf 15369412773) (lf 8486313005409049673752) (lf 15369412773) (lf 15369412773)) (node (lf 5570650179) (lf 7896161326730020814902) (lf 5570650179) (lf 5570650179)) (node (lf 57731139018789) (lf 1130491476527284232) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 221195) (lf 864774695634010119) (lf 828753601236353050) (lf 221195)) (node (lf 3020201997) (lf 8486466127796380549144) (lf 3020201997) (lf 3020201997)) (node (lf 58829979607107) (lf 9371927876426256826426) (lf 58829979607107) (lf 58829979607107)) (node (lf 17181819056) (lf 1130496975293464602) (lf 17181819056) (lf 17181819056))) (node (node (lf 14295441557) (lf 963872580610506763) (lf 909820588586516522) (lf 14295441557)) (node (lf 12550824083) (lf 1026930677746794540) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 981901280421822548) (lf 14430134419) (lf 14430134419)) (node (lf 1810621) (lf 138001998348358) (lf 1810621) (lf 1810621))) (node (node (lf 846764701211852940) (lf 1008923970718318603) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911276699) (lf 7822338320538517733428) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810651) (lf 8265123246295321624660) (lf 1810651) (lf 1810651)) (node (lf 3277079) (lf 7453205256490795139080) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597573) (lf 3440987) (lf 81370839957524) (lf 1597573)) (node (lf 12282355879) (lf 900822190256504856) (lf 12282355879) (lf 12282355879)) (node (lf 112713432342723) (lf 9371927874227233570870) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526567) (lf 1103512759717183496) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 918828891648401540) (lf 819749693805658123) (lf 101165405372442) (lf 918828891648401540)) (node (lf 7449468971) (lf 9150611964845915668504) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921869) (lf 109964048547904) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 1130507970812559392) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 1008911876090232839) (lf 1071961177267748926) (lf 84023517546408279781031942)) (node (lf 65424633159703) (lf 8412670155297269645356) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986733143) (lf 1144034165542338650) (lf 7986733143) (lf 7986733143)) (node (lf 17249067257) (lf 138001863278660) (lf 17249067257) (lf 17249067257))) (node (node (lf 1318945) (lf 1117012562409111563) (lf 1318945) (lf 1318945)) (node (lf 1548469) (lf 8412697181293080428596) (lf 1548469) (lf 1548469)) (node (lf 105784551419033653416149022) (lf 1144030862041235540) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 5903624713299868942348) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3441003) (lf 909817289648668694) (lf 2483200005)) (node (lf 101166882275492) (lf 8486367048604578218008) (lf 101166882275492) (lf 101166882275492)) (node (lf 8412634141899923931268) (lf 8265006138411358617658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960523) (lf 1130534357749841932) (lf 7449960523) (lf 7449960523))) (node (node (lf 10805715085) (lf 109963243479092) (lf 855771895499833376) (lf 10805715085)) (node (lf 1369129474381430828) (lf 7084369473998944649260) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5302214727) (lf 9150539929242110165056) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 1130525563267301412) (lf 8523800679) (lf 8523800679))) (node (node (lf 87971199090824) (lf 13422641159) (lf 87971199090824) (lf 87971199090824)) (node (lf 1107989974220161190) (lf 8412724198492798189612) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967255) (lf 7896161338824648720460) (lf 8120967255) (lf 8120967255)) (node (lf 3293443) (lf 138003608305758) (lf 3293443) (lf 3293443))) (node (node (lf 1335331) (lf 1117018059967332363) (lf 1335331) (lf 1335331)) (node (lf 105015911309487) (lf 7822257256844736544822) (lf 105015911309487) (lf 105015911309487)) (node (lf 1144036915530088654) (lf 8412724223781565628506) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3391797) (lf 792710503452557324) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3449251) (lf 122058139484182) (lf 581639)) (node (lf 102815948431523) (lf 8265060162915189489688) (lf 102815948431523) (lf 102815948431523)) (node (lf 127008023109831) (lf 9150503897146556252218) (lf 127008023109831) (lf 127008023109831)) (node (lf 13503516619794991923246) (lf 137999849668630) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161240211) (lf 918834388602028086) (lf 909828290939273254) (lf 14161240211)) (node (lf 1450129) (lf 9371783753541599313964) (lf 1450129) (lf 1450129)) (node (lf 1513262256791076940) (lf 9371954901322555981888) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 206716307161192) (lf 1130500274902138922) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120409073868947) (lf 1117004866834595916) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280857) (lf 7822257255745224917044) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558295504352788506) (lf 1008918473831350348) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 765686706262425608) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 106115691389089) (lf 918844287360794678) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 1117015860944126048) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 7453232280287582666764) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3244369) (lf 909804095912099852) (lf 155655)) (node (lf 125905692565637) (lf 6863008534118911098904) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161584323) (lf 954863183674900534) (lf 14161584323) (lf 14161584323)) (node (lf 134155788370084) (lf 1130496974085505032) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1206988890263601156) (lf 918817891967762443) (lf 6494019610548032061466) (lf 1206988890263601156)) (node (lf 95119232770189) (lf 8265123213309972791320) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385788735498) (lf 9371954898024021098554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 1130511268944838682) (lf 974931) (lf 974931))) (node (node (lf 12147925125) (lf 102263641948218) (lf 855785096081817648) (lf 12147925125)) (node (lf 169328347856916) (lf 1144024268058640428) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704933397) (lf 116561655185492) (lf 5704933397) (lf 5704933397)) (node (lf 1720444884563640414) (lf 16845832272) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 990895282450497676) (lf 1035945568885194763) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224227824150620029082) (lf 918833287144243252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 8412724220483030745172) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 8191102041038283653128) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3277151) (lf 828753600833699860) (lf 1335443)) (node (lf 8486322024707295297670) (lf 8043618169236979400728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311491) (lf 9371954895824997842998) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 137998104707084) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 981879282806915079) (lf 8781559990880253329434) (lf 385055)) (node (lf 11879702699) (lf 1116976278525526040) (lf 11879702699) (lf 11879702699)) (node (lf 121509793849541) (lf 7896125303430559924288) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 1130525562998865952) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 1116998269764829248) (lf 7453376422963449479230) (lf 1677910037)) (node (lf 105015777091763) (lf 9371900847131911159852) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641372183) (lf 1117015866312949856) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105593) (lf 134703462613062) (lf 2105593) (lf 2105593))) (node (node (lf 1297089473536073758) (lf 1035951066443415563) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 69823350956091) (lf 1008905279691817012) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195727) (lf 9371927891819419615318) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326247) (lf 6493920523659648335884) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 909818389160312854) (lf 10000343173)) (node (lf 101166882259080) (lf 918844285347528728) (lf 101166882259080) (lf 101166882259080)) (node (lf 47834057990211) (lf 954873084648259642) (lf 47834057990211) (lf 47834057990211)) (node (lf 61030076604459) (lf 1130496974890811412) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879587985) (lf 963869285364187188) (lf 7453232293481722200100) (lf 11879587985)) (node (lf 167130062790700) (lf 8043600165833586163756) (lf 167130062790700) (lf 167130062790700)) (node (lf 7449731143) (lf 8412679173491640680512) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 1130496976098770982) (lf 7986667575) (lf 7986667575))) (node (node (lf 828750302635262088) (lf 139651399532555) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136901614297269) (lf 1026915280154820652) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510256153) (lf 9150539935839179931724) (lf 6510256153) (lf 6510256153)) (node (lf 3547567) (lf 5682227753418909384712) (lf 3547567) (lf 3547567))) (node (node (lf 3422871587) (lf 1144040757645852683) (lf 3422871587) (lf 3422871587)) (node (lf 864796144299327662) (lf 8412553067204515938358) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332689952801) (lf 9150612001129799385178) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 6272586616372495335436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3219847) (lf 909831583300042774) (lf 1122313)) (node (lf 102266125508770) (lf 9150503878454858579992) (lf 102266125508770) (lf 102266125508770)) (node (lf 8486466157489704943750) (lf 8265096210403906191418) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17114718439) (lf 16845832214) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801155093) (lf 1026920777309929483) (lf 1071957877524906022) (lf 46732801155093)) (node (lf 3959857203) (lf 7896071249239915102252) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1035933474525855808) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437688) (lf 1130514568553513002) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14832378011) (lf 1008922873824018516) (lf 14832378011) (lf 14832378011)) (node (lf 16711622809) (lf 7896071253637961613364) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066955) (lf 9371972922318135263308) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 909801896485765128) (lf 3244303) (lf 3244303))) (node (node (lf 10773348923200854310916) (lf 8412490000317058220056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115288670369) (lf 1026930678417883190) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459523) (lf 9371981942711529554020) (lf 7181459523) (lf 7181459523)) (node (lf 3457347) (lf 7305676342096147333132) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 8781650055176219508748) (lf 548875)) (node (lf 56628540203047) (lf 7822239225953552613400) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235342531) (lf 8265105215404137693238) (lf 15235342531) (lf 15235342531)) (node (lf 57731273482279) (lf 1130507969201946632) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 9887797121270128132100) (lf 1008889888475185176) (lf 765696604417376282) (lf 9887797121270128132100)) (node (lf 846773498580074636) (lf 9371927857734559154200) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410416439491) (lf 9150620990736868098106) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023669) (lf 1130525562596212762) (lf 2023669) (lf 2023669))) (node (node (lf 7822230218758660702340) (lf 1144016568389681163) (lf 7453376415266868084784) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 8412634126500250615852) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 1008923977697722454) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304358953183) (lf 134706147819630) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 4228128799) (lf 1117010363385823243) (lf 4228128799) (lf 4228128799)) (node (lf 12953559227) (lf 8412670159695316156468) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034775) (lf 9371954912317672259668) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 7453340364479616499720) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 3514795) (lf 909808493958610964) (lf 1089541)) (node (lf 12416589991) (lf 9150422813661565763608) (lf 12416589991) (lf 12416589991)) (node (lf 125908377215173) (lf 1116992771199942710) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071983720075411622) (lf 1130496974353940492) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187975) (lf 1026915279751708683) (lf 7453232291282698944544) (lf 1187975)) (node (lf 11745452199) (lf 900818893063749676) (lf 11745452199) (lf 11745452199)) (node (lf 120960038027404) (lf 8486421113790339317824) (lf 120960038027404) (lf 120960038027404)) (node (lf 2040053) (lf 1130496975964553252) (lf 2040053) (lf 2040053))) (node (node (lf 18143619751945) (lf 116561655423060) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 8486466138791496826924) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060220809414) (lf 1117018065336205412) (lf 122060220809414) (lf 122060220809414)) (node (lf 2105537) (lf 138002265931850) (lf 2105537) (lf 2105537))) (node (node (lf 15100813465) (lf 1117015860944044043) (lf 15100813465) (lf 15100813465)) (node (lf 69823216705591) (lf 9150611980239078457396) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 9150593984532266614870) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260715) (lf 7305577262904345001996) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 93463857414166) (lf 11074117765)) (node (lf 32438613270563) (lf 1026930676404617240) (lf 32438613270563) (lf 32438613270563)) (node (lf 12027736550504854511622) (lf 1026930678686318650) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 876589) (lf 1130512368053829652) (lf 876589) (lf 876589))) (node (node (lf 1812111379) (lf 1035926877187244043) (lf 7453340379872779288612) (lf 1812111379)) (node (lf 12953460911) (lf 9371765739143089799212) (lf 12953460911) (lf 12953460911)) (node (lf 16040714443) (lf 8265123235300205346880) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 1130507971215212582) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738707987) (lf 981896874993221643) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639129) (lf 9150620983040286703660) (lf 12416639129) (lf 12416639129)) (node (lf 1549304248285167640) (lf 8486466156383682871372) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3227913) (lf 666607513118081032) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 139646433312779) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196298414) (lf 7527136373262611120182) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 141302345490593) (lf 1117012562409242714) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359035) (lf 7453178237092054122508) (lf 3359035) (lf 3359035)))) (node (node (node (lf 145137145552902) (lf 3408255) (lf 122052770775062) (lf 145137145552902)) (node (lf 26941055131661) (lf 8412670144302153367576) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514207752328) (lf 8043744288718243676218) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114718383) (lf 16844980246) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268876947) (lf 1116992771199516683) (lf 909818389563260966) (lf 10268876947)) (node (lf 12282405043) (lf 8486367059599694495788) (lf 12282405043) (lf 12282405043)) (node (lf 5839151171) (lf 954875284611039308) (lf 5839151171) (lf 5839151171)) (node (lf 2056379) (lf 138001058758704) (lf 2056379) (lf 2056379))) (node (node (lf 12684845197) (lf 116557293109332) (lf 12684845197) (lf 12684845197)) (node (lf 32439015923739) (lf 864790091615698996) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 9372062994310682837068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 6125012661583527231496) (lf 3178773) (lf 3178773))) (node (node (lf 15369281699) (lf 9371720692151699734552) (lf 15369281699) (lf 15369281699)) (node (lf 9445602264933595480224) (lf 7822338321638029361206) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 1117019159479009382) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 8781415867995595816972) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 792714901499068436) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 819738702179123224) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 9371909859828724056118) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 137997836746760) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11610988677) (lf 1116976279532273688) (lf 792718202181648410) (lf 11610988677)) (node (lf 4228259887) (lf 9150593950447406153752) (lf 4228259887) (lf 4228259887)) (node (lf 119860459299010) (lf 954873085050912832) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007219) (lf 1130494776672829472) (lf 2007219) (lf 2007219))) (node (node (lf 84022336846697872777953286) (lf 954868679756480523) (lf 909831590682116158) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 9371864818334892130348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 1117010368754810966) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445881521099734106334) (lf 1130525565012131902) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6375596059) (lf 1008926169741606923) (lf 6375596059) (lf 6375596059)) (node (lf 12953559221) (lf 8412679166894570913844) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701855) (lf 9371972926716181774420) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326241) (lf 8191264170624869285896) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630585349) (lf 3228009) (lf 101165807435798) (lf 4630585349)) (node (lf 11879620745) (lf 7896071238244798824472) (lf 11879620745) (lf 11879620745)) (node (lf 117111747289221) (lf 7527136375461634375738) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755045) (lf 1130512367516958732) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 1144008871808172043) (lf 909828290536620064) (lf 1695879)) (node (lf 16040452263) (lf 8412526040109193527340) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 7896161332227578953792) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 1130507971080994852) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 125357748158471) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 8265123224305089069100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 1144040762612105318) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 16442523728) (lf 3195139) (lf 3195139))) (node (node (lf 123705863905425) (lf 1035953265466703883) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691405495) (lf 9372062981116543303732) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708973774) (lf 9150611998930776129622) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244337) (lf 666609717644263436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 96764002959382) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1144024266716463128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118211393167559) (lf 8043699252721969889338) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 137999044263958) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 1144013269854748683) (lf 7453277330577507614758) (lf 10403094675)) (node (lf 106114751766673) (lf 8264979109117012951084) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412365) (lf 9371927879724791709760) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781975) (lf 134701315129382) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957989897410068490) (lf 1035940073541779532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288703129) (lf 8264961099116549947444) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232909840411) (lf 9150566957436944203852) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7453151213295266594824) (lf 3178765) (lf 3178765))) (node (node (lf 15235080355) (lf 6862963498122637312024) (lf 15235080355) (lf 15235080355)) (node (lf 175926223028256) (lf 8265006136212335362102) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564941984) (lf 1026943867457142880) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522875) (lf 7453205258689818394636) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13490069641) (lf 126452897726475) (lf 7453223280784909303834) (lf 13490069641)) (node (lf 3020251149) (lf 9371900836136794882072) (lf 3020251149) (lf 3020251149)) (node (lf 50033081294923) (lf 8265123232001670463546) (lf 50033081294923) (lf 50033081294923)) (node (lf 17248936113) (lf 138004682096662) (lf 17248936113) (lf 17248936113))) (node (node (lf 14295408787) (lf 109963646132282) (lf 909828291207708714) (lf 14295408787)) (node (lf 12550856883) (lf 918844286689706028) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 112163608674380) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 1130525564072607792) (lf 2105589) (lf 2105589))) (node (node (lf 12684894349) (lf 1144030862645379156) (lf 12684894349) (lf 12684894349)) (node (lf 1414162721943142426) (lf 1008916279774150708) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956382669815962) (lf 8486466160781729382484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326229) (lf 693629114774667272) (lf 3326229) (lf 3326229))) (node (node (lf 12148121765) (lf 7822230218754297856024) (lf 12148121765) (lf 12148121765)) (node (lf 4765294659) (lf 8412634131997808754742) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264549) (lf 134699301388296) (lf 57731139264549) (lf 57731139264549)) (node (lf 3293511) (lf 855785093665898508) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 7453376395475658784780) (lf 155653)) (node (lf 15369281669) (lf 810731502924365848) (lf 15369281669) (lf 15369281669)) (node (lf 97322144410151951708749891) (lf 8043735279319965663286) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13134550210374361710628) (lf 1130493675550572552) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 352267) (lf 864774700399067160) (lf 7453232287984164061210) (lf 352267)) (node (lf 97318390292645) (lf 963853890255241240) (lf 97318390292645) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 8412724206189379584058) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17181819056) (lf 1130500273828397082) (lf 17181819056) (lf 17181819056))) (node (node (lf 99516071190661) (lf 1008908580172857402) (lf 8191264189316566958122) (lf 99516071190661)) (node (lf 6863008549520194945170) (lf 1035937877001551916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569923) (lf 1008922878186094676) (lf 14698569923) (lf 14698569923)) (node (lf 1153058959936684220) (lf 134703731900490) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 990879889287708812) (lf 1026938371845161046) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105015911211163) (lf 7896125296833490157620) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 8412697198885266473044) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 8191075019440519381000) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3490139) (lf 1071938082556788756) (lf 1204359)) (node (lf 15503581351) (lf 7527109335172172431384) (lf 15503581351) (lf 15503581351)) (node (lf 117111478853827) (lf 8412724203990356328502) (lf 117111478853827) (lf 117111478853827)) (node (lf 127008828350631) (lf 1130534357481406472) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253963) (lf 837764092583575563) (lf 7453340374375221149722) (lf 253963)) (node (lf 4228243495) (lf 9371972893730832941080) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 1117002671636545600) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 1130512368859136032) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 1008911876090232843) (lf 999907981276201030) (lf 1253401)) (node (lf 11437512784544503578662) (lf 8486457131592242069548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054807) (lf 1026943873765376096) (lf 6376054807) (lf 6376054807)) (node (lf 2105599) (lf 1130525565414785092) (lf 2105599) (lf 2105599))) (node (node (lf 53330676293657) (lf 1144034161180262490) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548461) (lf 981883681927544884) (lf 1548461) (lf 1548461)) (node (lf 105785658228184424664121374) (lf 8265123247394833252438) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227943) (lf 6051198665889813790732) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 792724797103849494) (lf 4630683653)) (node (lf 96768164659336) (lf 864774698452910104) (lf 96768164659336) (lf 96768164659336)) (node (lf 8412670170696942895236) (lf 8412580091001303466042) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960491) (lf 137998641578004) (lf 7449960491) (lf 7449960491))) (node (node (lf 11879456909) (lf 918833289090400308) (lf 8191210140623480274976) (lf 11879456909)) (node (lf 167129056133164) (lf 900819992575393836) (lf 167129056133164) (lf 167129056133164)) (node (lf 6375989323) (lf 9371900858127027437632) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 134701181108260) (lf 8523800663) (lf 8523800663))) (node (node (lf 101165808427156) (lf 13422878826) (lf 101165808427156) (lf 101165808427156)) (node (lf 106115288719541) (lf 1008900881645305900) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272537) (lf 8265096220299510841420) (lf 6510272537) (lf 6510272537)) (node (lf 3318163) (lf 1130534363252768862) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 1144039658134208523) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866551) (lf 7896044233139708969014) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 1008926170412744794) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 909804095509020684) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122439) (lf 3473785) (lf 12348882966) (lf 1122439)) (node (lf 837765199746654370) (lf 8412634115505134338072) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7896134315035445444742) (lf 9371864826031473524794) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13503584176538449985582) (lf 138000118136854) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 945853788618653843) (lf 954863185621057590) (lf 101166210482214) (lf 945853788618653843)) (node (lf 12953460881) (lf 900825490133614636) (lf 12953460881) (lf 12953460881)) (node (lf 184724396580942) (lf 1026926275271098432) (lf 184724396580942) (lf 184724396580942)) (node (lf 140754200477940) (lf 138001058709546) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 119859250946194) (lf 1117004865827602443) (lf 119859250946194) (lf 119859250946194)) (node (lf 12953526425) (lf 837768493851426868) (lf 12953526425) (lf 12953526425)) (node (lf 12765570287405265141786) (lf 9150593979034708475980) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326221) (lf 792708304429301768) (lf 3326221) (lf 3326221))) (node (node (lf 55528894275619) (lf 7895981166252251250712) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197744825) (lf 954873084379824182) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181475939) (lf 1144037459111002208) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 8191102043237306908684) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548871) (lf 3260753) (lf 8191264172823892541452) (lf 548871)) (node (lf 125906229436549) (lf 7084369463003828371480) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235326147) (lf 9150539923744552026166) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 1130500272620437512) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1207006482449645572) (lf 954846692946640920) (lf 828755800259641370) (lf 1207006482449645572)) (node (lf 846773498580123812) (lf 8412697165899917639704) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 113813212455107) (lf 1026922976736215098) (lf 113813212455107) (lf 113813212455107)) (node (lf 811059) (lf 1130512368456482842) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 102261695397899) (lf 909828291610361904) (lf 14295408773)) (node (lf 169328347742228) (lf 7822338316140471222316) (lf 169328347742228) (lf 169328347742228)) (node (lf 5704818709) (lf 1117009269243183188) (lf 5704818709) (lf 5704818709)) (node (lf 1720444884563640382) (lf 138003608961118) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990895282853150860) (lf 117656804737110) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9224227824150619963546) (lf 9150503893848021368884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810645) (lf 8486511196778003169364) (lf 1810645) (lf 1810645)) (node (lf 3244315) (lf 7453250292487068925960) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3318163) (lf 7453232284685629177876) (lf 1597587)) (node (lf 11879637157) (lf 8264979098121896673304) (lf 11879637157) (lf 11879637157)) (node (lf 125908377182403) (lf 1026920777712959542) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 1130488178260787212) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 1008900883591462956) (lf 1071941381092147226) (lf 647199)) (node (lf 11879702695) (lf 1143997876692402200) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 8043699256020504772672) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 134700912672800) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 1144019867529101376) (lf 8191246185913173721150) (lf 18143619768329)) (node (lf 101717107957927) (lf 8043744281021662281772) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 1144037464077221984) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249018081) (lf 138001997496390) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625756967207516225560) (lf 123154362876000) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 69823350956087) (lf 9371954894725486215220) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 8412724221582542372950) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 828743704692031500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 999890383049900054) (lf 11074084997)) (node (lf 1400875) (lf 954873082366558232) (lf 1400875) (lf 1400875)) (node (lf 56630151012419) (lf 963880283903017018) (lf 56630151012419) (lf 56630151012419)) (node (lf 13355938164155175485482) (lf 1130500273425743892) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 792721505079361672) (lf 1008905281637974068) (lf 7453250307880231714852) (lf 792721505079361672)) (node (lf 11879702701) (lf 8412535047308448284716) (lf 11879702701) (lf 11879702701)) (node (lf 7449862223) (lf 963875880487796800) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 1130500274633703462) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 954875280248963148) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 9150611975841031946284) (lf 12953526455) (lf 12953526455)) (node (lf 8120868889) (lf 8043744298613848326220) (lf 8120868889) (lf 8120868889)) (node (lf 3383707) (lf 7453115184498247565320) (lf 3383707) (lf 3383707))) (node (node (lf 6644129827) (lf 136348502524010) (lf 6644129827) (lf 6644129827)) (node (lf 1144019871287689398) (lf 837769593363054646) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6510223393) (lf 9371972930014716657754) (lf 6510223393) (lf 6510223393)) (node (lf 3408183) (lf 6493947545257412608012) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188963496369373188) (lf 3416479) (lf 999903577189629974) (lf 1188963496369373188)) (node (lf 102266259726498) (lf 7896161310237346398232) (lf 102266259726498) (lf 102266259726498)) (node (lf 110514274869385) (lf 8412670162993851039802) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 138001460477974) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 1035927978913873974) (lf 7453340380972290916390) (lf 10182836929063844724740)) (node (lf 3959873587) (lf 8043645201829859950636) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 1116998268758081600) (lf 6107603027) (lf 6107603027)) (node (lf 140754200461496) (lf 138000118448170) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10403094669) (lf 1026937269984591883) (lf 10403094669) (lf 10403094669)) (node (lf 9150449853405433594008) (lf 8043645206227906461748) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122610245066907) (lf 9150621000632472748108) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 74772159578120) (lf 3260687) (lf 3260687))) (node (node (lf 10773348927598900822020) (lf 8486276976612030644248) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7121298999747529801888) (lf 109963377459254) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023779) (lf 1117018059967381604) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 7453250294686092181516) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 738671705165316116) (lf 286739)) (node (lf 10846928735012479320070) (lf 7896026202248525037592) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161633475) (lf 8412679167994082541622) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 1103490769484300296) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11611021453) (lf 1008889885857349643) (lf 8191120065332397817882) (lf 11611021453)) (node (lf 1433647) (lf 8412724187497681911832) (lf 1433647) (lf 1433647)) (node (lf 981897982156300482) (lf 1116994970223198266) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2056437) (lf 137999044902938) (lf 2056437) (lf 2056437))) (node (node (lf 30238247673875) (lf 109964048203783) (lf 909823887121399856) (lf 30238247673875)) (node (lf 9002857885867424759956) (lf 8486421102795223040044) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 1026938376207237206) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304358756543) (lf 1130512370872401982) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375612447) (lf 1144031962157006934) (lf 6375612447) (lf 6375612447)) (node (lf 12685107381) (lf 954862084163272756) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034767) (lf 8486529211176512684116) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211553) (lf 8191210127429340741640) (lf 3211553) (lf 3211553)))) (node (node (node (lf 872488965) (lf 3391845) (lf 765696601867108374) (lf 872488965)) (node (lf 11879637129) (lf 9371783742546483036184) (lf 11879637129) (lf 11879637129)) (node (lf 117111478853765) (lf 1144014369366818870) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108012517094375590) (lf 1130500272888872972) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433745) (lf 1035922479140667403) (lf 7453250305681208459296) (lf 1433745)) (node (lf 12819226795) (lf 7527082324569524437036) (lf 12819226795) (lf 12819226795)) (node (lf 990904631520952460) (lf 918839884214009920) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 1130500274499485732) (lf 2007269) (lf 2007269))) (node (node (lf 2214797333) (lf 117661167050838) (lf 2214797333) (lf 2214797333)) (node (lf 105015642841255) (lf 963864885371519020) (lf 105015642841255) (lf 105015642841255)) (node (lf 135254830145746) (lf 1144039663100477540) (lf 135254830145746) (lf 135254830145746)) (node (lf 17248821441) (lf 1130525565817438282) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329809) (lf 1144037459715145824) (lf 12953329809) (lf 12953329809)) (node (lf 69823216705583) (lf 9371972909123995729972) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612375) (lf 9371954913417183887446) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309867) (lf 7453151215494289850380) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 1071950177184858134) (lf 13221601413)) (node (lf 58827831877675) (lf 1035937875659374616) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217821735768159698950) (lf 109963645894714) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827469) (lf 1103492969312894996) (lf 827469) (lf 827469))) (node (node (lf 5570207763) (lf 98965107064884) (lf 828755801064947750) (lf 5570207763)) (node (lf 12953460909) (lf 7084387488397454164012) (lf 12953460909) (lf 12953460909)) (node (lf 14966972615) (lf 8412697187890150195264) (lf 14966972615) (lf 14966972615)) (node (lf 17114783975) (lf 1130512369261789222) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404224882845061103626) (lf 1008918473160097803) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711622839) (lf 1116987273641803820) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248956272664) (lf 963882477557563468) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3260681) (lf 5682263782215928414216) (lf 3260681) (lf 3260681))) (node (node (lf 15235063971) (lf 1144050653854679160) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 1144034160576118874) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391803) (lf 8191048000041778364428) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9731907717) (lf 3441023) (lf 6272613645666841002010) (lf 9731907717)) (node (lf 3288703019) (lf 8486457120597125791768) (lf 3288703019) (lf 3288703019)) (node (lf 13490503816) (lf 8265105217603160948794) (lf 13490503816) (lf 13490503816)) (node (lf 140203773452495) (lf 138003608223766) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 99516071190675) (lf 1144014369970962486) (lf 8781559997477323096102) (lf 99516071190675)) (node (lf 12550840499) (lf 864785693569187884) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 963882483865796684) (lf 6107586627) (lf 6107586627)) (node (lf 2105595) (lf 1130507971886301232) (lf 2105595) (lf 2105595))) (node (node (lf 14832328845) (lf 116555346771979) (lf 14832328845) (lf 14832328845)) (node (lf 1414164371814629418) (lf 918844287226576948) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675162) (lf 8043744303011894837332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 6272586614173472079880) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499043) (lf 7084360455804573614104) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933327044768) (lf 7896125297933001785398) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 1144050653250650218) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 7453277316283856453644) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 101165002047508) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 9150404799263056248856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953868503918561476612) (lf 8265123229802647207990) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214782563847118798918) (lf 1130525561388253192) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13758472325) (lf 1116976278524854283) (lf 8781442897289941483546) (lf 13758472325)) (node (lf 7449485359) (lf 9371954879332323426328) (lf 7449485359) (lf 7449485359)) (node (lf 119860593516738) (lf 963880284305670208) (lf 119860593516738) (lf 119860593516738)) (node (lf 2056439) (lf 1130496975696117792) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 963875882433953856) (lf 104465953325118) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1144031966519083094) (lf 1761367) (lf 1761367)) (node (lf 9445881521099734106302) (lf 138001460822078) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 4228112407) (lf 1026940568519524363) (lf 4228112407) (lf 4228112407)) (node (lf 12953559213) (lf 963869283418030132) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451415) (lf 1035944469642133588) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195173) (lf 8781559980984648679432) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 855771894291628054) (lf 1409392645)) (node (lf 12416491657) (lf 8043645190834743672856) (lf 12416491657) (lf 12416491657)) (node (lf 125907840311429) (lf 7822284280641524072506) (lf 125907840311429) (lf 125907840311429)) (node (lf 197919140266084) (lf 1130514566540247052) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1695919) (lf 819754091852234763) (lf 101165808025632) (lf 1695919)) (node (lf 16040583343) (lf 810742498040643628) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 8265096213702441074752) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 1103490771363348516) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715631349909) (lf 125357748445284) (lf 101715631349909) (lf 101715631349909)) (node (lf 1107989974287311026) (lf 981879283881033772) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6510272597) (lf 136352864600170) (lf 6510272597) (lf 6510272597)) (node (lf 3227907) (lf 16845176912) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454617) (lf 125351439925259) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200686117051) (lf 7084387493895012302902) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144037465621479638) (lf 9371972927815693402198) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3309873) (lf 8781316788803793485836) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3375481) (lf 1071953475719790614) (lf 73735)) (node (lf 90068884532267570048622602) (lf 7822338305145354944536) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 127007486189767) (lf 8265060181606887161914) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826438324327) (lf 134700912082966) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 837769590141796363) (lf 855785095410728998) (lf 12013707411)) (node (lf 12953460909) (lf 8412553061706957799468) (lf 12953460909) (lf 12953460909)) (node (lf 1513262256791076940) (lf 8412724209487914467392) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16577781943) (lf 137999850012710) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 1035940071326973963) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184565) (lf 819754095341912116) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224275530) (lf 9371927886321861476428) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 666607517010395144) (lf 3195149) (lf 3195149))) (node (node (lf 12013887651) (lf 7084324427007554584600) (lf 12013887651) (lf 12013887651)) (node (lf 175926222913568) (lf 8412580088802280210486) (lf 175926222913568) (lf 175926222913568)) (node (lf 140752589668512) (lf 9150612004428334268512) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309887) (lf 7453223273088327909388) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13490135177) (lf 810731504870522904) (lf 8781388854094412939290) (lf 13490135177)) (node (lf 26941055082509) (lf 8043744270026546003992) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979623499) (lf 8412697184591615311930) (lf 58829979623499) (lf 58829979623499)) (node (lf 2097390) (lf 1130491477735243802) (lf 2097390) (lf 2097390))) (node (node (lf 117110136283283) (lf 918836583665713163) (lf 7453340383171314171946) (lf 117110136283283)) (node (lf 12282388643) (lf 954873083708735532) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 1117004871196672076) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 134702926594110) (lf 2105565) (lf 2105565))) (node (node (lf 14832377997) (lf 1144030862041055243) (lf 14832377997) (lf 14832377997)) (node (lf 105016045559987) (lf 1026930678283665460) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305051) (lf 963886875604074580) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 8781343808202534502408) (lf 3162391) (lf 3162391))) (node (node (lf 11611185285) (lf 7896017195049270280216) (lf 11611185285) (lf 11611185285)) (node (lf 5033730115) (lf 918834386655871030) (lf 5033730115) (lf 5033730115)) (node (lf 6778806309) (lf 137997836271624) (lf 6778806309) (lf 6778806309)) (node (lf 3342663) (lf 909828289194442764) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 8191246158425383026700) (lf 286725)) (node (lf 99517413499013) (lf 9150395792063801491480) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277955) (lf 8265096208204882935862) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 1103473177297993736) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 614411) (lf 864774695634010123) (lf 747682205907861530) (lf 614411)) (node (lf 97318390292621) (lf 9150548914451132366872) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291179273090748661770) (lf 1008908578226700346) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2097328) (lf 138001058578458) (lf 2097328) (lf 2097328))) (node (node (lf 117108257235077) (lf 1026922976333217803) (lf 909820590197129258) (lf 117108257235077)) (node (lf 1482805) (lf 109962706370604) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 1026937276695609428) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 138002266783818) (lf 2089087) (lf 2089087))) (node (node (lf 990895282853200020) (lf 1026938369496236043) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 102816351084699) (lf 8043699249423435006004) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 981901274113589332) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 828753600028393480) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3539291) (lf 7453178241490100633620) (lf 1335431)) (node (lf 15503646887) (lf 7822257240352062128152) (lf 15503646887) (lf 15503646887)) (node (lf 125907571876035) (lf 1008906379203444790) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941383) (lf 1103463281961631756) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385035) (lf 109962706608172) (lf 8191210137324945391642) (lf 385035)) (node (lf 7449468967) (lf 9150620972045170425880) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 1144024269400817728) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 1130514567882424352) (lf 2056403) (lf 2056403))) (node (node (lf 18143619768341) (lf 1035933474257109003) (lf 1071965575314260038) (lf 18143619768341)) (node (lf 11437512784544503578646) (lf 954857686116761644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839052823) (lf 1035951073020133472) (lf 5839052823) (lf 5839052823)) (node (lf 17249067233) (lf 1130534361507938372) (lf 17249067233) (lf 17249067233))) (node (node (lf 1297071879269629976) (lf 1144034160575987723) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1564735) (lf 9371927873127721943092) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 8412697199984778100822) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3244399) (lf 101166210138134) (lf 4630814725)) (node (lf 101166211170440) (lf 9150449835259330035736) (lf 101166211170440) (lf 101166211170440)) (node (lf 8412670172895966150788) (lf 864793390150582330) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181262891) (lf 1130491477332590612) (lf 7181262891) (lf 7181262891))) (node (node (lf 10805715081) (lf 918833285130780683) (lf 855771897110446112) (lf 10805715081)) (node (lf 1369129474381430828) (lf 7527091331768779194412) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449731147) (lf 8043744292016778559552) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 1103512761596231716) (lf 8523800631) (lf 8523800631))) (node (node (lf 101165338624136) (lf 136352864723064) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416639157) (lf 9150593961442522431532) (lf 12416639157) (lf 12416639157)) (node (lf 8120885273) (lf 8412670172889455689804) (lf 8120885273) (lf 8120885273)) (node (lf 3350935) (lf 5460866824533992112136) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 126450951569419) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866543) (lf 8043618185729653817398) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338129) (lf 9371954915616207143002) (lf 6510338129) (lf 6510338129)) (node (lf 3506485) (lf 1071933684510277644) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1368199) (lf 3539321) (lf 130854232637462) (lf 1368199)) (node (lf 95669055742114) (lf 8486421091800106762264) (lf 95669055742114) (lf 95669055742114)) (node (lf 8486430125394151096454) (lf 7896161328929044070458) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503584176538181550126) (lf 138000520839190) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1220629) (lf 963870384875814966) (lf 999900283486847014) (lf 1220629)) (node (lf 1466419) (lf 7527136367765052981292) (lf 1466419) (lf 1466419)) (node (lf 184724396580940) (lf 9150611986836148224064) (lf 184724396580940) (lf 184724396580940)) (node (lf 1153058410315284664) (lf 1130507971483648042) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805797013) (lf 1144026463994478603) (lf 10805797013) (lf 10805797013)) (node (lf 16711688377) (lf 900825490670485556) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350219) (lf 1026932872340865100) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 101164196741128) (lf 3162383) (lf 3162383))) (node (node (lf 55528894341157) (lf 8043555118842196099096) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691323553) (lf 963880283634581558) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 9372063005305799114848) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 828755799320117260) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3293521) (lf 909804097522712588) (lf 155659)) (node (lf 8412526040113556504708) (lf 900819991233216536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 9371900852629469298742) (lf 13624729795) (lf 13624729795)) (node (lf 134155788124324) (lf 134702523547656) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 9887797121270128132100) (lf 963853892201398296) (lf 7305676349792728727578) (lf 9887797121270128132100)) (node (lf 846773498580123788) (lf 8486484142194890063896) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410416455883) (lf 9150611983537613340730) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 1130514567479771162) (lf 679987) (lf 679987))) (node (node (lf 14295670933) (lf 1116994971229945914) (lf 7453340386469849055280) (lf 14295670933)) (node (lf 99517816152213) (lf 8043699245025388494892) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 1144030867007455316) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563509310) (lf 16443179112) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846491) (lf 117654858416139) (lf 2214846491) (lf 2214846491)) (node (lf 9224218816401005428890) (lf 7896161325630509187124) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810637) (lf 1008922871877861460) (lf 1810637) (lf 1810637)) (node (lf 3277083) (lf 7453277314084833198088) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3342687) (lf 7453250299084138692628) (lf 1597603)) (node (lf 12416508069) (lf 8412553050711841521688) (lf 12416508069) (lf 12416508069)) (node (lf 117111747322053) (lf 9150611981338590085174) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846534) (lf 1130493675819008012) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647215) (lf 1008900880973791243) (lf 828753601639006240) (lf 647215)) (node (lf 12819243183) (lf 9372062965723380514840) (lf 12819243183) (lf 12819243183)) (node (lf 120960038027460) (lf 8265060184905422045248) (lf 120960038027460) (lf 120960038027460)) (node (lf 1728691) (lf 1103473179177041956) (lf 1728691) (lf 1728691))) (node (node (lf 2214797335) (lf 1144019866924613643) (lf 999903577189777470) (lf 2214797335)) (node (lf 105015777091751) (lf 8265105209906579554348) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 1035953272043389028) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249018049) (lf 1130525565549002822) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805780625) (lf 123152416636939) (lf 10805780625) (lf 10805780625)) (node (lf 69823350956063) (lf 8486529193584326639668) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025162959) (lf 8486511197877514797142) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195179) (lf 7010429357724455305228) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 792726996127137814) (lf 13221568645)) (node (lf 32438747504683) (lf 963880281621315608) (lf 32438747504683) (lf 32438747504683)) (node (lf 12027664488512300269574) (lf 981894682412531770) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 876645) (lf 138001058529300) (lf 876645) (lf 876645))) (node (node (lf 1204243) (lf 1026919680147488820) (lf 7453277329477995986980) (lf 1204243)) (node (lf 12953460911) (lf 8486322023603420708908) (lf 12953460911) (lf 12953460911)) (node (lf 13893198023) (lf 9150548936441364922432) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 134702523793446) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029859659795) (lf 954875276826345483) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115288719513) (lf 9371972904725949218860) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120967193) (lf 8265105227498765598796) (lf 8120967193) (lf 8120967193)) (node (lf 3178761) (lf 630578719991365640) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 136347495776267) (lf 11208532131) (lf 11208532131)) (node (lf 1144019871287689390) (lf 9150422830154240180278) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1585320401457250336) (lf 1035947768177016922) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 828747003226963980) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188963496369373188) (lf 3359103) (lf 104460584468502) (lf 1188963496369373188)) (node (lf 1417261) (lf 8043735262827291246616) (lf 1417261) (lf 1417261)) (node (lf 13490503876) (lf 954865382698156090) (lf 13490503876) (lf 13490503876)) (node (lf 16040911023) (lf 138001997414422) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981044251920580612) (lf 1035927976698888203) (lf 8191210143922015158310) (lf 10182981044251920580612)) (node (lf 3959840803) (lf 8265006130714777223212) (lf 3959840803) (lf 3959840803)) (node (lf 5704933443) (lf 1144019866924957760) (lf 5704933443) (lf 5704933443)) (node (lf 2089211) (lf 1130525563669954602) (lf 2089211) (lf 2089211))) (node (node (lf 12684845205) (lf 1035944469373550603) (lf 12684845205) (lf 12684845205)) (node (lf 1531963) (lf 8265006135112823734324) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1117004865827848268) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 999873890375352328) (lf 3293455) (lf 3293455))) (node (node (lf 11611185315) (lf 774702705905336344) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933595545776) (lf 1117002670965456950) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 1144039658134257764) (lf 15369789635) (lf 15369789635)) (node (lf 3260741) (lf 765688907835981836) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 747678904554274836) (lf 548883)) (node (lf 10847144907794593103878) (lf 8264961083723387158552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235375299) (lf 963870382929657910) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1130512367248523272) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 13758505101) (lf 1035911484024225803) (lf 8781415875692177211418) (lf 13758505101)) (node (lf 3288719403) (lf 8486511163792654336024) (lf 3288719403) (lf 3288719403)) (node (lf 113263389532354) (lf 1144016568390074426) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007267) (lf 1130534358689366042) (lf 2007267) (lf 2007267))) (node (node (lf 30238650343447) (lf 109964048785472) (lf 909823888732012592) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 918828889097732140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 1035945575461994582) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310257855) (lf 1130514569895690302) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2080595991) (lf 1144031961552699403) (lf 2080595991) (lf 2080595991)) (node (lf 12685107373) (lf 8043744285419708792884) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 1026937270387376212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 8191246156226359771144) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409359877) (lf 3424615) (lf 909811792090447894) (lf 1409359877)) (node (lf 12416508041) (lf 900825488791437336) (lf 12416508041) (lf 12416508041)) (node (lf 125907571875973) (lf 9372062982216054931510) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720617126) (lf 138001058463756) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695889) (lf 94565113888779) (lf 7453277327278972731424) (lf 1695889)) (node (lf 16040452267) (lf 8043591158634331406380) (lf 16040452267) (lf 16040452267)) (node (lf 120960037978252) (lf 9150503900445091135552) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007253) (lf 134702523777060) (lf 2007253) (lf 2007253))) (node (node (lf 1677893641) (lf 123158724870151) (lf 1677893641) (lf 1677893641)) (node (lf 135802505322663) (lf 9150548925446248644652) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254360342726) (lf 126457259835494) (lf 135254360342726) (lf 135254360342726)) (node (lf 3162371) (lf 1130534361910591562) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 1144037459110920203) (lf 15100813457) (lf 15100813457)) (node (lf 69823216672815) (lf 1116991671688314932) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612367) (lf 8486529212276024311894) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178801) (lf 666609716033650700) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3473779) (lf 101166881308694) (lf 11074183301)) (node (lf 58827831894059) (lf 109961364193304) (lf 58827831894059) (lf 58827831894059)) (node (lf 118210990497987) (lf 1144024268998164538) (lf 118210990497987) (lf 118210990497987)) (node (lf 827437) (lf 1130514567077117972) (lf 827437) (lf 827437))) (node (node (lf 1812127763) (lf 1116991672695062580) (lf 7453250308979743342630) (lf 1812127763)) (node (lf 11879686289) (lf 7822257251347178405932) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 8486484164185122619456) (lf 16040714439) (lf 16040714439)) (node (lf 17114783959) (lf 1103492970520854566) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404368998033136959498) (lf 1026932874287022156) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136901614297241) (lf 1144008871808679980) (lf 136901614297241) (lf 136901614297241)) (node (lf 1549304248956256280) (lf 8412697194487219961932) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 3293449) (lf 6272559592575707807752) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 1144050653250650123) (lf 11476983971) (lf 11476983971)) (node (lf 35738356162593) (lf 7896071254737473241142) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095008) (lf 9372063002007264231514) (lf 123709958095008) (lf 123709958095008)) (node (lf 3440955) (lf 8781343810401557757964) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10268844169) (lf 3506559) (lf 7010483408616565243930) (lf 10268844169)) (node (lf 24741897609229) (lf 954846691000483864) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490487432) (lf 8412679170193105797178) (lf 13490487432) (lf 13490487432)) (node (lf 140203773452463) (lf 16442523670) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235091) (lf 1144014369366392843) (lf 7453277332776530870314) (lf 117108257235091)) (node (lf 12148170915) (lf 9150449846254446313516) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 1008918480139583564) (lf 14430150867) (lf 14430150867)) (node (lf 2056413) (lf 1130512369932877872) (lf 2056413) (lf 2056413))) (node (node (lf 10805747853) (lf 1117009264881107028) (lf 10805747853) (lf 10805747853)) (node (lf 1414164371814629402) (lf 954873084245606452) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029609626) (lf 8265105231896812109908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227925) (lf 6493947543058389352456) (lf 3227925) (lf 3227925))) (node (node (lf 125905692565667) (lf 900818891721572376) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602263833815416992) (lf 8043699250522946633782) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1035953273856082082) (lf 1130480481410842632) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 792710505600253964) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 882786895388655636) (lf 1204357)) (node (lf 12282290339) (lf 9371765728147973521432) (lf 12282290339) (lf 12282290339)) (node (lf 11953940561512599404548) (lf 8412697182392592056374) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214755541699262988326) (lf 134699302060040) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112711552835717) (lf 1143997877296545816) (lf 855785094605422618) (lf 112711552835717)) (node (lf 3154468903) (lf 8486529178191163850776) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 1008916280579457088) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 134702523744288) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 963875879145439243) (lf 999903583229689918) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 8043735273822407524396) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151127) (lf 1008926176720978010) (lf 5839151127) (lf 5839151127)) (node (lf 9445881521099733975230) (lf 1130534361105285182) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6375596055) (lf 1035947767908483083) (lf 6375596055) (lf 6375596055)) (node (lf 1581245) (lf 9371909858729212428340) (lf 1581245) (lf 1581245)) (node (lf 69825364418639) (lf 9371981933915436531796) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 666609712141336588) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 909815090625380374) (lf 2483134469)) (node (lf 12416589961) (lf 8265006119719660945432) (lf 12416589961) (lf 12416589961)) (node (lf 125908377182341) (lf 7896071256936496496698) (lf 125908377182341) (lf 125908377182341)) (node (lf 197920146923622) (lf 137998105182220) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 113261375783046) (lf 837768490630152203) (lf 1071957877122252832) (lf 113261375783046)) (node (lf 1450033) (lf 9150395803058917769260) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 8412670166292385923136) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 1130512369127571492) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349897) (lf 126457260073062) (lf 101715631349897) (lf 101715631349897)) (node (lf 1107986675685277862) (lf 9150566939844758159404) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8120885333) (lf 139651399532650) (lf 8120885333) (lf 8120885333)) (node (lf 3252619) (lf 134706147213392) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454609) (lf 1117018059967332359) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691372719) (lf 900822192269770806) (lf 106115691372719) (lf 106115691372719)) (node (lf 1144037465621479630) (lf 1035945569153761366) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326257) (lf 747674506507763724) (lf 3326257) (lf 3326257)))) (node (node (node (lf 188423) (lf 3408249) (lf 104465953177622) (lf 188423)) (node (lf 90068884532267569981440010) (lf 7896125281440327368728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127008023060679) (lf 8412634134196832010298) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438324303) (lf 137999446966294) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 864791188308672523) (lf 882806693175001126) (lf 14161191059)) (node (lf 11879686289) (lf 837764095804915756) (lf 11879686289) (lf 11879686289)) (node (lf 1513262256791076940) (lf 8486511185782886891584) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16577650871) (lf 1130525563401519142) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 112157300195335) (lf 14698111123) (lf 14698111123)) (node (lf 12416622745) (lf 7084387492795500675124) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224275482) (lf 8412724216084984234060) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 8781316786604770230280) (lf 3244301) (lf 3244301))) (node (node (lf 15235113123) (lf 900814493674995736) (lf 15235113123) (lf 15235113123)) (node (lf 106115691421857) (lf 864791191127326774) (lf 106115691421857) (lf 106115691421857)) (node (lf 140752589652128) (lf 9371972933313251541088) (lf 140752589652128) (lf 140752589652128)) (node (lf 3350935) (lf 828753600296828940) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379382255801213173892) (lf 819738704125280280) (lf 6272640667264605274138) (lf 7379382255801213173892)) (node (lf 3288703013) (lf 8265105198911463276568) (lf 3288703013) (lf 3288703013)) (node (lf 58829174300739) (lf 8486484160886587736122) (lf 58829174300739) (lf 58829174300739)) (node (lf 17181819056) (lf 1130493676758532122) (lf 17181819056) (lf 17181819056))) (node (node (lf 10268876933) (lf 954865384644313146) (lf 7453367404769078444074) (lf 10268876933)) (node (lf 12282388627) (lf 963880282963492908) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 1144026468960944204) (lf 14698602707) (lf 14698602707)) (node (lf 2105533) (lf 138001461477438) (lf 2105533) (lf 2105533))) (node (node (lf 12684796045) (lf 981902375571374166) (lf 12684796045) (lf 12684796045)) (node (lf 105016045559979) (lf 1117002670831239220) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853205) (lf 9150548947436481200212) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 828750301493461000) (lf 3211543) (lf 3211543))) (node (node (lf 15369347237) (lf 8264952076524132401176) (lf 15369347237) (lf 15369347237)) (node (lf 5033746499) (lf 9150503894947532996662) (lf 5033746499) (lf 5033746499)) (node (lf 7047258181) (lf 1130488177992351752) (lf 7047258181) (lf 7047258181)) (node (lf 3162443) (lf 7305766414088694906892) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p37270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bc617683b306ed4bbe09681291c8e05a4714486f90e221bc8fb52ed8eea21ac3a852eb9d06192c7475153a2a637fa974c6f50d0d4b9e31a8678a5cb0afc12452e389b216fa970c2bf24ca481490452df87fe006a96ec0db241d392672481271cc14b0637786f325814b6e15f9264a58b0bac96252b5a56a396c0c78e5e8cc301843b687a70162198410e524d84b602c492687aea5a321a43d652ada5a24ab471952d9825a01b296bc6f11dd6463c774525f856a1bcc134826d04de070c92f52d5816249e491152d390b61e92968c27d04e63aca967c797259b216c3a952ab80c24aaa965c12d034d4b2637884c709963b648c78ed4a58f017c058927b02451ce639c87b705914b1618491cd06ed4b0e43887d2a5830f3c95fc34d07a54af6378918f1e594aee13a825aa57347cc37152b7807a022c93fd27f0eb94ad60c881971cf94ace13892b184b64abe3d7927fa4fe0b12956c2711c5d460e0259182a55700dc03652a9a3ea1b8a953ced90c363ca2952c86b0eb91d363a6886f0e1d4a8e042806103924a2c3d1c25b0f464a8643587aea4f349e43d2529f83720fda94ec06125154a6e3b388690eb549ce02a80a28e8f1ff405887470ee11d163d087a90e721d143a787fb24e54a663b580b08e7f02c43b3876b0e721cfc3a787f724e749cc0385297816211443b5929590b61fda949c28b04d14a463de82c4a51f01840318ed4a51b13442e1528b8392085a944c3ff0a561152943c02b04d94a1605887670e721edc1625283a31e3cba940c06d000a046a93fc86b0f7149de93b80b0a4fb216c3c0527b8f0249e642d876aa4ef1db48be811a8f7b1d143de5275832e066c73a527380121142938c083010a3a0a937ceb904e23b92936c8690ef949ae02f8039025a49a6036921f8162487c3a7526790921e3a932c6f50cfd498e9298792a4c31bcc37783e1065e0f3292fc29900c21bcc37780b124421dac1ea873f079a1e9418e8214a46348c43d0525d832e046a92dc8690f414966435878aa4af0a4c92ac1d104d9494e43487f2a4a312f4031819b01621d9c3b587390e7e201c3fb84df0b26113a927c78b249b21ac3b4524b8de61bbc924c2af07ce0f3a923c739248b1e4c0d452438de61bbc1e780bf07aa12e4920c1a7016248fe90f8792a4331aa434e8067067e486291ec7390e9e01b291dc6f30dde0f8c1e75239842a48de3c188490f4d48d608d806d24671df4918c8690e9d48be3ca922d90d61dd2915c2e107ed48a63a287a8908321b442052278f5202c43a2876ea44b0ad4134522383920852910c2c301621edc90fc8690ecd487637884c9098a486e798918f1e6d486637986ef01720f4a90bc6f30dde485605a83d2a4271bdc35386950866144a908c2032319483e37986f102c9483626a85c2a27b1af489e520b8dea19f2904c6f30dde481e15e83cea40b1bd4901c2e10d0d4806392866b0e391f4635b842f0b16144a3a5c74b0fa147368e687d283b307640ed86b0a3ff1b348dd51fd85c247ee3998686a3f3025c25b51f78d7a1c3a8d9d1b30fa547d618591f390be1f0e43687c2a3df1ae48f7474990c21d243f283d8a3e31ce440384e0a3df0bcc18a51ed8e561b4c8d851eb8da61acc39783510dd11b9e359872b0dcd47a6359872b0dc9479e347830aa3cb45dc01851e38e9a1f828edc6b309ee476a8f0c4ed0abd477e363870e86c70e640808362a3bb06941ed51db821e14528ecc74d0fc20f6a8ebc3db064e47563f087cb90e21f2a1b1c6b305ea0d8c18a51d38206061a8e8c6b709ee163408185148f8b1f141ed87490fc9473e43791cd90e21f028e5c58d0e0947262a48b22a38f0ba418551c580fa11d28e1cb432383150c59851bf82320c9a8dec6d123771cbc35983670dd1215642a8690902f218c40b51b98dde1b3438e51b781c6038435851b5904a20cc3ec51b390e221728d8c6b30dc946be0dc85dea35b1d243e78326a3571a44411886310a946a6379838b071a0c0413342e590c61f12169c2e505a602fa8d3c58f012e06dc0c451498d4a1a5c8a451a5873e1c128d1c2b504c946861598266a33f162c21c84aea33b1ad4304519b8d8e0eb41925199803e00b4220519783a607448c351958716461c8c9c1d123230ad4133428983a20a241324539881e14e28c7c4cf081e12728c6c6b906b20e6c18946ed8e5a1bb28c5c2c523131e8443487b6871f1bcc1cb838ea30f1bcc1c7518580d2119c36d8464a3070194063813b00fd46060048005000212f4293844f023a45fe3fc917d90921e0a8bdc39505ea0c4a8bcc0bb006145de0e981d50d6145d603484cf08c945ce70e917189a212728b7c6cd0da216f28b6c67d0d0e0ac48b5c4d9017d45a62c384b2a2cf1a7c3558534a2cb1cbc37646eb8d9e1baa271c4bb09c5173e2cb85cea2c7161c25b51618d661bb28afc6b30d9a1ba28aec6ef0de6325a8adc4df22b31fcc8abc869100d14e626784948a6714e43508532a2ab1bd437b85dea2a738642ad8e1ca2a31ae4101860e8ba31744382514f841a07e4018514d8d4e1a648a5c58f074a1c128a4c39f228f163c3825145856e09a28a1c1d704c920d64368834a283161c382513f8c5644d289ec6e30e1a217489dc87110dd44e627d84fd006144de17683a906e944d60eb82b3045544ce2c984f10ab944c664e8543193d) (ReplayFast.packedGroup 6 0x4c8e379828504d54c8696781a6a63b017498e531f8252393a98ec08b00de4c6e966875ea633035c08d531786e2096298ac2af079d4c4e0428258a623483c06d818ca61f0eac1ec530d855609b2985c6f325814c1e96e8140a60b21cc3eac86d0fa94c0e02e8191034e046c980d27d0f2d4bfe42487b2a5df1be437b920f01b6063404492ef1c8a04cc72f52fb90224bde3ef8764a5eb022c979c7b5105a1d8a976c8610fc94b060eb82b304d91d0e4168742a4d739d43848e7aa40b01240c651e388be14ea8ecc6bd0dc54636439882190da20823e9d1d90fa521864318860a2bb1dbc058481590da205273fc127061533be175830a849f093c9744c35898e4a125efcef50df21bc437a86f307aa0fcc0b281690056036c71c8e51010200f4045875d10d61ee41618295052e09b47734bb987aa1bcc5ef8bb922b92d7637786f315be2d5c1d58af48f4707243bac7a32445093e170824f0eea4bd437786f3079d1dd63ba86a90d3a1bbc5ae8233068639fc5ef82d516ae0ecc5684bdf8dde2f7c1d483b319dd2f7e3778c3507562f7a73fc6a50d2a2d7411c860b0d521a7411983431d763c748c68e7f0c0230b273fc775057e0bb473f8376a31b0b8416c8af49cff0f645b2d1e30fa52d763ba86a90d3a1bbc19e8b5d05aa2d5c5b28ad096bb1aa434e833d0eea1bbc5ae8bdf19de2d961d98efe96bb1aa434e833d0eea1bbc77f83ab075230d23bac6f305b22b7a127c6ef0de64ba412792f50ee9093e974824f22ba1a5435486a50de62d747448e87047239fc3058c8d03ce2d948c68347188e2ee61d68bcc96bb4574354869d0de62ee419e8bcd05c22d746234bb9857e4574354869d0de608cc1a18bcd17720b846234bb984de38141d683d91cda3b9c76987e3053e0c7c3e18bb896bb0eb477f424f8dde1bcc12792f524091df6377877585c20f3a167c6c50b321c3a127cb5d059e1df43e988710fc2093c77a877504723aec1ec930c8eeb0b3c77f424f96ba0b3c7448e6d04de3814773824f0efa1f4c43887c104e209cc71c816d1ca203443ba8eb385d60c225aec2cf0efa1f4c43887c104de0c741768b5d0e723814773824f17723b4c77f822f04663aec1388ef497730c7439c826f1c0a3b9c0428eff177209c413b8ef51c7208fc70980c51cda1bc4379816502d200940168ea3032249ac25c80bf093a0ac478b84c71e3d38163798e0497733bfc13786f31d760c2411e82391c263bd45dc8e3904e63b9c6f2c1d104d52ee697c8e6d02da3944068812925564bb497d47398dde1bcc39c4b5d863a0b3c37786f31d121ce697a83d2859f09bc37786f30e720b3c1d983a919de2d74741826b03ae4c1a5aec6ef074e09bc35486f31bca46345dc8b5d1c0b09ac5b9c02b241d2d7634a86a50dde4c0475942cf8e720e9c3be87d310e21f0413786f90d521a7437a86f316ba38141d58b73067a2f7c1f782cf04d23b92702c3a725812dce34a86a51c0a0d341a38b730612078c305930a9c0b1a543528bdf25e60c240f192fe96bb1ce41d386a90d3a2d723bec6a90d3a1df41d3873906f60bb45aec2eb1c0a4b041d592f716ba08bc979834317bd2d7637c86950de21aa434e86f3067a2d7418a80db02c94bde354869d25ee4bcc8c6833d16b94bde37c86950d522dcc5ef83470625381613786f50de63a0c13482ab056e1a0a39cc24f1c0a4c1498183ab261e3a1c97b822f047237fc7408e8500ba488c39c87a0a61f39fc743930d8d2a1a94305930b17be30b40f392f2a6170d341a38b7303ce3392981c6950d4a1bbc61a930b1cfe4c341a39302a61b1be434a86a90d4a1bbc1899302a6173a1c984c6f504721a1a982ce050dde0ecc1d48cef260a3a1c11793079d020c8472d53058d2a1aa435286ef1cfe4634981cbb92603079c3058dee9c0b0e9c3778e0507660ea46778de526021bbc1b28aad0d5246345dc86950de21a94379816501b64c0c3058def03ce392474c5303849a0fac0b492ad1c6a09dc75a53018df21bd41f881691c6e09dc75c4de58df21bd497e86f90dde1bd411c836706ca0fcc6fa8aad0372153c6f24e05874e1be4354869d0dea4b041d58e05260208bc11c834317be0d9c1b283f31866286c0dc854f184d4c0637c86a90d3a1bd49804e058df21aa434e86f51c0a4c0619e8bdf25fb0b841f74e058d5238141a3918d17bd381634a86a525fa2d745ef836706ca30cc50d8e0525ff079c3058c2c9c0b1bdc34a869d0d4e39842a38c170a9a04c429b8c0b1c0a2fb42368512a5fb1a54352834d0c16195c67252c18d2a1aa4352869d0dde30d419e8343045e182c32b8dee8efb0ddc1bc82f105da0bac12787758eea1df49608dff1d0e4bde11f823d1d0a09c473f477d9d12384c73692f71c7205b40b48e511d46049c73681691d4606440b68e5100be046c3be878310d221243b987a725f6488c0218ed304623aea97bc27704e63aec11d8ef48eeb1bc437992f71d1239b40b280db1ca204a497c805d00da1d3c3a8886910d61e843ba92231da64bec71c827704e63aec1168ef4a5f705b40768e50a5f300d401b8e3902da394297bc6ef0de64bd496083cf1d0e4bce1a6835916b94b0697a86f90dee1bbc37992dd25c24b041e792f3011206349258ef2a5eb0af41579264a5e70b8437c86f524ca38d415e816925820fda902d205079d)) (q (ReplayFast.packedGroup 6 0x12ec041805d0de64e3478d83d325be4e4479793471dbe0a7c9b05391897601741ff8450a71b1bbc33c86110976020c02e82a101621da43b5886b10b61e2c3d787f70f4a4dcc9c18f2f268e4a2c76f538380ba114239dc6f50de609a41368027017e0b7c343414fa4a23cd479c80b709ae3cbc1ff938d1e36053c77792750de61bbc1e792511e6a1cec041805d27060a5c77d83e11e194e0e25d9382a5bf0c7479a84bb010601743fb87f910b621243b5878301620a5c77d924b1d564dac9cb414f8dde1bcc1e9831d079e020c02e930b04da3b7c0e181d11d8600e4038874f10d21cdc00d814f25bd4e3692880b709761cec041805d0332497c77782a1270702c43b3876910d221ac40387af09c2127c23e84a1094609747928e4104de49ca92fc05d0de64c2c1368edf03a20a949c68ec2a4a3494415e8295017a156c378925f27263c5c78c8499093a127c1fc93a2a4bf494415d82b1052a02f42ad819b0e76020c02e86f124be4e448c78499093a127c20493a11e5a3c8c2649382a743066c041805d097e47c605891f10ecd4e4602e8f331df23b6425f81c901621d9c3b4886910d61edc3d782c5270b194c12f525fa4a20adc05c855b03364e42928c6f70de2497c9d086ef24be49442ad86f31e2e0f3c974921985a60f8490c525f8e76494492f855b0336020c37b869d0dde1bd437986a70972135c2698f291e2e0f4c29d9397270a0c7406b852b0b2e4b1c63a82970bb6492c77c525f8ab6066c04186f10dde1bd437993a724be4eb424e8ee700520f3c1698686a4bf1bbc3798f171e663bac1e784bf24bd4e9e04186ef0de612e42698f171dd60f3c92fd30b04d23b6492f82d51df1494637b86f124a2134c9d0d3a70931494692882a10ab6066c39d808300ba4e5c79980d7097e493a928c55b0336020c37892512742134c014849ca75712fc02e84e50b26114a9b2c05d26c94e862ad819b010649449d69391a7424b5a928cf33097e4e7a39dc15102a649449c882bd0e763c6a9c8ce750dde1bcc39d8f1b07a60f3c18e83d526063aac91d8f0ca6f700a405f5251a6f6020c378939109a6126424e849f07f24eac14a82bd1e3249449c953aba7221bc426984990dee4e9e24e8409096e00a405f80c525d14e469bd855b02a61bbc37993971e2e0af41e983cf063a0f549818ea724763c1a9bdc55b0de21bcc1b89391004e00a405c80bb04da4dea96fcf39010612ec96f8eef053e4b5296fcf390976020c379826924be0b5477d473b81061bcc1b88eef26160adc9d6826d1dbe3cd40e181d1054a3b0c01c8f3900ba1bbc25d886d016218443b4867910d6135c39d92df1e5d4e462ad815101061bcc1b893a727224c2c15b826d03864eac9d6c6f3056e09b401786f109a612729d5c05d0dde3ca47998ed909ae12fc15293a98cf2184443653a786e205449d0c4c90ab6020c37b86f10de64e7c2698499093a127c01783f9081212dc9d093a31dda4e9615b826ca747020c92853a18de60a5414d80bf04da0314771539f80ba1bcc775930b056e09b476c81d1054a3b049c6c0b100724e329ced3471e594e6e7a2852b1cf54e667368e7126e6122a3b8c77101614dd6325937326e94e5e73a855b1ce14d1673d84c71ce13c7e9a282a105463c549a38f1ea68b4c2c7738ee9268e4d129cac85b0e794cc69a29330a4371bc490d53938de23c5478d918f0ab63c5a9c8d2d70ab63bba998cee705463c7a935d2710de21bbc37993311906056c06b926aa6634cc41b88e651dde1c2429585a6a71f02c49c6c76710d21d3c038538b825204729c4c05d025a04729c3c05d006601c29c2c6a70b221a74224853b0de21bbc3798c8318f2156c2958e70a5d7093c9758e968917192c245534585424d129c1c0b10ece21a43a7938180ba4dfe01d8070a6fb1bc4405881110b61f7c3fb877108a202c41fc83ff05424dee24e8eeaa6f3172c8ab5377a59a202a9bac25d0cb2121a9a3c6ef268d4dce1508371002e00640ad848304bd1cfe02e873ea6e309c4161536fa31e3cd29b6c52b258d4dae0969318a6d309c477353678ece02c29b2c00700e14d8e9a5829b1dcd4d860e4886ca6bf4d7c15382a91da54d7e77082a51e3d4a0e9418f34a67f09bc16252278c963202436d227042d214e43688530d21336e0e4837104de0962620c6f10dde1bcc99f83a9075a320a5ecc6f10dde1bcc5ec8cdb07663102981c12d26054d5602e9354a6bb4b343dd535b84d209bc9a9535980ba01ca9abc51d0b8a16f29aac03900d94d4e01a808aa6a304b414c9234a69f3bc49918ec8a69b022c71849838dee1bc434e86f50d4e02140438e9d1dd64b5c8c7852b0a76176c77685cb13054d2e15082971de94d262e5852b18e948f602e923ca68f18ac33c534585523bc29a1c3d705914d062e584e4a46b0174940882d0f52085400a800724694a0602e87570f0a4a0290ec4cd243949e693c821aa67f1bc437786f318460eac5e3523f816248fc0d6523da47a1d9a99ecef50642399a99dc2af07a54ce606b8197010a0dc4190815526324cde93e878ca66b20b43da5333856219e2998d3311d2d4c8e0e89322a6630dc477847ed90b61fb2997c1d1051d4cb63ef87fca6571bcc1438268a5374a6c05853298ed202c2927c0b1249e05528abc0b109ca455c3b35327856219f2992c427229d) (q (ReplayFast.packedGroup 6 0x3b540e4803b00ba01c43a788690f5a3c9212cc65304b1311e62386f1029e1bbc48584d10b7e38bc37a84bd1d92390c3434ec98de2134424e840907f2020c02e8edd1e46072401d80710e9e21a439b801b01ae39ca721c6f1093a10240148499055a02fc0629162988f242c378814f09a2127437785bf0932127c1fc85c30a3a38bc150808303320174058876710d2201c3b5885b0fee3b242e284df2579242e71783710332053c041805d0de21bbc72184b90b8614744858e7101ae04c408e878110b61e340aa4bb985764d1a485c14f1c5e390c9da84b906e2131c25d848112163d0415d939c92171bcc48586f10dde12e42df83a70d521a745dc937f1cf63b84190834317992ee61d386f90d521a7437a86f306862ee462383f3037a28c40988e72a6ff1a9434e86ef056219e49a68634a6cb01cc793d2cf0359390e71782a10332053c041805d0de21bbc05887690ed621ac42d878b0f5e20043c08e4326ca3c9c79484d526fe39c29b2ce431c5e0a84041819900ba02c43b5885b0f021d9c4348807029e1bc437793650b8614749d793b127264e9c9d08e70a7631bc437785bf0b8a4ea497453af8de21bbc9b285c30a3a017473d933f81ae4cfa9d4c2ad09ca4e729d3c6f1029e1bbc9b285bf0b8a170c28e8e2f0542020c0cc805d01621dac42d87810ed221ac3d7876710d2201c1b893930392097c23e93a109c639ca9d0c19901064e829bac05d0dde4ea29b2c4d509b23cc2721ce2f0542020c0cc805d01621da4435878b0f5e20047218f270ece21a4403874f06e23ccc9b292df04bd4d5e02e9353801201c2793c3710542066404193749c8738bc150808303320174058876710d2201c0a786f10dde390c79b84d90b7e3ccc2e284e49c8738bc150808303320174058876b10b61fdc3b4886b0f5e1e2c3b38869100e1d3c1b8814f0de21bbc9b98f271d7e113c24f847d094614749c3825d0b8609bc05b84d90146390a973c2b125cd3c9e02e86f10dde4d4c77bc4d91e813afe02e86f10dde113c9ab84de9c5f06640a780831c5e11e475f8ef7275a3c9c90d84c125793c9e26584bd1e813bde23c92d7097a3bb275fc6f10dde13442e1851d093a10241fc802f231e0e9c02e86f31d7e4c2c9d6826d26be0aac05887670ed621a442d874f0fee3c9c7648ef71da93b2602e844e9d7f1bc437784d10b7e171424e83f90932127c23c92d71d621fcc434880709be3bb2717cec91c5e13042638f329c5f3b241548199029e020c02e86f10dde02c43b3876b10d2216c40387f70f0238bc9858eeb1d7e3ba426a937f1cc93afe985805d0de21bbc1ff8eed09ca4d5c2274eb180ba1bc437793529c5f3b241548199029e3bc47178eb1029e0664154808300ba02c43b5885b0f023afc9c9c05d0de21bbc76a84d51cc64dfe2e180d70a3a4cfe098811c9d7f0aa402e80b10ed6216c3c0876710d21edc1d386f10dde1bcc75f80bd0b8614749c9937f267e09aa9bfc76b10b61e943b388690e9e01740e181d1042a0c849bf8e60a727017499e8e670262048277bc76b10b61e943b388690f6e0aa402e86f31dee4e4c137826b038608541908e6ea7270aa41624ebf8df21bdc37886ef0dea1bcc134826d04de009c0e882931d7e13542df80bf0186177a75fc76710d21edc15482c51ded3ac6154808303320174058876b10b61e942248eb11db24a9c10d83211ce13ac6041805d01621dac42d87f70de21bbc1ff8ebf1d6202f49a9c5c30a3a113a758c76710d21d3c02e86f304da07449bf8eb09d7f0ffc02e80b10ed6216c3fb86f10dde1bcc30d84550a3a170c05e826d038621b2717c08300ba02c40a786f305564c8c995826904da09bc01381c31c5e3afc9a6c6f70de21bbc37a84d5274e16fa75fc76710d21d6c0418ebf1c7600e40454e2f81060174058876710d21d6c7178039269a4a4e02e93929c5f1d9c434875b01064d4c7174ef18552020c0cc805d01621dac42d87f70de21bbc7758ecb1de23ba426a92931cc93bc630d93911dd93b260a793af1e6e3b2425d8f409d933bc49858ee1074e4d7c0cc808300ba1bc437780b10ece1dac434885b0e9e1fdc7648f3109aa39ec949c5c301ae0c8428e92c69d930ffc02e86f10dde1bcc22780710a3a00d401c85c31c863b2405e9292a69f1dac42d87a51de24c2c77083a726be01749a781c5042a0c8473d53af8332020c37886ef09b216fc2e293af26160aec9a38ee9276e4ec43f98869100e139477653b9864248d29dbd3b51e5212ec79653b5898612f479953b385360a9476653afa75e4ba29d8c6f10dde13642e1851d00ba4e7c1ff844ea75f1bc437784d90b7e1bdc352869d0dea0ac433c863500d24e9e2ef93a3819602fa9d0c0d706424b1a9c9c61b10d94cae155932aa70b3c64785d2611e154dfe01c8070a6f70f847815361a6f612720a7c14f24153c9e02e937f1e4d4b7e32884e0a4a300d404751598c361cfa3b7c0b10ede20b442586669e4b4e1412c414f8de249440a7918f09a6126424e8f2f093e0fe42048f250076456479c5275a59a1ec28acc08300ba12f48ac8295057a3c6c0cc938ea2b312f437786790c2213848ac93828e77130c39f414fa4a23cd4041805d1e7212ec0a7829505620af415b8efb1e363bbc0cc82752509053e9288f39029e1cec77792750dde19e430892511e6a) (ReplayFast.packedGroup 6 0x1bc437984d909a6135c6e78cd71e2a3ba475f8f289b9f06640cd8f1a99af020c02e8dcf0162335c6e882a11dfd37460ac930b19ae3b92611c6f70dea068c2e585db1845373e66b84d902b24c2c3b38869100e139478684d31dca3bfc0a786f10dde1bcc97383710b32320a66bc23302b131fe75182a11d39308e37886ef0de631ec6e38dc504ae0ed4773490b8ed6216c3fb876910d61e2c9c8938312163c5a0acc1590efb1bcc157877c984349e405845a5853e488a0acc1591e3205640a786f10d521a7437785a5097231fc9da8cd71e5a463c1a193451e824b241908c230cbe308266bc4cb1e8131fe25c86f118fe48747a284cb098e4dbc9b94c7f89721bc4623918f1e72131479945a583320564041805d0b4a31fc9da935f01621dac42d87f70f02335c75893930b4a056463f93b526be1bc437785c30a3a4e847394cdb827206a266bc6f10dde170c28e805d1e4a4eba63fc14f0de21a9434e86ef0de602f426a84d909a23bdc7648edd1e6618e430d8dcf18fe374432583ab1de2335c16e82688b4b0664041805d02b2336c717935f01621db4424882b1daa3ce40cc814f0e123d0c2d2814f0de21a7437786f52362150c6eb4ed58332020c02e80b10ed221ac3c5814f24bd38be62382b100d24a9c76e8eed054a07249ba4cdb833205640a7808300ba1bc437786f3017a336c9af80b10ece21a43ad8f391e821c2464183711dda4d6c7174ebf86e2191c6404cdb83320564041805d09a6135c7998edd1e5a0ffc15280b10ed6216c3fb84510ffb186479e415982b2336c3fe81590106017437886ef1e46170c9da851d26be4ef2718c86b10011ff60ac87fd19b712e425e84c109764ed490d47fd833205640a7808300ba1bdc37886ef0dea1ff42e185bf0a3a4ed49af80b10ed21dac435885b0f161ebc40087f70f02336c71893af272601a48c793a12732177c77880cb1c770aac05f4e318de21bbc2e1851d276a020c0cc805d01621dac42d87f719b61da443588010ece21a4403874f0b7e171479884df093e38c424c8f289c63053c04193570946122c71d932b1dd1336e02e8f248ffb06640ac814f0106017426a84d909a24d7c05887670ed21dac434886b10b6201c40087f70ffa3b5476c8ee107fe38c475f47fd8106066402e80b10ed221ac40087af0ece21a43a7869d09b21a9426a863909a2053c3fe8f2919b64d5c24247fd8106066402e80b10ed221ac3c5814f0de21bcc3fe837102b631fc06b861b1cf51ff6041819900ba02c48ac934e82b3020c3fe8f211e6e056478d8ed31e2a066c034920b0dde0ac433c92a70c223b9c14f92bc9e6f1bc425f84bb2505056679087fd029e4bdc9af93730106066402e80b10ed221ac3c58199029e020c79b81590de2463c3b6884910561da443588010332053c041934f24d61c242e385a4a6e71bc437786f31e5e3cc43848c83134a0dc477482ab254d4bde0cc814f0106017437886ef0de6311c158867900d2184495392f71dbe3b2c15083710162320c627876708be21a463988070b32139297bc19901060a9495ec05d01621d9c434874f00e2001c43652a78de609a4949c2df017d3c863fe8f211e2a135c905526b9e6a3bbc242932b09463902790c7fd00ba053c790920aa4bf4d3c0acc37102b13d0e38485a69e6f1d9c434874f26ad3c860cc84b9017a020c37984d309ae3ca476a82a501621d9c3b4886910d61d6c3c587af1002336c242800926e63ba499582691c7609bc0474cdb854a02dc041849f0942128c7908e3b265601547748cdb01451ff622487fd257938c624584a31d964cac7184f258892113c22983f907fe4d1c9538f368ffb1ff478d8ed30336482c25e814f010601742698f1707fe3c949c886191e393c963fa87f710d6216c400876b090a02c4251829f1c7338e49958ee68ffb12f4041805d03321ff49af80b11e4a020c0cc805d01621db4424882b0ed221ac3c580bd029e0534379926b2736497c136852b03864a4c7314f258ed6216c3fb876910d61e2c0cc84bd029e020c02e844f002e055a3fec199097a020c02e87fd1e8602c41528f249e871ff426984bd0ed21dac435885b0f161fdc4858f428ffb134c0cc80bd097a020c02e86f325ce02c415082a5273e3b2c1ff932b04d2113c718826f0ffa128c97b9250a5cf01743b4876b10d6216c3c587f71216113a7a1d3831cf339e430c8f259dbe14ac7314e799e8614ac73c490b8332053c041801707fe056c1b8939e829f242c79292e7029e482c37786f50de60aec5dc8f15079e4dec343414f829e482a9dece6d01ae065c09893bb816249ec08e414f829e3c9497493b5988e0ac4034934ca5cf4b9c974538587f20ffc9a38f32a6a702c43b3876b10d2216c3a787f726a6113a3f9c2bb0fe54b9e48592e7276a4e1295ac14d25694ed697382ad0de2053c3778f250b7e17142e1851d00ba482c3f9c4bd0dde19e430887f2a74f492c78c4eb18996112437886ef0b86147402e8eb107f20ffc9a392a708a54d1e378849c9d63132c75847f38fe6114a973c4491e4a4af6623920a8fe71fcc434880709c93c960a78f2389b2482a764c4d51e5938fe03382ad017d38be71f932b1dd9311e352869d0dde4b9a485c14f0de21bbc71782a106e2242c26885bf188e3b2472192e89d931bc40a784d1093a10248c78f210106)))) (q (q (ReplayFast.packedGroup 6 0x9647448165004a036c3f9814f1cda3a2437886f302ca036c728812925f2017425c84d309b2135c78b8f1b1e2a0ffc7214259876a1d1c1da82590d521a74623806905a60d0c5ec474785c638fa1dac259029e1bc434e86ef0de61a9c25c84d309b2135c64187fd0e8e3a443c58f3302ca021c739853b019e14ac6d58c73076a1fda3fec4d91906135c25c82b100ba38bc04282a101621d9c434874f1ca51d1e0a784d91906135c26984b904b20ac4378869d0dde1bcc35387471b9e3a3c79a808505420594738853b019e14ac6d58c730fef0ecc96347478fee4c2c26c8c83097202ec158805d0de21bcc3fe81650056033c06d8c7f0c224e443a387f9054221247778e651c961e0c295938a98ff1aa434e822b04660cf23fec7f72616053c26c8c83097202dc74182a118fe127c25084a31d1638b402a82d901451fde0a784d91906134c25c82b10de21bcc3fb8ed91b9e3a3c79a82a5010a1ff23fbc4d9190612e415886f10de639640b2802b04da1fdc1508e79854a3b2a3fbc3ff010e01743a380b10ed6216c3fb8e79089d39660a784d9190612e474082a50e8e395e30c8e9484b30ac40a786f90dee1bc437982591d12059401280db0fe6053c7368e890de21bcc0b280db1ca204a497c824f00ba12e426984d909ae3c5c78d8ea51e290966158814f0df21bdc37886f31cae09647488cd782ca009406d87f39d6202fa12cce57029e1be437b86f10de61fcc12c8bb91d1a059471f80db1d6109663788e57188e463c03487f30dde0ac433c861104b20a84042805d26fe320c79b80b10ece21a44038cd7257a3b6266bc14f049e11f427047f38dde0ac472b86790c220964150808500ba1bc422484bd188e1fcc64180b119ae1d9c3b5886910b6201c3fb93ab09c23cd424f84989caf053c26c8c8309ae134c25c82590542021402e86f10de602c43b3876b10d2216c3a787811ca6395c748878b02ca39cc06780db0a564e2c72c4e53829e017437886f31d1a059473780db1ca600dc754c12900d9395e0a7805d0de21bcc66b8e8f1e6a059473880cf01b614ac9c58e568ffb059473880cf06424db212cc2b1029e1be437b86f10de61ff49858eed1d0609640b280db1d5238fc758c0c501960632754c14f1d06399437886f302ca036c7258129006e093c02e84d309b2135c6e78eef1c5e3a962418e438a5601bc2278dd1a4a61d3a3fec2b10dde1ff4623867900d2112430892a725ae3bb4765808709760a949a68c8325791ff615884d309b2135c6e88e2f1b9e320c152808709720174058876b10b61fdc66b878b0ffa4a247394e2f829e1bc43798e8d1b523ba26e8c14f0de21bcc7408da91d95373e0a786f10de63a3c7758da9a50e059266bc14f049e11f463f4c83833a068473a4c7f810e01748f8474780ba021c3a39390989f0b4405f4c41a4b21fd25eccc4117b1308e1eb8bd892170d4c19d4801a31e18e20acc37106422f1a0a7d2e902b20ab40a784b904b2308c12c84b90986132437886ef1e723ccc72185be84b312e437886ef097a130425d8f37243616fc5dc8e431e51053e400814f03324e9c95a414f90020564156930b0dde1bcc12c814f24960f4c18e890b18474e74905490b810601747768c23054602c43b5885b0f020174754936b1ce5053e12c880102b20ab4985814f01060174485939d1e3e02c43b5885b0f023c6466b8eed189e3d02485cec912163bb46118f1918fe313e37886ef0de60dc43848c8298473d04485c4d71e59096640081591e1620040ac82ad2616020c12c920b00ba1bbc33c8eed0c223c649c282a1252d1e2e26c8f3884b320040ac930b029e242c9988f1901060174058876910d61ebc3c5814f0de21bcc61183711902056c00a8258984720040ac930b1dd9242e37886f309a63ccc78c8ebf1dd920060ac82ad00ce200448593a32569242e48581590dde0ab437983cf10024862485c80102b20ab4041805d12163c7c058876710d2201c6118c4f2415335e156930b00ce053c37886ef0de631fc2e185bf275e390c66b83711902192c9a68f2899af147402e933f1cc931fe37886f31e5e3bbc7a2918f06e2489c79a4c4f97724ec47974c23810601744008159055a242c78f80b10ece21a4403920b10020564156806717724ea42e593a31d49242e400890b241611240ac82ad26161fcc6118f1a8fe7017437886ef0b8616fc28e85c50fe5308e0a7806b0de21bcc777938d06e2313c79a490ba41620040ac82ad2616019c0a7808300ba242c61193a31d45308e2c88c2326f1242e0ac82ad10021bbc33c86112616019c9d18449029e020c02e806b0de21bcc66b8c7f1d3a02c41b8890b189f313c24c849d084611c266bd37d268120060ac8cd724c2200490584d71e052006400920a89170ffc245480199ae056493084d91e1a1a9c66b81590dde1a7422484d90a76492c37a86f70bb64ad4985814f010601743788dcf100202c463d82571baa37142cc8da898f71bc437786f3190631ec2cc8c729003134c66b924b256a01743b5885b0f0220047538e71025a035c295811c90031dac42d87f70ed221ac400876710d21d3c66b81590dde0ab437983cf016e053c041805d07fe113c242852b093e128c9c38e2b05ba028a6e7c6a70d3a112429d86f50dee176c3788e9d1cca172c2958da499af482c0ac930b029e) (q (ReplayFast.packedGroup 6 0x9c4725476b9c4a3b347268eb5267a071491c876a8ed3397c7338e6103260f5c910826f04e238147324647810e0534127814f0df21aa434e86f51c2638346fe875d0536017c0ce83f31c06191c1eb8e05261609bc1a192210902308a3aec08702ce05a40a78e0d1bfa37dc6fc829b00be067401e876d01161d744358769179a386a3b6c14f04de09cc7028e0a876b4c2c03189291cde2ee41da4647829e38346fe8e03033a0f5c3238df901a2049c0a78dfd00be021c37886ef034e1e5c3cc885b10921e043b6811d0162147425c84c50b863872323c14f1c16383437c816d1bee0a3c139864716b9320e0438bcd0b9a491c3b34779810e02c23b5c0d1024e046a0acc14f02b208cc11a8e1082b3023c0a786f10d521a7437983430ed605940158e5704ae1de437886f302ca00ac72b80cb02d2053412781591c5a0b8464186f7096639020acc3eb047e056272bc6f32619320e37886f302ca033c012814d049e1bdc15880bf096612e426c84d7190638bc7758e711e6a3ca4042936c9c5f38bc5ec4e2d9c5a39aa729c14f1c2105665ec814f0dee382470c8dfd064211f425981588ed7053c3b587789c7338e45ec4e438096390a720ce411e0d390e37c86f7240939065ec83b508fa05641908ecb0c963b823b5c08f0ed608fc16c8e050df21bd41f8808f0d521a741a182571e0e2f64712814d049e021c2408ee51cd6067471692d51da138e623e8e6b1c5a0562717c47d02b138b61908ed082b305645e94e2580be0184731476b829a093c0a786f31c1238647018dfd054a064c190876b1c4a192c70582ab16e609b23b5c08700c2053c37982b11c3612ec058876b10b61e94716821d038607241368e0a9c5b0ac40a786ef0c2219e426b8e210c32385a047d2e9011e08d40a782331c21373e22f85369773135c5dc4c7f838a12ec14c80610dde2f3443687670c2221a433c87b7056e4da41624c7b84e24a12639c2b70cf10566377815907563002623c061042d2fde37c86f324ae09a25fac76d0161023e04792e8979b12ec0584bc781a605523fbc06126710946416879102a9056637886f3179a2f1c23e8bc0811f482c0ac932b0dee1aa434e86a70966094426c84d7011e3a4c7468e891d1e3a047488e2d09460d0c72d853b064214ac5fa408f82b2094426b84d90dee4cac259824d0de21a74353808f1e2e3c6471c8f1b1e2a128c2ad8e6d0a7614ac6a642518de60aac1368027254d023e04187f702b209449db808f1db239c47948f35054a0c8406b936c811f094434e86a906864a3c041932b0de60aac13681c304d209bc9918bf701ae023c2ad82d517b1023e79c8f2f1d8639041ff803f0946023c00d93950ebd2fde37b84b30de21bbc37993971ce638ac2518c5b1aba0ecc5fb4a2ba536023a0acc1590fef1fdc744819d1cb51fde0cc81971cd905660ac920a8ef31fdc70941bd838a08520acc15918fe3a3a0acc2b10ef206f403484d7269a0ac412c8158837b1aa434e834304ae49c41288159037a1fde11f8efe837b1a9c34e82510a76311c37983710fee06f49cb8dcf1db23ca479a83210a562f120dec6f10de62f645e38c7318f60fac0de8a2b023239aa6e7c6a70d3a14ec37993970ab63b7c79783210a4e2f123fbc6a70d3a14ec94786f70dea176c3fb8c7b8de21bcc5e38c7b1dbe0c8473a47f789724e5c06b924e82b31aa434e8343029e1bc43798e091bfa384c8a981588ef30ac4354869d0686053c7058ee71dd63b2c732806501920c843bc87f389ae02fa3bcce650de21a7435382511dd214ec777852b0ab6304212cc0c9017d095e12b82a1053e3b4a12bce791dcd053e12c92e11ca6096412b92650572019c37986ef079e1bd437c83d3065e0fdc0da80bf09b2053c733819f1df5095e72c82591ca61bbc37982b907a60c741e783d524961fdc79182568e8f21243bc42578de21bcc0b280cf029e095c981819f1d55095e72f81951ce9094626c8c46829f4ba412c8251029e0ae43a382570fed1d1e12c8e57029f094437886f3029e0594016849d04af134c905414f84a2390c0a78e811d0a0a64717926484a3096472986ef0de60ae41e9832f2616373c97486f10de61fcc0b280cf04b21bbc1e9831d079e0f540a7824f00d6492c97793070e8e095c12882dd13b51fce37982590dde0f3c0a7824f0fe63a0c14b82571d0a492c90c8e911cfa396c37b869d0dea1bcc35384d909ae3a4c29d85db26923a326e7c2591ca61bbc37982b907a60cbc1e7806700ba1be437886f51cb2059496e80cf1cf60fdc0da80bf09723a1c0588085010e373a743c2590dde1bcc15c83d3065e0c7402e876b10b61e04743931f02353a1e12c86ef0de60ae41e9832f1cd539ee37886f302ca033c12c92dd0dde0ae41e9831d079e0f54985806700ba492c3fb92ef0e8e02dc25c8085248602c472380372479396612c8e531caf1bbc37982b907a60cbc0a78e869ca74ba4721c2590d521a7437786f3055e0f3c1e983e1067d38be378918f029e017426993ad268e00b4204920f1d163a347408e83007601c43a788690f42395c9454cd787ae069a1dac3b51cf531fe7418647049d096612c92e88ffb4d2c9b18ee28fef1be437b86f10de6335a3f9c14f25d51e2e04292c68e8f39949818e9c84b3096490543b58c96399212cc14f0df21bdc37886f30562) (ReplayFast.packedGroup 6 0x1cde39b801a80db017403647dd80ba063c099803700d9169603085a48f6b035c02f925c8dcb063c37247af8d9e46c23d6c58d23b51ea637792008ddb1acc37646eb8d661baa3d2c6b322c9182e35a860a862f1ae418b43198d720c623d1c067227d08ae033822a8e431bbc390471d8dde1c721c5c6f307151c6e377871a8e3f1bbc38f45158d6e14522bac6f10ae915de37885768af31bc42bc45738de215ca233c06908cd01fe032807e8c1f1ad4307460d8d6a183228dc6b70a35145e35b85168a271adc28945198d6e146218ac6b906290c6e35c831a86271ae418946e98d661ba21c8c6f307210e36379838c87131bcc1c4457b8de215ea234c06908d11196034846482b311e40ac47a18d9e47a23c7c6b922f51e2620791748f07019c89a4781829e38723bec14f1c311de60a78e168eeb053c706476d829e38223b5c14f1bf91da60a78dfe8ecf053c7094753829e38823a1c7270e0901b6990806c8dcb020c5e346958b9a4d9223fc75310b61eec16443f58e621a1a0c2c7310ba9060e0c2870303050b1e36886e484af0a6c163425184e609c47ee41bd810a06641b8825080e701cc0de90ed221e43f485280832236072414c823d2566434a0dec1bd2132436c87b9059010606641b880d7054a0724128c25104bd06f614d81bd04ae0fd48288fed064211fc866823d21f511fe03081c504fa462c10a43f5853602140e4847f206e3f141b883f488ff0c840e4808500c20a6c23f8fd304e61dd223fc32103920214030829b06e21d0a12bc29b21ae42148258fe3010a06641b880d704e60974128c2510f6906f623f8257212241440de8695025e42d234ac177025640ba0dec3210d2a1e0c42487a7053643ec030823d037a433212bc29b04ae40dc19081c9010a018491187a510b61ec412d827120f608f485042578392021414d837104be1ec43d787b510b621ac41687a50f721e441b8819900c20a6c911825706421d9c11e903f20860f5c9b8469583320184190931888ff421482580d70332435c1b88085053605543c788490f66097c0e390cb047a438a163c3d7058d01ce23f90ed221e429487e8f9320d604c40e4829900c201cc304c0830e9e21a43d692ba88ff11fc30490db21ae3e24842904b010a0dc40cc80d702aa01741b8808505361e343c7885b10921d4c3d9825f000e1a5496c90b28d2b01740bb8ea92059182623f82a50c120c8481b90591ed6414404183710392097c3d887af10b621ac3a987b90d2a4d0c81f4767810605dc0aa80d320411a560bb9021026e4aaa304c2a50c123de484c9037033a4d4491a90790252191e0bb902688ff1a54323847f21b6435c7c490851fc60a6c0428371006a09cc97a825c88ff0c8423f90368c8f1a5432386950106066430490db21ae3e248258fe305360dc402e827304ba1ec442d878102624c62226c3f9089a147430884b90ebb444c235c06908d518261528061010618241b881c90e87097c3d8885b0f4a488a304c2a5033218248284695a1da443c85290fd20020a6404181c904e64ac2323d08521323f4c8488061054a020413987a28c133e340989234890716fc2e084ff0af1120697f878e88ff020c152832120b241447e2837103920fd613992af04bd0fb641687dc876b0fd437f83ec84af438c1909060849f166459642178fbe20120acc77d011d02c64348788811f085c783808f042e3bfa047c0b1011e059c0b48087029a1aa434e8217067a093c37a81590df20fbc3ae8bd9090211f412b930b0ffa39ac02f819d076a08c49568eb91c9e38dc0218a2a876b056410b8ef284af023c0a686a90d3a085c19e824f0dea056437c83ef016205a437b8e2d096638ba058c2171dfe023c0ac82171ca6021c0a686a90d3a0cf412786f50df20fbc5ec848101624c2c11887fd04ae1ff47798ea1033a017c1eb926f2441095e0438e5f1cce1da41eb83b48163023c354869d042e0cf437a81590df20fbc72980b1029a093c71c93b31c5a38945ec84811c86019437c86f70d2a1bc435486a50de6059401580cf01b6063418a80c10142083c304843100fe0494735819d023649ec3bc421782b2023c0a782171c323c5c77c8e71046e08f49d9805f1db23b0419081c5042a1ea4416876304ae05a471e808104fa00fc0454257811e056410b814f1c3208dc76c823d1d82071478b93b31ce2017c19082150f4221a43db86a90d3a0d0c77c814d049e1be437a86f307e63a9c1eb8bbd058609541378e051dd5085e0a6824f0df21a54354869d010e191c11b823d0686389410b8169027e0a4c0b38e050632095c23f8483255a1d0c1ea81b917be021c37886ef033a488425c84c5090216fc76f832115951d0e34a869d0dea1b941b6448384ae1be41498e250d521a741a180870de23b347268e351d6a3b8c99e804304ee071410a8acb0f5211f44168763012511fe7338e2b1c8a4ab495b42179c4a02c47368ed31d463bd478e8ebb0322483c0e28299010e053412780cf01b63944021848310da085c23f87428907021c30c920b1e2a135c63f8f1881631bd437c83f30d521a741a18087029a093c5ec8481090638949d987690de21bcc0b280cf01b602c474d8e991c8e0c840e28043042a1d0e00d87430f5102c637886f302ca036c0ce93b31c4a1dac1eb80b124421d9c13788691c0a1e4c0d381271c92))) (q (ReplayFast.packedGroup 6 0xf9627a807307ca435c7c6806105321b94817905102ee42d4427831d220641440969091032e020c5dc8613098212fc05a9109220a1c641e883d50d292ee609687dd90660972372d1032122020c14c8061177242d40c781330fba4aac1ea874f016220cc3728613098212fc1b780b5221238ac8824bb9a122020c14c80610186184c828819702522ee2309c613097a01a48804e7b9c961d3a73cc407088139ae017844287cb0f9409284f51cd6390c7bc90a9206e064473ac5cd26b239ce3aa8799035139ae0928e6b03920a5c27a8073074e390c7bc90791c2604f48139037006e4aac0688e7287cb39ac27a877d00e60e9c73a8e431ef239e48139037025a0644709907b02fe06041f24e7983920a5c09980372556384c3a7875124b64b449168215253a097c36492c505da0ddc3eb80ed0f9e034419343e586224d640e482970e9e1d5492d92d10f32085412f81a7063a0dbc1ea836d07ca1acc3824e759cd6072414b84f500e60e9c7218f7920f205dc8138037206e04a40688e13255639ce3a7875125a248b412f92c501d939c62e4852503524c0408e4e6d8532185c8c58c469cd7073484244f58182019403984f521b6426487b911500c20a7c0418e6d1ce2049409f8e6b216d39c603280c11cda426404190f7053e072488b8e71216e063c5de886c9ce30304024911721ee0a7c03283e3038217145de8849253a09bc3d580a31022127c73684dc9cdf14ac0914e6d8972130405f82bd22312ef630b86192232388488944f5818201940398bbd21ae424488180610532020c30984f5024a04fc85a8e6b831e398227ad09101060a6403080490182019403f823d220e4334735826f0146127c27a90b5031e47c4309c4b9098202fc15e910889eb07148488083053201841f181c102ee171481784e720a2034c021880b1012203c0cb873d25a649643de8155042a311c0ab82c905da1b2430984f5226e1f6c3484e6b838a0a6416287bb0f3e4b4c6238619220211b487f80470c0607aa5dece43210a072411e8bbd20f5399e28680ee9cc71c543824e618b9a397e41992448f67047499b81568b2b063c3d887b3254249f493387992652055c0d484b90ab216542e28f9b0b76147408e8f6a9cb720ac3324e59897e3e7438c8f9a9caf0c7470c8f6a9c4b38941e54e51880e11aa727c31d258d393603780351ff9392e0e4925b25a2392610a825f1c8f0c74722c36f0795384613980351c21390e0e68bd984ea2f62720c61108d538e638c85c289030554240825e9c6f0dbc0aa4e35a2ee083a717d2cd00e1384e14b82711c2538b635c86b306d938ae38c83ce9c4b0af438d487184e621c2710c2bd0fe509461288870977b0a5c1388bbc9c3b1c6415e83d09c3710c48a4919c9c33169491b87b49bff0af405f4bd9839221c614b8bbc8a3f0dbc1b9c3d50795073643890b300e62f640e68f8884a74b3403741cd852e0e9c825812d039a094c9ac41cd825a063c6ff81cd04bb1d3c9ac41cd81ae49b4968885104ba096c365851f06e60734192874b0d211826203844484a7035c0c782970e9e02c40aa82530c11385e948875687cb0f941b687230799384e0e380391c23096c93a806e9c1b00fc0e3808b178f4bcc12d487190e22f1a704c31d209604a43da4bc7a1c63f8c5e390cb047a38247c44e0ba46601ba704c03504e60a5c5154bc784e60a5c5e34e038fce0f6a206c40d08161ac26ffd2810f6a4cd48be825b0eaa001c0374dfd80de48cc3da4df9898213826fbc72322bd21c65ec8f8900e62f3443883a7209600dc0698197025201bc3a7875124da48b408d811d01da0ba43658309064a31fe3e587c0979b0a5c5e64bd997b2438a611c72b22c1308621884ae97bf1e7c3d84bd9852e08f48658bcd84e22f1e0e38bbda55e096a5dcd21f25552d76914875700e10a063a892a50502022a515d27f0115260e09687b4925304e49ac43418dbe0cea19cc3390d460d02438c17720591a5602e869490db0184436486b80c23082330c2a70cc11cee043873a8e8b018c3a241bd854206f2434c085262d218e25f934090b716444c1485985364d0a245c08709151316262928890af020498e48558de64652428c1912711213e0c89350909b12f49c1484b81024942424c29f254521160a79152907f1bc48b9407180ba01c2037c05d00dd05560418154842b018410a40938102024a12dc08504b5055e041815682b7020c0ad445180c61142045c0810115121e0438486889f018c227445580c61152229c06308a508660308218843b018410e421b80c2086a091c05f0245047602f811c823f017c08f412180be048208dc05f0235121604384848913021c244408d81020232048c0810121097e042825e84bb021412e42c78d660b1a41ec86310a920de43188368f9f218c3e7473d90b61cf241dc85b10751e7e42d879e8eef216c3bb483390d24d9a39bc8690e6d1ffe43488448fd321a43ff47e78fd21f9a3edc7e90fb51f263f487c8906320cc418482590662092202c84f080920e642788388e8321c43a047df8fbe2132417c7df107d20b63ef882e903f1f7c40f48118fbe20423f8c7df0fe120ae416884a903b20b441e4805909220aa3fec84910391e6642487988f3b21ac3ce469190b21a423f5c8570d211d064288690880b1fac202401b8e82006a39ec73d0035) (q (ReplayFast.packedGroup 6 0x257432889c69da73b4c76bc9bb1dab193c4e34ed38dde1ad438283a5116a194c4e34ecd85ba1a0a765c2eb06f53b2615b8ec383a2099a760c2d507dd3afe1cc8ebb8b061c1275cc10f0a29158e27685629d6b0ad41c283d29d6301843fd929524524a640088c469d57021c26388329d53030c05f4ea78e0612ba752c5810af13a8e24c849d0812458a750d2a50fe93a761ff8e9b88a23a666e880709d2b1354296856d036e16ea749c05f0a5613148bf81229d2349b43ad4e8b8b120632744cdd100dd177630a86628baf177437e85d6889b022c22681a8863f1ac48bb80310bde083a036c3d7032601b2078ce13053e072402e8085006e4aac068874f0ea21cdc92d92d1245a169494e825f0d920c7c19085e9258a0ddc07887d709de20f2708c29f03923842742c4ff0afa16a42b94e7da5221e1273dc17b0e09396601680dd01be11ac72ac6210c4e1ac2726c5f70d61392e35c87049c9308e482144138db21c6a208c41308221ac2722c3a3062538362c384ae9bfb48c46234647881a11020e6c4f70a2506f62d987270f69069e8b685d480e701cc0d381bd039a191c87d47b58ce21c6a323d09120a2035c0cb83e1055e08e4866803926aa37f43a7831d016239140aa41cd834e07340de90fd21220a940cc93b920a1120634f86e884f70bcc18941bd834e01cc7c6823f21f5069e0e68073090206f40d390a107c208e483d82af053e39ec9aa41a7834e09ec73e43b189aa11aa13dc27b1c1a0abc14f83e70c8d09ee0d382af029e0a7c73e83e71c961d3c1d841a7834e09ea1b9c4bf106509ee0e4829f0f6a096c1b9827b1ff9191e725874f1c990dce15783e104720a7c73d935500de00d47ee41a78c8e0a7c9ac874f03924b4412f836f0eaa1e6492d85a5063a383485d82af06e6069a706d3590e9e496c2d2831d053e0724968825f06de0abc7244647855e0a7c1f38e7b029e0ec603780371c1a05dc72a41bd890206f403981cd07623f4c14f81c90f6a096c13b907b047242821d8d0a51cb2064c83c83b10e9e01bc01b864687630a7c0e4925b25a216941d8825e9cb3429414f93b9206d395e36b87270b621c7a723c035094e38660378983a63602323fbc759102213920dec481039a06f403947b58f624b349ac444b8cf61c120dec44b037a41aa225c29f130648d4190911b01ae112c11c90d288970a7c91a832103920214030803926aa1d3c936925b10661cdc08e929d09720fe428e844b0c2211ac8954481839a01cc3fb8e471c3203240658f831f323dac0c782af053e0724042806101ae12041b78e5707960f3c18e87b522fa2fd42608e589caf0f847c84e4987c20f2a70cce191ed63e441f080d7032e0abc14f81c909020dbc72b83ca9c33386411f8e7d00ca0abc85d829f010a018405f84b91c920f549204e7d831e065c81f4bdf879e0f441cc8bde9c930a7c0e4808500c24a648ae92d3266a392270cce7d07ce0abc14f81c9032e035c240836f07960c7470c47f780e61fdc723cf79047e42823fbc1cd1c8e3e4c3fb8f6a9c8f07340398e851c8d3a1e26091f09d0b1fdc73ec23f20c1391e11f911a930706640cb906a839b435c0e68f8913063f8c01a806f0ea24a9413d808a9c1300d4037498380e607347c4805d210a020c76c90d71dae3824859818f037a43b41578983006e40b40c0817f0e0a43cc33d935921ea1d3c15184c11065260e0c7806d00de0f543a7926d0162412c06b89831c8e055271bc58b0e0906f671b874f00de001400381bc9c6f0dc415080b125a2390c00a825e9c1338248714e0d87ce0abc0bd817d0e0a1c947064e09839a3e240398177205a00dc704874f00dd382684280d307d6435c93680b11c8643b41578e0920960f2c0cb8e369c870dc40cc81549c1b0f3c1e88bdf85f6461a5ecc3a5052107360e690e29773071c12d8bdf03d528ae27b87d090e3173426f47eb87f6113a0e6c23f00e701cc0e6910c8c271844233444da54a1e520e6c073039a43ea202c2990c2e198a1f2c4050fd50a0615e916a84a348dc10d41cd80e6390c850407387ca01cc86d90f721323fd40e68f8f006a41640cb81310899073687b829f1fea08f486782771c1901ce1f281cd00e6184c1288bd91fda0a040969050850300d4140806e89eb0bac1ba425184a23fb427a8f8c8b2b129c04642518b2a04bc1288f6a8dcb0c741e54595853216547b58fc504e6383411e90428b2b072414c806104a2035c0418f4d04e6165412d4251839208f41284073839a0f940398613a1223f4c0e4887080e707341f280731c863fb485a84f51f1a184c09890508c2713d47c6829920a200d4037874f07c6020c03081971bfa20cc18e9103098212fc8848e1d220913d614c823d219a09f401f8a2a839b42140e690d687cb01cc27a83e521b6426487b8f8f0c2642dc5dc86e522292ef618487c30fc60f62226c08301ae0a7c0e4806100de1d3c936925b10661cdc08e844d25392ee609690588dcb063c37290588ebb17340d446e581ae020c372803b2222097414f806124da496c419811d253a12e425e851d0c22394488946e5853e0724030806f0e9e49b492d88330e6e047494e84b9097a0fe428e86e48c2743dc0bb9059206204a401b8612803704748be801a8c270f8c30991168dcb18443ae461381860a7c037874f24b6392c94e80b91779) (ReplayFast.packedGroup 6 0x5ee2da85d307320f32078c51d006a035c0cb8e0b023903b635186af0a6e0c741f1853509aa01a4342848301e203b428e813d027e384c1be817d0d361aa40bd812501ae0dbc83e417b879a05ec7314737808a399a332c64b0cc9120e15a80be86fb049428e80d7032e020c70e907d06de0f2c14a82af06fa3fe484484c11fed0df608e917d0eaa0df47a890a91e9d0df6859803700dd03c607683e30d5e1a8c29a86850a6e01a426a813d027e03c415c80be81e31cdc1be8381063a384c70e806909aa049424185d31e9203c22e9c5830315120e180830306fa384c03484d50d361aa4754817d078e1c1485b85d309051cde18e8e131c3a049434d86a907960f3415c82af056a16d438a80f10c9305f473d43e58e8e03ba191c085006e034402f86490c964214955832303921d3c3a88737245a03bc286850b07c903c67e58fcd1f423d2c7eb8fc9213a03c2709c0e1070605942da83cc8ba3034406b8fa081db1abc35185350d0a14dc03484d5027a03b42e88e131f863d2615780be9c270c7435186af0a6e01a429a84d51d520abc15c9045027e3d941f180371c3a417415a904f052a0494348c06f0e9e496c94e861720b5174680d8f9f055e3aa2076c6af0d4614d4342853700d2135409e813f024a02fc14a82b9056a03b480b8f9f20323d4c18e83e31c3a409403486a30d361aa4357817b02fa174401980390076405480f870522ee101c38a803106060f322e8c06f0e9e496c94e8617204503b618e86af0d4614d429b84d500d21a1405f82b505720a541f18e1d027e04941d385d1079a16d438a80ed080703840b240ed8d461abc29b82e701da05ec20140ed9e923f040768fbe88071a6c35490b481db00dc02e92ab03921d3c3a892d124b648b494e86c9064e1f343a587c30faa100c709825f1d6603b40698376880702142f3918f206e192c81c869101a6100c39b5037a06e1a44069850b01dd42d60be87048ba31abc351853507c63874180830307060df41c0836f0d461abc29b80690a6a135409e813f024a02fc14a82b9078e42d435186af0a6e14d426a869b0d5242dc24185d30ba1120e0be8482a16f01a426a840f092e027401850b59e923f1c7e08fbf255607243a792d104be192c7e2918f0ace062a342c6af0d4614d41f1831d016a032c1e887150e321a12859cfa91f7a3e847db8085052e065c06b90a98982422284ec64b231e3f4a844c05f27754206068907d832e055499b811ca0d700f4068806f0e9e1d5c3ac92d124da1ef4408811d0156065c840906b045e41e483e904b212d420683c909704e6072498950799bf20b1424f84a304e614e4848506ba11237e424f84a30a724212830c05b006119a63ff926d25a2034408e80ab015a065c84e906104be19a40e4861104564202830c64b231e4262825c1c704ee4c4a818d03105ea410e1e583cd057a16c481fc7270e3540c61b6902f8da240b639691b0a04317cc7f1c6dd0d613f76265861508a13cd62678f349f3b0bcc1d183149f370e1415a83ca9f330e148d14f938da60d2c3744f9185ca1f927c4c58f014206327c1c8730bce214a7a6c5890bb13d1616a83f69daf0d9c3d249c982020c524d5c1fb06250d6e084835b0629262e2c2870492df1614289494189fe15d243dc43123390d161a2887b13550d161a289c9128225bc395834513920b1c29e898a9283163476b89411e8710cc7a0c5131e7b1aac8ce4f3989f21f4279bc2b507a13cc63598f309e6b103c2334f3381420a4a798c72b0e093cbe02a84ad1e5b10242204f29a3621a7c3054f258afe13e428a4345868a3b5a2b2c59d0ac93c8e27c85189e430eac1bc4f1f84120c6278dc35b06353bd62c080a102c2062a1a2c34512813b5639982e10cfd0d1643d89ab068a15242a1896f1316272e21989c789ee145a4ddc4330a3521ee2c489090b1221ec39886870196069a4cfc07d0295242639885de91a70ba41d6832688171aac305919d00b6102c22048978b0a205e27b851486f710e4306434581ce3c6c4d5837b133e225c469881712120d14493c7d705ca33ba40bc5890de60e6440b896f0d6e22d240bc9c713961af404180870ac613b441182e510c2205c18686e30a1e078c300841b0c1e26ea477c6df0679225e087810112de153444b437b86f613e427f896f0a7e262a45ac7310e090dee78d89ab0afa1bc4073837b0aea3b544dd86b50e6205bc382437b8afa1bc44e389cb0d7a16442d4898b06f621cc38788b512120eac4938735234a1adc29f896e916b271c4e585910d7a0dec439870f074e15f437889c713960e640b0838b0d360bec38288ef0e6a0eb4493437b8b5615f43e187d5068a24240b088b4868b271c4e58083010a0dec978837905d623bc1d383ab11a6249c1a283a30e6a25760dc83f0916b21ec1cc8ef50716461c15a80bf1dbe469c0c4895d012a22d277ac2e705ea3bd278dcf1b0a9225ba78ec5831e313c6e081854f112d3c660b085749e2f10cc8ce4f158be200c2786c6ff0cf93c2e2cb85609e0701f423b4efb8e6648aa77cc2b5079d3bde3998704938f1c944e34ef58616234a779c10d0a313bc62f885ef00613bb627c85729dd31ad43824ee7859a4a4a45ac65911693b961cb87049dc719cc05f4ee1a5da0f6a76fc1b7017d3b7608783189db3040c28a4ed384060c4a4e3ced30b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x40a21a8c35113121d1c7b7836b06ae02cc0e09041027201a48388067209a1b849ac90730eae186440e863e9edf0d9c4c4474793120d9c1a8852706ae04c44c48f6f112614f4446835500d2163403390f100ca1e0435980b910fe0c8489683d107961c8c3a34f6f86d626221abc06900ca3dbc2938f9686a301a42998989017226048318f8b20da0d4448e8f85111e0d5c1e88f9511cd3e160598065024a06940e08f8486a301947b7836906a2223c473812f1f2a0f8c7c2506d93120d9c034853320c626544c089890172247486790d7111e0d5c1e888e7075a41b286bc0b3024a06940e09040a19f01a4299898906d604c44474f8b80d214cc4ca80b900ce01947c5904d0262223c1b48357123a0f4447383ad21dd418e36680729313433c034853300ce449483190e70a4e1b9c36789890c3244a2867c0bb00d2433c39185c10b7e1b44869c4ff0a6d433e05d86e91eaa40a636685c0826704bc7b34129825204cc7ac8065024e3d9a099c12900ca3dfa094c129025a04cc80e4129a05204a481d50cd843a48dc09150cb873e07027cac0651ede0c847ca50bb8172019c19c86d3067e3d4417d83cea16f0eb48ef90b587b242ce3f388789f130e947c450ad8b0605840c350ab83c60afc12250a98746451a84ec06721370bcc19f509986d637da843c5ed0c6942163aa87f9089e00240375081853221b23a2c745188d41ee0cb819923ad41e635586af03c141ae136826720bb0bec82dc397071541660e29055854e311a829c4df1c5f38bc40550518092030403f480389761284242841d0fda200a827d17908cd412e26b84668f6b1c943da5045816e02d438c8678a08712b4434c409092915b636c871c84a715b40b2415586e209cc4348155000a005412948698f22499c99a876110d2001c04550398732451a81bc55b02b5094e14b8252a063065c06b8122a04f1404812c4170d61408e2b785388f67065c06b81270f65407e02b860ca037134c20b8496a03316c480bc7270ba9405637983930e093fe633586d50e353fde27b86df0d613f3636f853486930d247ce4fc98bda4672796c60b233a016c7964fc38dbe14c27dfc2f901fa0c627c7c031227203ec28a4f8d8b2e15727bec3a501420a3a7bdc427086e00c27bcc3ad07b53dde86a90e30c9643aa172c2e5061137f66fe80708f531b543d44f7388fa44ca7b8c58f09653db636b85ba9ed7080c3054dcf8db6373a7b2c85f0f863aca40cc47d0ab91b2e36591be8f931f2440c4f6389f215e27b0c72b1ea93a762618e9c9ebf46b443a474b864e1d2c4334f5d8b2e157a425c03500de4c6c4254f5b8d820bb41858c7f064d3d5e36082ed0752475a7aac6d10dd13d4e41e88749e8b0e747a24f518e5e1ba27a7d23302353d2e0ee81df0d613d2637f86fb0dea0c0435881df230d3ae606b90889d13125c24e8581128139ee15281a12531399e06282870145398e361870c9c930aac14281d104c93846026807e9c171cc433f486f90de21725e3c4ff1e31215e2c484f71d711fa625184a11f611d1e1cc87048d233a24227468582623e7a334d18d0abd1226034853288f7135c38d437d81863eda173c64b1799097e01a84a30119094e13982e681e3015c089400d863a0f8c351800d01e20bd41b68253038202d412f42e781164bcc98942778c5608aa12fc07307a1094e18e83e30d460034818417b8e5a1c12078c3cb208603b605a81c08113065c06b815480e71c8c8d8400d8d461abc1f1831d027e04f429a853709aa01a43428e1d1c26120c076808902f6463c039800d1ef23d547ba8f7d007a0a8c32580f105ce0ae41578f731eee07241398bc7012503c62518f7a801b049409f813d0d5e1a8c29a85370d0a0c741f18e1d1c2603b4044817b09aa01a4241918f00e6003428e819701ae04743bf925902ae03c401e82531eb503c618e83e301e2065c06b811d06461dfa129c19701ae02047ab8f5f0546131c84440f189aa01a424180f11eb6128c7ae40f181ae065c040908106de0f2c14a82af01e23e3423d908881e304743bf92a50102022c844827308f63e3a006c4d500d2120c7b58f531ee23d8c7b0803d1eda131c32582a3094602343ad92d10fd2121c244800d00323aac0a8825e80e71a8c3578537063a0f8c29a84d500d21a14241813d1c2603b4044817b231e049401a807301e2094c334837d006a416442b82771c9119a601a837d20a1094e01a86a30d5e14dc18e85351c3a463c129905520a21304251806f0ba74ddc270425384e605f601a885681e31a1435786a30a6a14dc076807302fa00d418e83e31c3a13540348483024a0a5415c82af01e241748228691209d03c601a812501e2094c3af40f1806a022c139905280e703b401a86a30d5e14dc29a8685063a04f4092807301e20df62518e1886474a9404642e78d5e1a8c29a853702fb01a426a80be81e303c401a83e31c3a135403484831c2602240bd918f0a3a409c84890ab054601bc3a787570eb24b443de881105ce0f441e5870706de0c040be906b047219a2173d09105460abc83c909880e70c74092813d0d5e1a8c29a85370d0a03b407883e31c3a135403484831c2602240bd918f08920b9c1be83cb05720abc84985d3204e42ac19180728ba742b4843909b0c9638421bec4d500d206cc2df83c7017d05f6848904b20f5) (ReplayFast.packedGroup 6 0x4c5e37993170de60e942c78f31256e4c6639892d8a62f02841d2858f09a63cc475192b69deb3bd496d86f3074a163c392921d1dce1a0a96dc4d3093a10243b64ba5a5b62e92449c5e70d7e224a8e6d1cd09e94c362c38184a3670eac8ec91b309e94c2e8da8562a3e71cac983867c9d9b33bc8f991d888274c1c3928721056a3b34209530789a60adc97c530183be09b405e849d25ff105c204919c83bf077c0e8860aa5f309b4017849ca5ef140c01852f58a9234a2979d1cf0e194bbe2188fc8a357179c8d552eb90be1b8a973d02709394b8624e802909054b6e3278ba29aeb165c2cc8d74a4bf152c92f52d985b21a0a96bc5431a014b562768f8ca59300c418192bb8a061ac295bcbab0a922eda90ec7b50e4a4872959d2b31bc54ad68e38f9107b94ace2cb8dd2a55b193c66e52438e4a1c7c90ec6930e0945ce3278ba8a29b134c8b942dba29a0e9415a82daa29b009c05c826c85b709b405f81d105b60a4a887c48f092248748874c6d8c9e31b2887d24301420e942c086f1031606242ba80df0d32453494b8731255a443c958c0ff03814ab61d2929da55a4a7290ec491091e490c05083a502be4ab4136929d05564872957cecb239a3aca390c7250e414ab601381d11dce0a4a921c0a1074a1604378826102c2098c4e481890aea037c34c86a10d5e4534921929720b61c9439884830382019c1e8813d067d4aae2f3865d0c994a9e1d58c8ea5470744306529d84da4a6e05c8030a52f0e7477b5293887a082c306524381660264921529185ba45ca947c43d096d4a2e0f1830ca5130eac962528783fe183a941c5491a654a062a48d3ca4ff152429e9124a4f707fc3055279997e49d63278cc0a4e3193c68c526f80fa050a935c6cd0e3d49862a4853d1a35497e29e8a4e94db150c5365243a21e00c290ec1fd0525443e25b805b05af0b5c149507d9b16193c6c7507384c202fa820d3050e1940de5c9864f17293fde4a2864f12793d362a48b7e9deb233c32788d49d2f056484e415585360552738c1951ce13a262698e8890070ff44014e7b80c239ea749c19f1d25177626585dc9cb3135c72c4e8f807e443a746c19b206d3a0e35b8ff69d0306cc7a64e4f855e4e8a5e3c0d720f91596278856493930e6477a448b8986122a262c063098921162c19242907f15fc90e4781874627223bec89720811de601e808c8edb163c839435b87360d6a13bc2bb04ed1dae1d691de8ed3160c5e3414f829e20fa31cc0830de2021c747918f1d1a0214741930b1d024eb474b86a50d3a18e20acc6f3004e02e41368025241e49c4032876b0ed2035c034877900521bc405d849d0efa130c0ac80670eda0a6437788450f02170c28e8197011e393c1e9520b85ea482a144c2b5051149763968f54869304041a44ff98e4a3fe28dcc7232371450e1599142a4af48e492780a29e33126424b802f082a3c641355251847e1a02927c0210046491e13380bd092d491630d8744a48705842bb524182c248f62ba86af230d48ee04180851d9548e605a80b704ce00bc24b523189b248ae15b80be8c73186c31c8344a44f3c2c4d052238d460e22910c1b91e9948760b0917aa4370bec19d52198d9e46ea906c6a12361482e1ca83889d373a6c10c52058d5a18d2900c6af067d476e17a83950715475e13882568e8b3a6c3a251bf89b21c642df51a18b0a1452142d187050a21528cac52d2419094e0718252a31b01940608280a31748dc090517b89f215d28bac5f5006145ce3998682a2d7075c8d0516581c615c40b2441f808e180c20f4413879e104c1e5516389a215bc2df515f8b120e9445a5159839e08aa878c1b1073e1ca41f84d918cb213824c0c5410a8a151c6c8496b930225ac2a189689303152429f8980912743c43714073912601a429e8549111e226c0398532a0ab186c82a51538b1614628a3c6990d2614ea144c37f051144fe18e8f9aa08301a429980bb1e4a41042df513581a2149c08e512d833e14ac08e512b9e4a1102894c581096539ce0c88e72a24b12244c851198b1a205a88bd19d222b1aac28c51138c320a64758845500260064840511180d2019c36d8634908b164405d806900ca00a401286a70d3a1bc43b59347241e14ec295884512fd39ce0968e7300dd443e13e8092a21b1cc42ed510984aa44da882c06922071aac34f853aa20348ec0474775a5b61dd287fc1c910d921be14f929c8f7321bc8ec479d8f3a1ee287ed2d3188d056603281590ee943ee0978191035943de95c91c6a1eb009400e86b90d6e044a0acc0bb00ca00a49a381590ef943ce0b082fb071543c63a0885ca1df1fe494a917d2532003c08e50ed8bda182a86dc6ab0d3e14da854c6b92151435e15293b88e8f1b6c3a350158e66405231bc7c3061918ce31b869f0c65434e0098454a19f1c9438250bb8e4a3ba2856c6bd0e15427639991a4a0e7028425b5071838a4202836c3ab23ed41361cc83ce890b0ffc2424eb9832e3ae2820c6d70e8d40a63e18308825302cc09281c102513e5e6fb90ba9d3700640038e9a9f2b0e64856412980ca04a27c5c39f23953a86750808c84274d543a7821310653e161b58c229edf01a40328474977b1b4c1a5909c93130ba45de481d927214f449a435186a201ce1ab8073017601a42e090d30b7d1d1e034863f89ee14da1abc0bb0da2)) (q (ReplayFast.packedGroup 6 0x3df29ded3b726b615246af53bb8ca2355a9dbc2db276b0b647be53b396aa195c6f653b1a5fe4dc424e53af8a9230929d6c64f17614eae2c385d48d931a4c34b862e8bcf179c17486c90e814ea61718686a74f194c6d153a199822ba63298ae89e2b183c305843d1e294e7e3298b2aa5234a44341539d857e1a1a591cb2326f6195c6cb4b2396464e6e3278b26a64f4c9c3435333a6661a1a98fc3990b024d342478161248215d435586af10aa0e2c30682b5087a4c7c1335399804e120a9cbc6ad10a94e566fa93938ca62d629c6c2fb0dba0cfa9c5c5e103c6182a9c4c6d123d14e1e356919ca21f1ad421884b7233a183c355869f00a60c7a743d10f1d0e4e1a9bfc6f326fd4e1e2478581269a058492085750d5e0e641c582b504ce008498fc027263e120a9bfc39902c24dfa98fc09703124c7c0c54bb18ca62d3255ec65316852aee55d8abd0cae2ec29c2c1a307b9313e1718c4e9577193c3298abaa7071b3438d534b8d7e4d2a887d10f24814df60f3925785d20c228ddc6a3237549062c183992481409620a9024a49f1bf433e52478ca2194c58c4f198e5619f255ad0ed0c6608b434044938a7e15246d641dd8ca6194455a413da48e493c92b916b1e320e640b08189017a124c8bc8575031646a40ee86a1022604f40d8937ca6ff15d434c8704a6fb0cfc1e8537b8c9e194c591510f9d0e491c8878d6796262c5e6b386570caa2c5a6b3cb4b0cb2359a9bacb550cb235ba9b9c72b26e3134c33e4b138ca2193c3298b12a6df376c9b6c6571689491e015802d248d443e92792ff092e077c8bc4b8b957a19645c54e879d0e443a654c65119514dae328864f1a8d4da616c828ca6cf0afc14652239f86488a9b2c651195d488e29883d124452e9616c8ba4a6c7357c6ed86551ac5357e328864f1abd4d7e9a18deca6b719443278d689e5b00b420b8f2d1ef646743078417041600c29abd2ff092d4d4632e870ca69f134c341534d8a0e058c2ba534b8c761b8a8f3d1e70a1d4d2632a8d48a68b0b6434353438caa35ba99ac6db0c5d4c0620784cf092d4ac66d8923d8c9e36b28f9c46f009e11d2887c3970de6160c0b08575247a1a64283841504c64a5c77284970e6202dc8bc809b03164ac40c44e87872e160416d92409c07380c43c4ba583fe0a324bac4ed112520c63278ddc882714fc6d842e58c9e2e4a16dd10f05b64c041318ef485b7443c05082e501060204418930710460b6c20991f31df205947e88fd71faa1c244be89d3174a275a418d10f05ca25d44188e87268525d699a8974a687193c4b64ee58de63b9299cd1390a254cc637786d70d614be605a80b725f131b6636910d262e162c1319321a272144c28a8409256f03ec01849d18b16274294ec2d90d0144362c5843b013e12da839c68b0e1d40de016849c9de716646d34ecb8812144a636c58b09f21244247857518da0e94050815f253a162c21d8ef29b8b1c8c9354c6d891e124463684f90fa2162c7fb89d18872144a4c6c98d0b322742636c16304c6162c8398031013225c621d84b6904700ac016826d0f8f02f424e468f829a3b2a2e7c02d0046044a172d10f0d1e4c1c05083a5231e093423c841305b64434172882312e24c042e78c6d0f8e193c93c8d9b1b160eac35e859709ea4c1438745cf9b46173c6c34971a60247cc4b88da090474c0481b42e5a21e0e94050868f221a463c172882326023712411d301074a028488682e50c9e463c8f988231bb944362c78ea3221a02f40d9826d004200ac0b2811303150b9695b918f26720b928dac54919c10b9616d841326420e9405082db05ca093423c933123e632546f183ab25aa46d427a5331a3e637d2990d1f319d90b961268c8119b2375417583ab06ea1f5c99882e4a56f02841d2858f23e64adc5db8ea326424d0605e8da885b702841d2858f05ba1ccc8a68293093a0b6c01683f3036203c499fc16503154c5e0149316a67b068c1ed417b8d6605ea96dc50100614a4615f83dc8d1f443c131858f231e3bd434788311d0e193c92181851b15490e2a185331af13a1e8c78dc58a92193c2c781850a7e14cc6d64ba58b1e193c2a481851bbd20c61d2858f0de63cc441889718c9e3662418d2db0de6193c1d2858f1e62463c411931d1bb9208e29e85331b751f1e3278d848d1f443c96d858f074a028492182631dea1bcc7988ba5231e11e46e293351b46368494885cf9b2e163c24f92790b9e06146c745cf8d7a25c42cb88231e163e340a6868f0316062407381a306161f043e3913b10623a1c2e7482390462094430887723b21dac31d8c0b25c2367299ac58f231e061499a93398a9214fc2998db0a66b0e942c786f31e624c6698c8de29d0f1c3c38582a9075e3a1a98cc53d0a6637026e2d2db0b1e0e943798f311b0e374c2a493191b894cc60f1932b85b20a4a991c6c7075a1c32990c1890366153450252e1844e18ca921c6f3248648741c2849d25c2062c0c4802d00464c7e0d78112974b098c77a8ba4a637039c0a6818a9deb163c1d286f30d6a1c1405092970e621db42158ef5262f02ec24e52b7a56e2e5277ac58f085610f424e8031016e05740c5818901e607025d2c6f301420e942c79037174a4c5c3278ef5176a3cc45d986bd263615245d4931d8e6219f298dc4790cb6134c7518ba925aa165c41288770e15) (q (ReplayFast.packedGroup 6 0x19445d553f58172099a9f9d3f313fe151c5cc53f38a9e150c4fe53f1873246440c3818b004206d405153efa5360e2a9f6c9f10a8a2cda9f5c54f0a86293a9f4c399253600c40ae9190a7cf29442a38d12907f1bcc1cc858d217620fa9f2c0b70b75430e861912f0b9a4312861c5c90b8e430a94dc301060600c28d4c38b0d461ca41de91a9071a0adc38e471382c20e649c184910e261c547a4929b2351467e077922f035120fe2c6919f09f220fc0b0857909a2144c21c93e38812125a9f0d3e10ca2194c58d53e196ae19646b8519fa33e16341cc86f3279a10e421993e11e62491a9f0d3750ca24f7e2a1854f19ea474452553758a9e4ed48e88a56a48f491c9ba53b18b1a4ec29eec6dd044e17b431853cd8b1a3d029cbcb3d0cb2356285ad0b50e194e4e2f885ed209d4a2e8ce93970c1d490e073928aa33f4e4c8cf92431623194c3288b10a70f18d431884d708c9490e18389ad168a490c21c93870b1a0e6435a86f3087212d404e919d0c1e1aac34f885502ba0c7a9c9d393276713442df5393860e1f1a9c1c6b520714dbe2198fc8a4830bec1e2838a827b160c920931f0279490e32c8d629d97102424d4b178e464e0a3e3c2db030a3b2c3e3939327991f1e9c98ecb09361f1c97f8b16a21b355432a8db89d97443492187c705b64e4c76593b327ba162c9b7854f0a2a1f440818a56a7bb3b2c9d984f726de150c6dc865716694ec6081851aa4874e4c9d8872527260b6c21c876d08724dcc92153db8caa376a9ecc659160d4f5e65a865915e94f266b1865916894f1621c919ca76b150c68c53ad8cae2bd29bdc6f327914dce2f8919ca21f16142ea47c7a21e0b6c3e38ecb27893bce2cb8ef29d97162c9b9849d082a3b2a887c2db0afe1f1c27c8ecb221e4dcc24b510f85b615fc3e384f90e561adc3e88ee526f6193c9ea4c6d875a0b3a0c2c58503091f1e9c987c718da126c97f935a8f8f4e4c63682db0f8e1adc392858b1dca4ec49d647c78f8e443616d9393221a162c98b93b48f8f0b6c63693930f8e193c16d84fd0d5e0b6c9c98c6d0b164c5c3798bb1221e4f463298b088f8f4eb492183010f8d4ede36e85f50d611f1e1cc858b08721f1c28c84b702da461a4b8c58b013a25c28c8d18723220e2a921c399276e162c98b843925fe1f1c9e884b7093a0bec04e9242a7a30e642c5843925fe1f1c25b849d230e02740ae9178a76f1adc2c5901498db4e4c63682db09361634017931700464c82636c64f18d94ed69908263276931b616d93b718d94efe3929038a22f040c88b4c6d85b64efc63693b4a77f4e4c16d93d1277e10bc9eac65316054f4e8e88d14a77f162c8c793bf15794f461cc858b087212dc28986ab0d5e0dec42a816d0a354f3e2c584391e811f1e97f87c71f194f2617d8e82a77f150c289846f09ee34529dbc58b03094eae02c8442a73f039c8e35393907e0b6a9c2c5f103e6182a9bdc439254713e42bf8512a4471b6c358514d8c9e339a899c4d30d012fee3288bfa9d0f19446a84b138afe13e4420c05b00ae146216dce8716260b6c420913327923682899cb1305b63a1c420918f27621cc46c785430a6635f2420cb1305b6365c9db8657164d0b6e74382db2792210489982db0e561acc2c78ee4a2670b6c74393c486cf0d9c17082429a8f1acc37982fb0da61ac216dce8705b6351c97f849d05c245327c6d2a304cd2106589937a85b70b6c3928e8727620b6c5898e8710824e4c9bd48418e4a4f3a3a4c7490dc50b6e7438d4705b61cc49d842db9d0e351c9c2884105b52c7e3298b289083463c2f68ab5233a134c215849c85b74e7c5898e87231e11e416d92ff2762127437f80bd0ca62c845928b1f0b2e3cb44398821108244cc7c692ab163a13a41269222a73f2c4c16d939ea70b4bfc24d4d478c9e351a90ec65b057e1a0a6a3d21d0e622c4c32893ab1a8d4876327921ca5ab0bec1c84989875a2622921c0bd091a00c41e88303071148767438b13231e36649218d8a9deb0afc9c24b139d0e3bd439293b11626163c7438ef516264c5c9df86f307324872589cb131d0e3bd439292d5162d2c4e5898e871dea1c949d853c7882a14c2589ce871dea2c4c9e39317277f127420493bf0ce647e405f53bf8e4a4efc38d53c78e4a1ed49dfc693207147e62c791f8a7273a1c98b86f3072e163c9df921d1dcd2c4e7438ef50e4a12649a782d916253bd674393c71de94c669e58dc89deb3a1c98c873127623bd498c93930e624eac58b5393a7264c629e1c5890ba94c6677a8e87276e463c9e892ff09364f0c98c52a38be24a8a9e1d3c325e94f469d9854926dd4f3e9b88498a76f3a1c9db93cd8932134c94e53cb8caa356277acef51d0e4f1a9e4d2ff26e612729e3c72b0d664f1481cc6f320714f169b984989deb3a1c77a873127623bd49e2873127562c4a9e2cef527271cc4743939325b2134c0508ea2a77b0b641fa53938e624b5624c82d9269d3bd674393bd1dea463c97f849d09a62ad49c98479278a2cfc96a8653168d4b5696a8597104a21dc796865316a54f168c785490ca615344f491c516014e4e97f849b2726463c2a48d2d278710c42374f2d8cba1b0c3854ef5a77a3a1c98b82db093600bc79642db872e3a1c77a82db014207dc14853bda77a4eb42a4864f15792cfe3298b3ea78319445c353bf85b6) (ReplayFast.packedGroup 6 0x166453e4d3985d227325dec58302c23c745d3d3df0af127368ee89ad9f220c2a4c6c42f276125ce269902509391fce03487f2929b16340b08f62919b0d846fb483f8d0e08ec23847a5882211aa3c0c5350a6e13542df42db830e0624028811283bb34042a28a4c827b1bcc1cc813d0b060b6c0ee45779a26150452842db827a05841cc82f52805077679882da827b0e6437981dd203e15dc09e8b8a8aef1bcc1cc81dd21760bd4a018171174d11f60d289e6871b140499841dd8aee077437082db071a2c440ee86e105b615dc23e838d8b1e10c41c6447d83ba1b8416d8577107e11f45de854912e511f641f839903ba1b8416d82f5041a15dc5de9403004e00a40a693f524160e9c9cb847d0a9225ea23ec5970a9247dc4a6887308fa2084785435d85ea07e61af878083bb15dc09e81dd03f22eac4d68bbc83f307742bb813d06ba10c49c18b1f03f2273416d435d83ba491c2bb883f027a1cac163898d177a2e5429e8b9c83f31cbc0fc41dd8aee04f40ee835d163e1e9416d89b11e291e969c184310e5e46742f885ef0f4a23321aecb1103bb34e40ee93830e5e0d720eecd3903ba0d7616d82f52421077669c813d03ba0e6437982f506ba0c4c18a885502e23cc269cc577027a34e42c78431163e07e416d838d895e4c5c5de41f987324a2c8ce860f02ba17bc1c6928f03f22e5c1a84d39a48e04f40ee839905ea34e25dec39905ea08349479411233a2ef43054ed389a2126269cc3611da52ef60ae9324915b140435845779a722ef42bb82db115a26b478a48ad9a722ef42bb82db1e2a194c4564d399a722ef42bb82db107e24cc78a4d39977a15dc16d8d390a9227364e68f149a732ef469c4f1587320bd4a01815d041a4a3c8ce860b0856453a69cc54927a115de2bb8b10962b48b43fa4577907e4fe45de9281272e0e6441f8bbd05b60bd4106857702ba053437993e10b2e3d7441288771e5a34e458a92609a73152469c4b158bda1ad436d91110d62140458a4bbd87321bcca098afa8f4b50141cc82f5230e05740fc878f1e2a0d2c01387a483f307e45de914e95f73d4457d865319f52ef65de87a49ea319449ec4b158882453c30647a580624fd405c83d124150836085820d063104f641f8399060e0b6c7c1872f27062c540b08583235204f47a8919127e2008401587a502253d462c1816107321abc35183030af23d442688369092e008c08993e8962b2c5441f830705b63e0c3979383282e46ac163865927f214f459a51ab8ca22c5641f830705b63e0ca0b91ff0e5e4e0c58a8d49058e507a3d2c3690f492c563979383073246ec0a687a123d64f849cb93f92802194c7ae84ed0d8e0ba48d58b14a84301540c54f839f06418c16d541f8a7a35527c1c2db07321bcc7c1941d8b063cc2a0dcf7b23393e0e16d87a10de60e6416d8f310b1e506ca0b883f23da4f849cb93f928021944329859709da0ba43638ae7162a3e0c3b5541ba82e506c16d498d931a0d42a0dc83f07321bcc798858f23da4f849cb93f927ae5004276859705d21b1c3b588730f86214c9c592569e6f461c79b838aa8331b0c68b51bba376500aa0bcb1105b650561cc86f32827163c79851a9877a46a27c6c4d1092d15de8c3838b056a3e3209ec1610b0604f42bb53358bda4cd2a08d40325160c041818f7aa80f19c433e42db85b6501c923540f88be11d2a06c2210c69502e1a9833ea80f0b6ca03854916214cd622f9334a8131b7422f8634a1e30d948785407907e4fe2a00d4010cb21944568540197fa194c56353f9a7f219643288b26a7f335243298b0c971707745c553e9830e062c06180a29f1b3e341338021005e11029e4c04f04893f8e35a85ed1fc54e5e9cb86510ca62c3a7aec4ed1eb92c4658893c8a79b0814307528f8be217bc9f451058b6a1da216dc2db0de60e6480fc58f21753d36215860c908b211452c4b3f8a92153452842db8b1e1ad480a82da963f163c04e928e908b152c6954713967e374a21ec2e90d820c921c6c15d02c217c42f7917927f24fa216dc71307320b6c215843d108a0e347a6860b10aa1abc351843d08562c7a7a6c6ad0be246421c6c39907160e3418093f4963f1ad437986b107024a6c05c8bde908b1c4c16d843d086210ac0b0815d108a2c7c0f9894527d12c7e78a91050c152ace58f8da0908b16fc05d93cd22f11c565bd8f4d16ed0b6e1cc928b0b1e20fc16d9163095d0b6e0ae858f0d6a1bcc16d84b5013a467430786ab0d5a1a7c882831e8e274e0c2c7883f07322acc0b0884528021c541c586af0d5a0c0c2bc8713013a10f480f818aa803163c559883f108a0e640b085c1263e10f42478ea50a0e02ec21580310d5e500298fc48f095d211698f8844a7bf13442e04945928a194c4534ab3956620fc21892d7a7be498496b8d0ca80b077c9fa53f7a5360e229efcd0527be34aa9fad3f527d14f7e29f8d12a79b07cc78a4ab38b1e0e6437990bb0b1e20fc2de82db095d20fe37983990b1a3cc49e6843f086610b42c68399107e0bd4087831903f24fa449c8947102e150c49a48cd919a4fa241fc83f279a10cc21c93f715664f7c5c65403a32250060ef91869567196455953ff8a862de29fec49927f713442698b16974f080c18c4b9f93ee15145bc4b97972e2e9c2c98b9e972f16642cb8b96a7f316fc88253f79712)))) (q (q (ReplayFast.packedGroup 6 0x480c15f94d3088217bc30594d583c6262638a944f1a1e2624a1d54d385a21bf4011820521da52ec927904b28f1480e37e9202a9a31ad4a67d4a90279533646189171292238449c94cb875a3c5417485c90f89532603b80cc903b207449954c78be207dc30554c5a582530431841df83be09b2a61c6ad0d3e324aa60c66f04d952fe33d8ab481e306340c480db01e14476a21911ca87f510ca1f54bd80b2044aa5dc67d09b219e2a3dd47b19e152e62f8860aa7df00c40ae93ee915b1b7c45654b781e60392a5ac29105260b3413652f387564bcc75954b39266152449c54b18a9e3512a57cc9b295b14fc64e54ab8b5225029f6d3ed168d48be91780ee95cf1944573534fa69e023aa54c6f3294f0e6445a54a582063c92a51c27107b1528632c865318c1527e13884f4a93b19643298cb4a5771b6c95d549b8dfe0632a4cd45d0d01525e1d683ab158152561d58376a86b057ca1a42ab855609a2a49c05b233916560208594a9230bd418a5311a6220622a47c4090061312e62885491895523608e800f1065522e068811ca91328b42a48a26a90f0ad413654858c96096aa41d347011d1f163e28308a90304040a3547f857a19e2a3ec4d508cd519ea338b5891a71b1c469547b99320ea461b54798a664b5aa3bc3ab07b551d624884aea8e745e401880b9223951c68258680a8df160c283815f28d651b67c68578a8d7160ca1e8575092e057c8bc4c7fa4ae31fc469534fa69e1262a1dcbe517d215245f753eb84aa50ea67ecd3d0ca233f2624c6dd24121ac25e7cbcf18912efe1d58bbea7cf4fac9f35469816a0f3aa33cdf504aa3262a32c6df2575518e30586ad0bde17c418c946181f200c2580cb010a922bf2a2fc2f705f200c2904c2fd241150e603380b92871517605a80b70cf1516e27f943ca8b350cc42253618dbe11042038530a4130bfc018511d8cf21a027dfc67f2412023a73acb3f149a153c6824d83827239d2624cc4907662f826bad11d0b9a42e2686cd751b0521164228d0c99270f3c19d49b587561c3c9828378934b3efc18c82f70061241664a865d192524064da89a50b26265247fc8ff120a14f4480497b92f614f44ca4a47a6c2291aa2bc97b13aa15244da544d8b1a3e3a45ac5891169343e6a0944d1a1d515636f833ea8a702847b8545182020c6a5e2c3ab075a2f125e1c5491785513e6528c9b0a92327aa26c5491a59512e0d985d6a4bf0eac1ba4a35875228d26c1cd770b3a360a53eca7d1516167453f41dda4be0772a24ca930b262a225eacc3d07662f525e7c3ad07562f3aa23c7cf10e9511606e80df0d61510e05b81c0835f06bc05f54418b1e12d2a1fc165030550f62c18572a8773acc1d591cc9ecb0bac1748bc88d173d948ec455d8d161572a1cc3cf067150d6283857490ab0e6442a8312948f291c6615361a86a14fca1a854d147516ae09e85890b5616ce39a91ae8b5704f42c483990b660bec2d587310bbe17540db936102d24644013916ca86f135423a542da85a14fc2a68a848b570bec2d554359976151c51c5429a852342a9cccd0d14b2150468d4ea39d4645a2523cccf0a82291a2d9c13d0b120e6439890390bbe175434d85ab0b663cdc0b4936189663a8e751848d22e116ce09e873120721a6c2d581b70d260e641e385b326c24e640b49168a8672bf42a689dea863342c2a68a56a85f50bc29f854d13c950be58e854713c550b66be854714ed509e79c9426a7330e2c8c89399230d50a6a148a56a8571b6c31854298a82346259bcb29166e15044f854278b1210bc3e8851b09f612dc257817722e2175aa12c1610af1508e05a83d08e8716241cc8742a83f17542ef85b31dbd11a62038468a82f092470882428e871bcc3a1435986b23bea725c13d0e620e642c486f31c9550569cb8312a8230eb41ec540d90ea4c8aa05c5a90ed116ae09e8731073205842d58027232116ae2c4839902c24dfc1c59187234e16ac2414e03875a380c991502d8d9e40b28e4c0b70b850f1e1e386730e3905ee09e83990b121bcc0bd4f638b1a14525c3ca9513df151c6d6413d93de04f455e89ef1ec604f45c38ded0a92150c2a78d971b72474455051c18a86502a5c3d1c1170e27bc09e91c923a2194c2a789eaa3932e1c4f7813d0ca647228e0cb8713de04f432991c0a817153c54054058926500e2a18d78970f04f44f78f6317612c6e32a8b8687ef195458d42d38e660b4c1fb54018db61ac48bac5f322e9498621784aea35717d4a0649ef93de46aa59ac161071527be93085430a9e15243278657166a27bc8e88b26a7eb20443cd53f1940a47445ca53df869a4bf639992fca7b3150c2a48b1ca7a30e640b08f36a737069408c903aa72f07c4100803090ab21540b38314a707117431a52619ec604f4930928e907b0ba4363883ca6db0d9477d533188be11ba992c6df28154c5e28085f3244533963298ce4a51f2d343298deca5174bec26f52818e4a19ac33e52118cae4842930c6571ec648463278b54a4170b8c34051ff8cae4e6a8f5c54d0a7e29fa8ddc23d06311f263e4850e957b2af46ed51ab8c9e4db2402cbf5100a168a334c6c509e21674334870ea35330741d68dc6a03f16743b54f9185d203ac1854f83829a061a7b1c13d282a359a7a8c58d03993cb61b586e6849f165c1274f158ed6473c92b4a7d8b2e) (q (ReplayFast.packedGroup 6 0x42148be8851002e00143484eb981063ae295bc04d23c949ae366871b057a49aa925c04b00fd26ae1d089aaa22f46749c28f7aa2230e84382510380b21102770cee10dc5413e39386ef0e093b8e3388ee29f1f0ac49d143c1878202fa4d6c9ad28ed3dae999867c989717b47b54b3f80fa051a47dd2f51a1520762cb91de82bf015402c818281e31ad407883a30406182c35586a50d5a1a7c2f788b5041a0c6407c810f272614dc40e946281e303c40af81a7874a02840ff932a82bf1ad40af8731295247f4343867d057e196c0d38917128e252447d86bd075642d20d3c0f10b1e057c398868705c61cc40d3415f81e22c7c2c79385027a47f40af843907ba183c8ce81e30d561ab434f851901f600c405c83cf1f1e53320afc15f189624cc59f8946989703c458f858f270a312c7e4919d0bde413c88190db006250d498f85c0a20703c42c78c4b1f924b5c8ce85ef209e440c8b884aea09f3cd42574c4b81e210ac62585ed0d3e1aac96b8fc38a6e51f429a47158e2a513c6878f152875312e30581e302be04f48fe8c4a9f1f0cf411783429df74824a324c4b8e2a513c687884528b250c49f58c4a82bf03c42c7815f0872445a0afc94501e22c7c9c28efb233a1aac35685ef02be3bec7c7919c9df703c458f938508563bec35586ad1f86057e01880f302be03927e1cefb1f1f1a7c355878125ad3c36168866f0d013bee0788b1f270a10ac0188f8f0dfe3c34283815f1d4a3cbc24793271df53c3696b8f0d209e03cc7e185030f01413e2c7817309653c3624e84d31e193e3e0788b1f270a10ac01880f30b1e3e3c283815f1d4a3cbc0c54f8f9f1e4b5a7e1c6a10d4603927c7c0f1163e4e14215860b1f1e00c47e1858f0966413c07981449f8708f47b88fc3209f140c079816901ca1a8c3c04fc381e6050a7c7c0f10856463c8b894789df702fc0d782e329913b6694d803101e6057428180e481e34e1435a80f1074a07fc16c90ed0c1e182c14986a50d5a1a7c2f780550c8e51cc012944c99271b7411393869313030405143dd8bde10b48ce431f873e06e477d41f38c1e182c2f7844081e34e1435a80f10b1a07cc4a286870dea0f7489c89890c1e467428c86ad0d3e03ec18f498981e2251476c43dd887e4f320f9c0f10b1a0b841ee8fc921da17b4216843f03c607cc1168c930dfe3e3c7e193870d42262428a4fc38dfe16344c488969f1f3e3c9c386dd299a51327c7d1112899324e1ee90ed047608e472981f31f9203c421f842d0b1a1ad438294bf00d251321eed4d105560f7464985f103e6087c17e81e099270b8ca6882e105a20f747e1927301e216347c78731087e10b435a8c9301f614448bc904f26ae492c0bc816f0bb215e4a1f85c2a49722d4988904ba496023a649d4d105c20b441ee8fc31f1e03c48d086a10d561abc305822d0472324a7e1c60f233a08b411c94c29f1f0f74a6882ab05a203c4216843f209650a47e180fb128a48247c78030a09710fc21680bb24123e3c05d8ed89f8710fc21682ab05c60b842c6936106a650e49048ed91f1f17c40f9821f03c13b662c6843f085a3e3a1eec0f10b1a3d0476c823b0472394c35a904b116a0814078858d0e6207cc0f182e1085a0f7407d81790bb216447e1894900613f0e01888c3122e3c5447043dd81e210b476c904b040a1cc40f981e305a20b8415f91a109fa3f0c0d19179256e0f743f187c30062230c92b88e0a56f245c76f504b9db207cc10281e305c203c42c694cd2096467435585ef256e1462a14c6791e194d8605181c10319412e078842d1db2078c17094cd03e60814a264ed985a20b8c17080f10c1e182c21f86ab0be208ac0a5836d00fe091a0a5c58d1db103c60a583f501e23f240a5919d0bde51c486d92d6829703c48ce869f0d5a183ca6882e105a208b411c8c93029526260bc85de829703c48ce86a50d6a3f2430781e3057e0b844c488b50b12052c168904b28524e643299432a0971cc478685d50b5e19e20a5c0f10c1e08e411682d105c2467434f86ad29a2324c07893cd0c1e08e411d82d105c20afc8ce85ef03c64dcc7e489890e62052c07991790cf219f20a5c1b3029503c6078873120961a1a314c6290d6144762c885d8a097447482580f0a23b00740148440a0970b8c3988589034d3f0e2c485de9cf31cc42c48a0b8366177a205c3ab141503c68258e79287a52648258e79287a1a1c37f8fc323f6102c939911d040a03c496b8353088200a49b086810502136419c82230cf1447673c86870dfe1bd435a91fb0c161ab434f8647009e01641258245031a0d4c111911ca87b412c73c8fc329a20b8c939943c9cf343b42f6822729ae081473c543d881650f41028441080e4b5ca1fc6df0a6d03c60e080f0a87b0b4417182e12332102c35a860b0d4a1ab434f8647003a0164a1e835325ae0f3c477543da93619ec33c901b297650f4a1f549b817e510ca4d867ca097412c8fd94d303c6081422084070e2a513c687943b1e2a1644a3c54d38d6a43b430586a50d5a1a7c2f88647009e091411582bb0d01412e15f82e129aa0b8415f860b25ae513c687943b216e16448b34fc38dfa1a1ca6986fd08160b447e182050c0e08b4220840729ae52ec82554d78dba18d2825d36125ad3f0e16894d30dfa102c876860b0bde52ec927904b1f864b5aa69c6fd0d0e) (ReplayFast.packedGroup 6 0x6aa161c2c326a9526627b943ea8831adc3789440a15b165c856519f81a206448cf53398b1a4ce24c4c04913115246a418409011d51e602c8512a8e70ecc1768374903313c440c545781b6037c2ba427b868e09eaa17c2a5043534e630c8d38a83b1b6c8d585f3006149162659244a7a30d341138242a737162c28d4f79a1663de2099c1390265022e01a808aa71f035c08e536d834624229afc0d702ad4d761cf8188a52f3d2c132527f89a215bc43451f589a221a2161d35d058545ee176837690b31ef442c4fcb810a020c7e55125805e00b4182840c9f17049c7d64f5f852e0b227a9c7f10ec9044e02581129cdf37646ca85491bd1385e267840f08d520be30b90590f5620bc31e4d399d62114463fc013168f00644364b378ca6198a594c4091f190ca602f8061065127561ce82d505190906828824089e749f439e84f3291526e670b80709363163428d499583620e7c9b64991897613824c2c07b08e925fe336863089030d84101897f06261bfc240860a92ff1ab4305497ba8be00c407a831490ab0bd442a4977872a0c624b5c07d281d17ce2f984610c6925a60878f9c8e171afc32e870a8af31aac2ba8579082e3e324b1cf530e1d255e378941c92a3134424a492d821e3c9248ec91d13d215244f1492b96522d1c2a589f0923b153c2a68b20923350bc59b48298b46055c92c8828921f162c25b42dd873a0b7439983f29203016ca4748ff8b6a516a478c6c718fd239e14c874491cb1b1c7af91de91af4d6c9af48cf80ba4e3a465c4a1083d23260cf85252915231626487ea916312f429387ea913f0acc05f489b89860ffc227488f81a6063c0ab48858b92065466d43df87d20f7c382487f833e39ba43ec97f0fc51cbe2bf917a8dd31ca4244c39f06af1adc8e5412983c6091a05dc6c51ebe0b3a039c3571272019405d8073028e122409485451136256c1a8412980ca051c4c8888f0dd21cbc094448980ca051c2a1854f111d01ce039893900d201942a1896b126a26e423940739272122403985990a8a14f41a8889b12ee251c9d8842f10f901ce49c80bb13220d444808f2512d2152c1b580728913122443f836b13a921fe3be89948913265449c8545113d02ee24480bb132a24e42a28103113d122605d897b127102ee49c8489017616641a889b08177009400e8489022624e41ab89690176152479688ce817724e405d85c106a249fa244c939091224041a8887f1322153c081888e90ff1224480877d06a224e4081854511351df62a18938891312243be84f9254624e42a18351128e1f4443ec4331162258a3bec35109f221f44c844899272166427c92a312ae1f444c2435792721a843be84890dc20d4436686d30da22474480888d06ae052c792895b01ce15144ca88cb11ce34e21abc4890da21b341a889010d420d5c2c18575029a3c7449c86d3111a17243be86e1123a25ec47f92f10faa1f8ca3b44899272235c2a785490efa1a8443e887f0dae122243fc91923a2221243ec9390a9e150c4b5814b111d122649c88d70a9e152436f84890b2223c443f890f119221f446293b090ff23948e8887e921f019c032892c91e3515c8e8889e91af1df435186a1127202ec032891d11ae3e2c0d185c9034a226c495895102862754892899101ce16fc36f93d111e2243c3b590aba39e33ba7c5c77d123a1a8c35080bb125627544a89125132216442df86df27a223c4487876b216651da4a8c939136215140a5889a92571df448e86a10dae1b644c8892b029626c2495c8f1127202cc495492da16e42ac78a492b913607041b6939a923b24e449583510d9a1b4449685991239239e48e83ad11cd23d60b0838b87320e2a3bec77d12a223d24bfc7d51381254649c8543126a1a84034806512d61f444a88473126a10cc4bf49c185d60dda4dcc42f130b10cc4a8897f8caa261247ac77d11ea3b5c4d88990920324e448085990b2e25fa4adc89f0b32223a4abc9350b32252247ac69302b21ccc7c548cf93aa16644c8488d91ce166447a477d911a1df436886d70176251c515848912c616fc9518433116319544e0477d911a1b5c36d80bb0efa24fc515848912b616fc95184330caa26e23bec6a10dae223446788b10efa23a62c585128efb223436b88cf0efa24c432c88a711c71ccc16e868691631b5c3be86d10d2622c4014801d01e2110a458c1590872162c49e8657252e229a3bec6d70dbe02ec51584890efa16fc07392a30866238c17488b112ae47d49a548b18afe1a4c0ac86550cb24a5c45848e391c6195447448cf817612242df92a3118b230c5158433118a1954467488d927251cca3c8065292252640a4888ca9330d944465491836222362a4888ca8f324e42a794738da224e44bb947328f2152c44d547980ca06c40a1547380ca009400e811303620d940a449399ede24e2a2cc0670d5a1a7c19f545185d61d02a20c57f0e0915b6392856ca87b0bb41d48324a877445430649b18a3a25ac4bb853d1361421625e9084878f1c941e3543981425102a1ac3a328a10d661cd8358a84b160ca1252618b164982106c3a3041942ee37790baa4431cd491054298e561a1a740c72d1d0149ae391926aa72715f4a5553618b0650d2999c39529214c7e2c2901884270184109527780be49da83dc18f20f543be02f90eea5eb00ec0374691825a))) (q (ReplayFast.packedGroup 6 0x3eca96fcfbb1f4e3ef495e8fa52a0e20ba128c2510241232e1fe88caa457135c06380652455388630c86171f6638847de45d185663ea404282bb1f7a017c14a80bd09821dc499487df24b2198c333864b0e0e1c247da8fb90b8615642b78fa10ba20dc40ad421d833a017c19090cd25324b1c96980150439433600780112199462614a82b9056a3e9c7d492df1f4a21bc8c4952aa6270a5ca9541d99c52389c25d84bd097e3ed47d98fb903b2385a28fc3e11c390b0e14b82710586147c9895465857238a4713802b01c2551c35894650db608aaaa3c02b0572188ca93822aaa8b494ca9387a30f063ecc3088452a6f312fc9bc4c8380d2320a97ccfad045e3e92641c38509aa120c6418fb50ade4be2641c05f025e320aaa1c6171f75550695e8fa4a91b202c403927d291909660328258801b02b425e84bb097e13047d98fb51f723ef470b8f8f001a3eaa830c40d20c154fe228953d8c323eeaa9dc0c72a733d1ca9bc03900e154d601c8e9caa670a6c7d7413f827e3eb23dbc0c700ca54cc1ff8fb52a6a1edc26995370c323e9c15d80beaa6f12f4a978452aa6754cca9acfbd0c7a54c2a99c4bd0f6e113ca97c5271f3d1ede06380650ff648a4a979295101612f426c87b71f7154c67d5823f1f5954be05f8295056e0aec7d48fa703921864623552d8c7a3eeaa95c27105891e963d28fb2aa5313447355527865e3eb2a92c38105120a1287fc08521fd53fe7d494979f363e8296fd2df28f70a9c92250318ade463a202c61710de1eac3ef84050c9640c47da4405880a4ee62608fb6a66f185c8d18085010600447d48fa11cda0e1415a826f04d1468e14c806110da41c494281c303923e941378fa905123e648d1838123214b7e7a392bd847a3eb2818cfb70c7a3ecc818918ea54f20ac4075031a0623e840cb8f9ea06315bc6fecfb90f4f067c7cf44ab800600446fe400d8c221354034862b1f4e0a6433780bf1f6e031c7a3856b1f6a12ac006456b810e12ec95e44ab818e12ac23b400d89aa01a433780bf018e3d1c3158fa7053238a471387890a5a3e7c59b86851caa48d47d7800d1f5912ae7cf84ab0c563e9c0348f8f1f560a6431086270c2238a4713856b1f5e06743d3456b857a1c641ef83d1079e0bec358856b23291e9e20484d10f4e3e84674c56f09391e9e7d7862b1f4e10242688f9f166e035c1908f47285e013c063846d0f4e119403f917d0a3a049408e4b379f3e1a149dc4847908e3ebc0ce8f9e908f134438c947e8f7f1c1c2e047b78b8e139231ec29d0f6e0b1430a84bd0c7a211c59b463d853a1edc16286151076195c31e47b78c2a0a7425e87bb0f6e1efc94a87ff10223f74229866709c213941fc83ff0b32127c7da8f8d1f7117767d5829d248a3e9c2ee822f1f5917767d58fbb053a12f47d2803900e21d3c3ac87ff10224b7c2ee4c91897a3eda493c92713810dfe1bf83a5234502268189337011131161d28095031930c63928ee30d05211673a884487ef195c1fb4bdd8a9a153c6c54af985b253fa571ccdd0a9232fa569d2a719cd28d651a8ad30cae2b566188ce907523242569c65715872b0c5ee83b318892b0e1d683ab179528d651a8ac315aa0ecc57c4a35a92e2b4c1d48ae283b314b429781d8943f102c51a8a488817102c50f4f7f9efe04c481d4cf1826642e25e7cbcf28f52f565e78bc397aa0eac5e483ad17852f565ea854917b72f6c1d98c4296b33314671854919e12c665ac8b490a922caa495c6551631247648e892aaa47163c2575033aa4640cc2528fb6aa47129c2508fb49c5f38bca8d5521825a0482a8fc4bd0b9a1392a8ec4a12a36192c4048e31090d546e2508990a6ef13949bb806eaa334bec270551788121112332c2a30cc9334684490ef141b005c227440b881628325e4c3ab075a2f225dfc3ad177d31e66078c710752331260dcc7918360ea466854198cb22c2a8fac6c52831159e9cb8316895712ac2b391f4aa2b089c12455138b12413aa88c4330399543e2c289ba9ef33de43b5550d8e4a19f24d6c2eb1359542e395867eaa130914876822aa40b1a8c90255079f4a180c7d84ec1873a3b02620c2270c6a1ab419d44c5898a310474655058dfe4d12182c02f005a0c12a81c1fb286944562c58439222a0deaa80c6f30de23202a7fc3a103f60a32380c7010df6177a708c0c71c2153f6919811ea9f720d4814d0290d1a1812a7cc3e31c3953de71f8630a9eb034408f41cb838a072c1844219838a086295cc6c12572495aa79c407088d53c6302868d061137466e8889aa9df195453554ed8df61a1aa18c64f2861456e8ad889a9d43226c2518ea0a9170674a4554eb8946414aa74c3531e1d3b863608ee0a9cf16e43da54e59a4a4a0c68354e38c9e23eaa6cd4d90d261bec34c94e329ca14c426b867ca9cb1bec8b654e3a9b21bec99380be94eb36342a78a74a9c3281c0f38aa2a9bf15242a68a96a9bb19546b054db8ce619fa59fc353167d5366349869900d214da111c2d104460922a6acf8f0cf9534e2a68a80a89306ec2ef4a7d94fa512454e54cda1d241941909120a6cf0ea489b83d9049a4d9aa64c0950525472e35b83a5239539ae20a856b09390e3e131838e8043008473554c3841243b2a5fc7230f5d52ee07388169df73bec0184f8f89b23e3aa55c243048a01f41b6549b8b96) (q (ReplayFast.packedGroup 6 0x184408f831d019e00b400f802500560b241b7929b25920a7c283815b0cce4b548c787070b861142164c3d30e0e1dba13bc0e101c60a7a03ac0751e8e086c308811f063a3e7c19082771f5e3eb40c88197022e3e8c7d083e31f363ea4437925b04b909de7cf811f06423ebc133821b0c22003413b831d1f5a0b247d583e1079643fc7d48f9b1f42020c43681c52a4a3e92164c267001a086c30890ff1f523e7c08f83211f5e0c748d182c901060f54a4b42c9a3460b2400890fd0f7509de15a90ff1f5101d608f8f9f09c604fc10d800d1f3e011c7d181910c2238a47138fad047e08f47d58fa51f7641c499b80831f7a3e843138621236d00360068f47023e3e7c13b807509c73ebc190813f827e3e9a03ac00d1e8e12e40128075017e0af49dc8fbc80eb01ec03a8fb7097e3ee213bc00d1e8e011c7d1812f1f3d0036342935900d602b425c811f063a3e7c06780250e9e49b492d811d0a3a3edc25d84c1097e00347da8fbd1f7209dc7d3832109c63ebc7d6851f0199138e10d8611023e3e7c012832110de3ebc2418fa884373edc10d8f9f04ce00942718f470d0a54fc0568191033a3e8c7d78e4f1b223eaa717c03b1c5e13847da849f204536467a393590eae1d643de88111b220b12a9fc02d043611ac2718f470d0a14747cf80cf29fb552c08e44e3805a086c23584670a3a3e7c067804708da55447d18fb10322173408e8787102233dc27150ef870a3ea2866c2670f063ea404288ce84373e7c13380cf097213542678fb91f6a067c043821b21121efea9f8f9e84373e7c26a85251f71047e7cf8267019e047c25c84d5099e3ee47da819f010e1494963411f9f6e086c7cf87bf1f7240c408f8f46a063011caa78074823f00b410d8465023e45f4342875526b11efe016821b08ce184423285030a3a3e7c13380cf1c52389c0cf84bf258e020c8668fa11f4e038414f421b843645f43aa87bf1cd73d1c3efc68526b109de01584c1097e3ef47dc827705fe40c473580e48f7f086c3c38811008e11b47d18fb71f62173487784e28f5701c4003821484373e7c0168e291c4e551c7d79541015a067c0c881971f723e8c7d0804701c2038c7a394fd1f4e047c235821b1caa0df4202c4051f79047e7cf80cf0a3a1a1408f421b84ce00b47148e2708d6184472a821b1f7a1eac40887df09ca199c2e287bea9fb0ae4a7e55419f3e033caa055479f3e033c0ce9541823654feaa89546a9fb009405f8f9f019e00b47148e27033e06440cb8fb91f463e840238e9501c23d1c14f846b0a3a1a14a7e9358aa6738847d352d589aa133c7dc855b1f6949163c692d303920c8410a506b8c3641c4aa04405880a3eea82dc047248a3d1a749c15b09861564746c49d1f6938e624e84970b0215d25a3cc911f6518a625f8fb68c472d1c22a44c59e8e1cfc30a8fba853f189431686b084cf099c14f8fbd053a4202228cfb91d1a3ed21e2c45102450a7e1338295019e00ac14f84d709b2134c7d98fb91f6a0f14115831d1f3e14ac43f8451a2fe226a1e2c29f09ae3ecc2698fb507fe13647dc8267015e033c016801f004a38a4713861108a21fd492c83c506de4a6c746839101c63e821e2c29f0cea18442698fb509b23ee426b8fb3052a033c015826d1f520a847d783d3063a3a4c7cf429f852a009401580bf053e09b47d4829705c63eaa14fc295004a02fc133802d003e00ac7148e2725360a7c1c8822b0cf20b8c1e295331f550e463118628853f00b4012801f25360dbc1338295019e00ac28380e30a063e7c24e8fa11f6a0a7c308862b1f660e442628e391f710e4682d916b07210a7e1158679078a41ac96a4267852a00940158fa705320a7c7d58fa92a7e3b9c133553f9f4e0a7c7d48295005609b41538fbd09a63ed426b8fb307fe13647dc829f1f520a947d780af019e0dbc1c28fa11d1a1e3494a953ea90b171c25f9376a85f06549bc4e9b8c2e0a9c62387ab10221f7c74d484d8c2218ac4268fb2a31713041549298a1df33dca8f8fb2a067218c7dc4cf78b9a139c24f930089c73ed481984e2990704e40374c7b85465212258c08518f50946877844e80eb3eec03a840f1f6a101c7d883f91f6e12c481984bb1f6e011c7d185cd19ee137c40587ed083e3e9411d83f480eb13540238fa328fa119428e8f9f00ea3e9c3158fbd19063edc260825099070a5414e8c8284a3064402f85cd291a139203ac0751f6e13540238fa304a20a5414c8c8384b23eaa128d47d0c221354232851d1f3e06448c58faf21fe3ae47d48c831f4101d67db80471f4613542328f9f032214b428e947d0c2201947148e27015e13047de8e5523163ebc1408719057a094418e83d300ea4a6a8c5c321231650baaa8c0472a9f04bc7d1554d9022218aaa5d23326b155267a5826caa8f1a147a3552b853a0b22a83c4bf119d4b7e3c3932d08a54af62958452a45704fc7a350819f5638861198fac880b01a405f848305720abc7d48fa71f5602140e48e21080a420274dc2a70972135426786671f723edc7da856b0b3613923dbc4d708d51e7630c8e9a83d708d4a968faa808f011c09fc2371f59011e7db813f25be3eec06380650f6e3ecc26b922b1f5202fc96f8fa71f760ac47d592bd03920a7c7d88fa52a0e011c138952b0f3a07aa96fd2df027f04fc0278fbb018e01fc2368fb70f6e) (ReplayFast.packedGroup 6 0x11c735421b854e011c7a384b90e8a3ecc26a84cf1f6e3ee47da856b1d36066c0d081c91f423ebc7d483851c9207147d241eb808e3d1c1588fb7017e12e426b84d309b23ecc7da8fb92722021c3fd929524523a7401c8fa5045a3e9c73d886f1f5e3ea47248289070a0e04142413f8062101c2078fb12a363ed2023d5311f6e04fc7cf82991f76011c7d1819103d63ecc25e8d3883d707ac10d80471f46064414c806100ca4de47dc903100f6087426084bb1f7a3ed41408cf71f5e2164407421d853201848ab421b808e3e8c0c8829900c2021c05480111f6a103c267812f09ca202ca4692d30a3a390462341d9897a0644097852703b2004c66841d9825e076210bc4d3056209620f5c0470b9a3e8a0ecc1910a4e09420dfcfbd09b23ee403184b9039e075c7d28fa9052e1e9c25841ad9f56135c2678fbd1f6a06b40e781d71f4a0b9c7d441ad899e3ed426a8fb909ae3ef400387a72456058e02e8087053a12e48f888cf0fd200cc203917881c3388426a806700ba3e7c3429359259a058c07080be82c70ae415982bb1f5e3ea47de819d010a462a070c1631f563eb43428f9f0e9e4b440d68faf045e3e943ab87bd24da02dc7148e27033a038418e8333065a048428e85270f49038605a80e104561e0c0ec8fa906fa475c7d141ad816a08bc7d2832f04561e0c0e182c31f51058ea9b92f882b7496c929905500323f7208fd2cd0fbd038e7cf819d166d038602e878322b23ea47d28085054200e493440759f320dfc149402580ce227c7d487570f7a1d3c3ff805d017e38fc15d82b91f563ef47d784c71d5654ac1d78664801b435c7d34007805a00347d980071f42009425c84c909863ee46748fb4804b0b240708fa7001a3ecc7cf8267004a3e8c0c8953d00e90096071811f1f7a056c16480e11f4e00347d98f9f00be099c0238f4726a600943fd932d24521d643d5811726b100960068fb301c23e9c012811f1f7a086c7dc8f8f1f56011c7a388e70c223e7c133805f0592038c0ad93531136211c7da411f801a3ecc0708fa70c360b247cf826700ea064482d8fa281c70b240708fa7001a3ecc7cf826701c63ef430d821d1f5e0abc8c48faa81c70b240708fa71f3e099c06782bd056e3ebc7d4819d06421e2a070c21b1f7203841598fa905763ef40428267055a3eac7cf805f05723ebc0ce8771042e047c419879322ba0fb494c927d017a033c0718fa307ae058c84488511f1608dc7a34163833a14742dd85c30b8a1c1c0d681190771047e0038fa1001a3ecc2ac856f09163ed2071cf9f001a3ecc29380471e8e03847cf82b91f5e06741598fa9010a099c08f40e184363ee40038fa101c603847cf8267019e00940158e291c4e0b240f58fbd0722056c26c822b017e0c749638191033a3e8c7d7871928ca47242e08163037e0f3a0f5cfb703d63d1c0068fb31c421772164c00d2a5e3eca0f5c00d03d63eca10dc21b001a3ecc0678f9f10fe1e1c996819f0a56099c2278013258d086e10d8fa71f3e067c0068fb30a56099c18e8fad046e08bc7a38fa5007201c43ac90cd119e4cb430890d2843700347d9821b1f7a186c7cf819f0a56099c03a421b84363eac7cf819f001a3ecc29580071f42099c06782b102b64b1c164831d06423e8c7d783e702ba0f2a0adc0071f4200b40158085010e3ea40ad8fb48593086c7d58f9f033e00347d9852b04ce033c844812d1f1608fc7a3421b9f3e067c0068fb30a56444c7dd415b89a609b40b1849c823f033c342908880eb3ac463f8454800f00347d98f9f00be099c041819700ea3e9c1b88611000e3ee429584c90ee24cb43114007801a3ecc64880071f7a0b247d78719023e009422880bf1f3e065c041814d00be099c067802d003e4ca492c821b063a0f4c1b7929b02b603942ac850323910b2603a8fa71f3e0c841644451800e3ef47cf8197010600347d9805f04ce12e426984d90ee23ed47dc932d09890dc60038fbd1f3e065c041800d1f66017c13383710ee24cb422884d309b23ed47dc84c587fe14ac2274451801a3ecc7cf80071f7a047c16480751f4e0c847d784511f7214ac01280bf032e099c041805f06e21dc4416802d28ba1c1c2d385590ab63a32228c025208a02fa1b8cf9f00ea3e9c16483211f5e047c0038fbd001a3ecc01284b9099202fc8228fb885930b2410d411f800e3ef403a8fa71f3e065c0068fb304ce033c01680bd057a0adc7d78fa906420dc49228e930435001e0068fb3099601d47d3861b1f3e065c041805f04ce45743b89229265a047c2288fab20d641547a38019000e115408c926888a33e7c03a8fa71f5a00347d984cb032e099c041805f22ba48a430d823920b23e9208fc00d1f66132c7cf819704ce020c03a8fa70c3621aa03ac2c91f3e065c041800d1f66099c03a8fbd1f5a08dc262407581063e7c0cb826700ea0b240068fb3019e00ac15d822b063a047a164c00d168d09de1ea8e1c843700347d98f9f0106065c0678267023f149c9634075801a3ecc64886111f3e065c041800d1f66099c7d682370e7e3d1a006cf9f00be099c7148e27023e086c308800d00ea3e9c3158fbd04ee3e84041819722ba1ef441582c91f5e38847d5952b075a199a164cf9f00be00347138e29043601d47d382771f42065c133808322ba20ac99492590c563ef4112862d0c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa647d395270f45001e01280471e8e001c019806d06fa12fc26080111f723ef47d380e31f5a53e47d7406d808e01b403ac0cd004901b60198007015a3e7c01280471e8e032c9dc8fb71f463ef425f8011025a3ee47d38fad0a3e435c7d74033800e0c740198fa7015a3e7c0238f470d0a48d2019cfb7002332447d980471e8e12fc2608fb91f7a18ac070400d85ea25da003c7bf1f3e00cc0d6803302b61d5c3de874f24a63e7c0cb8fa1001a00447d3811700da3eac08d8335066e058c7d980071f4a4c4c7d481d700e9001e012837d1f3e02cc0038e291c4e06fc4588fb082c700941be8f9f033e3ee40cb8fa1008e3d1c7148e2701c23a5414f411b804a00cc0ad874f25a23e7c0cb8fa1001a00447d3811700da3eac05a80471e8e058c7d4811b25f1058e0da8f9a8237071c1614033801a00447d381171f3e011c7a3805d24d200cc002803b007249dc7d88fa5063a073a08bcf9f004a02d40238f47000e38a47138085010e020c0528003001e3ea47da8fa100de075c1c2874f1f3205949368569023631141ef86e4802300347cf80471e8e08743aa87991f5a00441ea83e31f4606449654011808e3d1c0e18fa5038a009405a800d043a1d3c92d8215063a004496881631f560b0c7d48c471f3e086c7cd8213032e3e82008cf9f03863e940e2821d0e9e496c10a8fad001a011c7a3805d025a045c7d1883307c6004210ec1c31f4a011ca9c41c3808e3d1c34281c28023021404180111f523e8489f82148387058c7d581c307aa11fc0ad41c3801a3e7c01280b5008e3d1c10d821d032e067c7d08fb902b61d3c3ac925b1022070c7d9947b1f7a387438c831d079e169487741c3804a3e7c0c88fa306fa067c7dc81971f4202dc05980471e8e001c7148e271d2a070c7178fb08387016c2038031038645dc623852f0c22394210ec0471e8e01743ee421b9f3e011c7a38085010602947d48fa1227e48d20b1c00d1f3e00940238f4701963e8c0c892351f5a0c741f0806d010a020ca7f406d9f3e00940658fa30322011c7a3805d10661d3c494400d9f3e00940238f471f5e06740368fab01963e8c096800d210201b60238f4700ba3e7c7d7819d00da4a6496988330e9e058c7d383210f55058e0b18f9f1f5e06740238f4700ba01b4419874f043a3ec410d803300723e940e7c1cf004a02d405980471e8e001c11586110062523c2038fb50e763eca10dcf9f1f5e06740238f4700ba01b4419874f04cd01b67d780471e8e01b40718fa680db00947d7816300da3e8c1be80471e8e02147d4801300060afc3c180710e9e494c426868080db011c7a380031f3e04b403641639f5e058c7d3821b044a3ec400380851f52075c0438fb5004a02cc4808fa5001e0c747cf819d008e3d1c342822e84cf011c0388f46845f046c9199354844b086c0078003063a3e7c0ce8025008e3d1c1128fab01963e8c0968f4f00dd089610d80871f6a02147d4800f063a3e7c01280471e8e08941be8fa307ae4c0a112c025043a1d5c3ac87bd10221384162849f04de48e210ec04727023d1a10dcf9f033a011c7a3805d10661d3c10d93811f61086e7cf819d008e3d1c01280b3000e38a47138fad065a0ccc0df8fa50072233a0dfc1cf20c1058e7cf8faf033a011c7a387bf21ad04fe2ac918e823f150c2a48cba804b04fc7d98025023e13546fe411f827e3ecc0128f9f033a3ebc0b18069023d056e02393591e8d047e0cf8fb905021012012c1bf1f52058c09f8fb300d2056c0128fa70532011c7a3805d023e4a640438fb5099e02fc15b8fbd04361844255421b804a3e9caa18344837f058c0ad80251f4e0a640238f4700ba021494c811f808e047c7a341ad83223e8a0b1cfb70c523ee40ad80251f4e0a640238f4701c63ebc09f8fb300d213041408fbc822f045c7cf413f9f6e056c0128fa70532011c7a384bd2a7a1d12012c15b057e011c7a3816305763ef47db80250bba3eca012c13f02c6056c1598fa9008e3d1c7dd81ad044a3e9479a8024827f058c15d8fbd02b63edc26082b31f52021415c8faf052a019c0238f47035a3e940e7952d1f6604fc7dc80e10c22117c7cf819d0ba104fe0238f4700ba001c0d09507106600cc403813e835b00e403887570f7a4c4a012c1cf008e3d1c0b182b31f520aec7de8295017a019c0038fb50c9600949c08fb100b600c42038fb30c2a089469b41639f6e019c0ad82bf008e3d1c7dd80bf02c606b47d9863d1f7a06fc26c84d304563ee47da831d0f4e3e7c29583c51136001474c4163808e3d1c7dd815b000e086c7d9862b09aa133c7de8fb91f6a08843d381628437184425c80471e8e056c31e8fbd09b2134c7dc8fb527221fec94a932d0f7a202c3ac84e510c64d642e28fa3024a07041ea8f5f05963ea4137916a82b73eac0ad8fba83d71fdc038415baa66056c30b86191f7a3ecc15887f282b7011c7a381eb00ce01a47cf8fa71f66086c10e88ed06423ebc7d682391f4a071401c80710e9e494c92d815b188e3ef4057851f257a3ee210ec1eb008e3d1c0338fa7063a08747d282391f59086e0238f4703d601a40338fa7240a086c18e86dd067e08e47d2821d843200e45ae421b9f5a07ac10d806900ce18cc05c851f07c23fe41e8421b808e3d1c0338fa71f5e0a9407141ebaa6607ac7de821b1c763ea4437925b0e9e) (ReplayFast.packedGroup 6 0x2746269886886f72744355837a90fb053443e4cf78d86165c3874ce98caa356a313c62707b532ee126837899230ea43e98b9c88f71b5c203847b08cd31fe03e814898bb2efc62b4c478756311a43ec87d07b510f636083a905da3d6c18587c10f861f2c96187e3087a45ec1ed83d9053241ec06b812f1cfa047262cc6d70b62131a2afd0730abd311e1ed92ed23b12f5e5eb919c988b323c3278c94984351f486d4bd79de2082c307491780d211d448b4bb983de07f40184bb789ee25ba5d5c1a322392e9e836930514e12e761d4917a972b31642a48c5c96bb1534a58484fa11641d483f9035109e3dd25a3ca950c9e2a6259bc3551ea92c1e3278d708b4b0ea417685a50ed50a962d4930c85430a9415090d495ab42ac8364ac383c64a2255ac297177129e680d857294eb2b0c56a4a71875627022dcc6a30d361aa4357954886eb45ec1ba87fb246e21ba23dc5b908f529b635686a30d521abc7a594c494bb0ecc1674a218766477a50fcd25020f193c69440f781ee041c0184a05831e06a24cfc1912a412216015888482ab06640aa4485898612121cec73307391fae25e87ea93170d7ca814071806a01c22f9c6db0be5232609588c8918b148446249818afe3bb24bbc6d729cd25760408fca9253019495b48ed8746518a473c39927dd235620793c6913f1b3c3184885803e51ba37cc6f9262121fe2c693208d2b04e434a486d8b0251d2342c6852731177e2c385de90d71c94a03485985fa4eda426c58326fd211e6888d230b32347a3ffc05723c91fee0cb938e811709cc04547f380aa102425684428fd315bc8b847df825e39c23b7c6a1240106860d087090edd1f76336845d15691c7e08680fb22e91bee2c38c208387070c5db86fb1756150c2a4854f0e3d1ca63e886a123d1070e0e193891739070e37d8bab0a8a281429e8b95038647a21f7c72907dd1ed60e893a48b6f16dc3da47bf8dde433a3ddc4771ca211d23d9c3a51e611eae2188f028f4f0bb436547a58d8a0eac98790b30e1d1e8e21285128f3b161c827478b8b1246ba3b8c0e71f051d5e22f85328e8b10c4943473f8b0e3b9237dc6fb0e771cc49e143c58d6e0f122edc7310b0e176a38fd3f117391bee2c4873111aa1bea380c4391f911bee2bb85de845708ac3c183888dcb193c9d646918bea09b2342c6850a8e15346804685949a14fc5274577a9aa1a1a0eec1dd0aee3412332c0852499192e06581c08c7b1bc475d462d8da23cb215cd0af208e04b47c3422b857208aa315c64f160d18a62c8872e87df0fbc38f4627a3aa0c92312c3bb05f623ba311c101133d169e020841d1ea602322d2c8e510e621e43e187d50fce33bca3b87b3292915ae6a08d2d0a863472169c56b0c4a1bec2ef84d9057a1c642b585a50b4e0e7c31182d325c6058495f4625857a1c642b585a50b4e0e7c0c692dd1ded188e15e87190ad616942d3839f031a15ac38c862325c6189487a8e968c4b01a40338719057a13640b083d3069e5164a6b947e8c4715ac48445dd897a1a422e8c1910351169e15e87190ad616941e78161237e1bcc1cc8701116916960c4935d209915ae2c18589237d15a609a875c8acf1ab417f82fd283514be39592d887e310c430743ef8e520fc41f78f8f0e390b0e26882c28a3f0ae41e544e3821603e48ba44c79c4a1c7a262c3a90766329a25ac885259e320a258c05700a6062a255c21f28a9127606f92da89170d7c2c281090a2a1abc27d84fd0acd11fe639947f0711114632a86511bdd0e761ce944088170d2c8f744058a0e14148a743f3978a2f5a1f6c38504a50f8e1af943487c3105c24d43df8e6245021e2c73113150ee632a864f1ab10aee08582ba875f07f49954381821600321bfc4f709f6324a168c72505a2536a1bed117270a3bc47bd93cc86e3495c8e7932286af0e84a2f8318867b10ec8a9433787363c6a19ac3a5030d0cce22f92e0865b193c6ea42e7868e3912165c45f210d0b261d081fb04f50b1625982c38812127215dc20700190a7e4c0829f0a9a153c6bb42b3a9be29d2156c4d1017d0a7e4c08db31302152c6bf428985122a6c53c853d150d04de14f901d026e3d9a14fc13102563d62144c28923d629c2144c54914d90a1652e8a630a9229aa133c6a10d5e0cf2117c735073e2572112c727037a512405f413382663dfa10ec4f713a1086e1d082f901f23c7a10cc6b922210856217939a842710cc79e851683af1a7c78b41cf87463b720e1c6a1029506fe3bb80ee835b194c5974163864e14948ef415b8c9e321a090cba70ae9046e12a9472822f4bbc07840e3806244e4070c4290a2d02762c6809d087612d2055c3990de60d5a03ac6ad0d3e0cea036c1ff21d9011e032944c806712b476540258816287c1d683b3144100461cf83f2800f001c7d38e21008e004403a40079f5a001c1528faf054e3ef47db82991f563e7c0238f4700223e8c09680331f4a4d543ac8811004a147c8194025800e3eec7cf80471e8e00447d1812d004a00cc7d293550e9e496c93682a51f5e02bc05580b71c52389c18e83310656048410c879d0a3a18443d24033800e0a6411c8faa8023001c01280cb1f560a6c7d782971f520a747de82991f4e02bc0088fb300661d3ca979544806700940658fab000e0a647d3953b25f10046003829b1f5e0a5c7d4829d1f7a)) (q (ReplayFast.packedGroup 6 0x153450744c5977e2f445df84c518712efe62e83a9177e2fc2135cf4b04d53d068e5813c9e671bbc39291ca9e5b35dc28a42258dde089439291cb11c102e61d08519017213f427d820703ea00c278bc58d1e4a145427e933e8dd31bbc37442bb8b1a3c9428a851b09fa13ec0b28f1681c70e642c680a10316057415d800d03ea038a791cb7f13ee151c5bc4f1fa4ae471c0f180e71de93c6e17a80269e2f3a542214efba7fe2dea77acf891dea04da110c22120f122361d2888c9def043c6bf437f8d560dfa4a4c58d141522b62c489488edf078c3b74225a0c6089200ec01d11593bc600e9230878300741e04e2f803a38ba14fc01d053d38fe00e8e3e8fff00743ff4d77803a35da5dcc01d177103de00e80f697af00745eb4def803a37ba38fc01d0e3d15de00e8576989f0074627448b803a122a2b3c01d0acd0d5e00e8356880b007420242ad803a0ab224ec01d09393bb600e91749dcf0074a0044e3803a138a480c01d120137fe00e8dfe81c700740714c31803a30c2624c01d18913b8e00e8ef09dbf007499c4edd803a507276cc01d27ed25ee00e897a9d7700747714eb1803a3e3a1bec01d06f9239e00e88e69d53007476c41af803a06ba476c01d11d93a7600e948e9d370074a264e99803a517a4d2c01d134939fe00e92089c9f007494d487f803a21fa71dc01d1ef5380e00e8e3a9ab300749d14483803a120a69ec01d1c9d33c600e8ee698ab00747544c19803a3b7a140c01d050124ce00e916c817f007405f4031803a00c2162c01d2271089649982250efa007436b83c712ee44142c780bf012e0b148fc4225a5ae418c1124a598d723a62112ca59003a1bbc4998589294e1a4c1e3822494b3162480c868492b70bd41af89aa92930074393941e928f47b45f3494587b2093415f8f7c927f47b45f5493d932a211249cc6531a7924ce49988e0926b4a0c69249338efa24c639286ef22961a4c16c81371efa074448bc26d274a0ad438e48e19d2618ae32b862a9187314c3278c54914f1c9437790a8911b0284148477d8efa33e43278cfa9113193c69e477d8caa194469847478b5a405a2d9c5ad207d0d9600e941485bf29646ac42cd82ba3062039c42911d1019e00e810b28c1019600e80a1052204dc16682df0b1e062c05f945309a2123c03294b5001a1f1a032c02b04c6059200ec01d1dae00741708f6f00ce01942c285b30039019649c8065128e00741b2807280cf251c032801d12660d942a6888880cb019c03282488c0b1cd41cf929e817302e418c43518afe3c8a0e7c6b5295105661cc90f281731abc28c406985d21b1c1d6932310e621d470187c30f9e39fc193402783f6073a00ec01d00d200740138f6f128e222449f854d0a8e24cc3a3893480e7153c44440698f423dbc49f401d803a418c0348f6f129101a605c801d20c61cac8d886d307a21b44013891700d2019c7b7888911c224d41d68119209241a430c906e803b00747b78946803b3dbc00e802711120d442a3854d126a01cc5db893280e7056449e8933087224c41a883c5074a196445340298752528c89b401d8caa4d2c42f88350bc618ec2fc80730836181432b81e31ede00a400e8443114e1dbe16c813680e701cc49886570eda229a1a8c54f127101ce034806508e5009e03983531ede02e403280271fee0d440ff82d92a110d467b78944826f0e9479940739ede01ca099c195035104a60bc904e8167043c1d185170d5e0c52039c91700e6251c034806701660ce43b783a7026604dc1a89499126a1df40d1806700ca4684073810911860f6c3f187c302520c321a8c13700e604cc4468946826f01cc05989471112256c0348547293224d2099c065026502ce03280b3026705240998888816701cc4a388e1122e02cc03281a306a222240e0813701ce33c408788c3238e1f0c2a387e3126a0f6c98f83ad129133c6444895b8a9a24ca1a8c1a311c201cc4a38065028e0d44446c1b329650d46073891700ce019408488c325ca4ad2039cf97122e02e4059806700ca37dc1e886ed1ec224e41a8888d00e6256c0e081a5057233c4190903a80e701cc032948080e71bb47b08df700e53a661ca83de9d2f1614484491780ca245a74ac05928410fbe3588387252d0f061e083ee86b704241ad86af24061452749d3d51a612d6e17682eb16b53a3621991b10dfa3d0273ec72b1e5139ee17587c31d664e2c4294cd1a7b22cbc29f8b20975b0e941464ba1a5820a325cbcb97175a2e82128cdcb0b2e3772009ccd100260942738c081010e3f4a735d2df0239199e6ee8dbb0a7a3662265ce29254e199a229c4cb08a5199e260829d0ccd392625d84a309be4bec04948ada272146214fc8ad1df50a2614f82889c8340ec82f83d720ad38be37886b10a0e38ba71fcdcf0a024bda71bc1b30b120cd2717c505006138a626084e4819b06ec0664e27826253f2712c4d3092d388629287fa975b2eb42ce8b989bfb1adc71b4c219842459a60cc0f3030530366068c19143a14fc50a4c198a82153460c4c0d9426300c2a38c0c9bdf0f3494d8f369b6745fc3fd4a598a3a4f9c695854514b1364604280811fd52f5e5eb94c71ef535fe1a38f9c9aef1abc27d84fd272e073a6acd3e71a3534e6268920f005a4d1a68fc6a30d5a18c2495c92b1ad219645a6492b8cae24aa688d211251d) (q (ReplayFast.packedGroup 6 0x1dc1338c5d1a4a0f0c54a854d1b15317652a8c5d18832f746204c5d84ce295403b83c30dc25392133ca5523fa1b845ee94e504ce315e54a8c418a9229ca61cc6451799099e1a9807d0446099a54fca55187201dc6ec854f153e150c8e88db69873295403b86e11cdd0a4627b86f307323d042c68817039a25fc07d84251d361ffc09e8f491e960a4252acc3914aa18ec03b8c41152e0acc2a38daf14565372620cc3914aa310431d80770a9e150c5418a2b0caa299a620cc390c7601dc1594c3980ee295461c83c30c76315c6d7853f1881315e2a185491af6263432a8d529883363432a898d1ac123be3278dbe87870bec1a988ef238a116c1e1945d241530e68fe8a5506a601f411182670c7601dc61c8daf0a7e2fc46c64c3986a601f431d80770a8615246bd8bf18206051a133c07d06a61b7c0a483cf04ce14dc22d81ae94ab01dc31d8d2717e2153c52a4bf180ee18ec693863b00ee150c68b854923a234225d3c57d0e090eee6788686852305b4148439387260eec9ef4b81a76a34a25bbd4bd022611da5b3c6b70d621bdc28a4b13886a2c4c23b4b47886a11dc025851a9627012c28b4a5ba806362a527c3c9017d2936131828c87870f0c05f4391a5d253b41c841118a8e313207ec11101f9288e2c68a4c930b345429f8d068c5f1aac296862e92ff51e428a48898e624e741ec43bf8e620efa42cc54d13ed0efe9868577045d01de1df822700ee1cc442c863308c625fa42cc0770e6217ce3368333989e1a1a03bc333077e01dc1138e7509ee17cca15863308c6313c4c28a228be70efc19980771cea19ac52792e30cda13dc35b82270be61bc44448f2510b239fc3c58e5521b5293e27b86dd0a69261637e867e92ff313c33f488996264a8c62793c88d0b1ffc28c4333877e089c22f8333111219bc4c280be80ef089c1a99325067201dc9c68d1f0cd619bc1e743bf92fe2d1c1df8a5b0dc2089c2c48e790d0a0dfc8d085130e3e293a56acad513f6151c5c74ad58a7e15344fe497f844e22245a383bf14b63c34485c58918322422444c66d08ba18ca1dfc34d05c2238c9e88ad52a2901de1a682e12a2a4f4402682270dba222448580771dda0efc4bf80be95ab01341a682270dba426c56a820e968f089c3358ff90f520f2431984d5241602fa585cccb15fb193c6664a5b94b62bf4958854f150a193c5404afd94b6150c2a38b4691871b944614a5b8dc2296c96b837f0295296e485835300fa088ca8a82d914b52b5617e833e92170d4c11386dd1216310468f84d70cde02fc62780772a29296e09e83ce949f324c20394d6949b1aac511c71f0a2903f607e8030943f092490d82bf074e0f6485991f68e8f15f43a34a0b8a8e14fc53949ad9b361534552488985fe0cfa33bc58d111119d633b8675017d24f607d803091e303ec00e48c399ca2bc2444c8890e3e205a444c2272811211e991921d28211f2609b94530eda016ca8b478b893a488a3a6c5011dcd1c568e381c28c0b13b43e48cee8bf706cc117443d820e0dd64448d3285bf195c585422f8e62177a0c3c605267608ba083c187020e287c2a1854f0ad6193c9ba4107830e24f40834187820e1ccc3c5414183663a2c8af83df13120502083c225098a2fc40838187087a0dd416f8c9f0a8632748e8854f146d0b7e17686c1044a1c5416f810323a2052c79284e90e9a3bec42385fb0f71211e42385970b3a344a3a6cd7702950b7e2c682df102e039c087874d14a227dc56a85c913591d362a78b7b1eb604bc4d647159a4a153c2a1856ba7a6294a1bacbf1087a0bb411284c5020e061c2c686c1079a1cc44a4856b146e151c64e8857112e2d9c07383750ba915ae39882ed0b1a15ac38a836d1dfe472c3a6889701ce17542c888e51ef22b5409789f68e9b3c8c3a689df149e079c47885251e291d3617685471c6e2bfa38ac10f1aee46822b5c58d14a6151c68a8857112e2df40738c38887b08942628bf1020e061c21e8c510a8631348e8854f144510f62c686c10e6225245118547189a215c44b8b6101ce17541748375861616443a687c0830f089469a8ca7030e34b42a7856b23a2296a0c3cc5705da1cc44a48a5b0a8e347442b88971702039c7ad843d025e079c3e2410797e208942628c5d1186061ca72944f020e34142a78543149a340450587b91ef2068c1ba86010e290dd60808374941716442e485971922340c0a689418b062502083c549020d0dd61af8144830f230c11283cd098a2fc462e87310b122e9c0c38c9b0a9a282c51b4187830e162439885c505da0dd45bb8afd024a06cc2ec859111ca3de456a8f1503d2467a57ecb7706da293477e8eff22be2bf471bc1e711e204bc3e243758b121cc417686c1286204940d9853f0bb216443dc870f11ca18ec43988750faa1f3c1ba943c830f1cc4a1883a30b12061a5d3c5890e62341c6508f4716fa153452981b30bb2164456a8ba71e2a42dc073814d04fe38dc5814f478b121cc41d1854d14a6061e0d98101030e053497887db10f244748fb4c5d844a317469a4f2d874a3c5e050858f031131763278d3e97e32fc45f54c398baa164456a4bf18c9e2fb25f2c11905da0ecc5f286ca8177046405d4be58f9a23943ea859122f6053439745fb92c617ec78a4bd1821e163479642bb8576028478b40118e6a06e40084bbf97ca) (ReplayFast.packedGroup 6 0x9e62498a5a841f083c5f881070c7e303c59a93e1020e18fc6078b350d6a533c00e86e10b1e0fc4218887b23f21a947818269079a080c1b6827916b211dc568823b038235d485c8e41025e2a72607c58d1e852cd61078b3517e3329c98e48ed840623b259acb3516a12f5650b854d180d2f0e35682f705f238ec8ce4b358c7e1ad4a678107003a163c218887b0d4a09a41e691510d6a0fc4218858f10f61a947818269299e3794370836d08ee08ec5e1891d21f209d48854b19a84e359a31fc63f18f2041a31fc63f157b1cc42c48148935b0acc31d862290db108ca91886d231e11c231fc20f0c7d25ae6cf85491bc10a461488dea8c7f1b8459185490c7e18ec55e463f852239ba311cbdd18ad083e083820f26de31e2239c6db08be18fa134c6b5213907c665c83a918c9019e134820103e2019a107c20f0e62041c23987dd264e242a239cd67077e083a1f1c3991c9e2cd218dc6e106360f8c144431b8db6117c8d5831b08e6140429b44738402019c223823d08e50f8e1af862286370e8c18d83190216127429b431b8d5e14da13ccc2b0a92303a107c20f16a109a61d18e450636042c74c40678746019c74c831482b7056c642420f820e1b84107826907460a24998940f0db6117c027842323563a6403391bb062909a603e81f907c60bdc17c82010062108c22c8470841f47f4940810725de04f400e86e1041e2c64134896b0cae26b2134cd0917e1083e7868269079a1b845ea8cd10db6117c4b591f323560db448e820f21f209e48684cd199a22c8c684c657092531e60a38d6695a30ea463c85491915068626681a0959b3424566864f15a1342632986571859015e02b803099d71cc442342cb8db60b2a0a3c42f24c23ce40a3420d91da182c356820c926b0e8457c81fb05b21e0c149824504860d7c8284107820e1b842c68935074a33946bb877c926b2bec47093cf020d159e1d28d7a820f33ac2b386e1020e24d4684863b1af2341a083c3a5003a1b842c48ce5020e52a416c94ec926b1b846bc85670dc234bc31d89349a5f34dc3278d2e8b6715f42d94d7b826e0a4c04d81f29af303c4681c725268933ae68183bf15f516ce34f85b299cb42ec0784ac597da194c5624af399d6194c57947018de6457a2b3cce50e02159c3be8ce50e0235de16c858d074a028409b83af03de3a6c21484b68acf1634a63856707ba3a6a5f1c65117c51c064708ce50e022bea67dc6530cb233ea6b5c20307c5353e82882449a4f0e949b34d1fa6c20812682c7c10f96466a681c8fb1603194c5804d018ca6070a67fc6531641339667286e1250203c24adc3a112b505061af86b903f20e8c08086a9028124ce04b893292b71ae40fd895b06be2be4536831299cb33fc3708ce529c933fea718ce5877e1df2337c3cd07a619bc76a4a799dda18c22d9c6ab0b5a29e42d94ba5874a2e9238dc7b707621c6a00ec01d0ce3543433883c90e4a15b25a7c05300ae0632582c5ed210e101c9c3424b84960cbc12246738e4a25dc1e4856da75202fa1e4c3c90ce615b239ac5890e6a469213dc20304f508169c2820500611bee21886fb028f463c23740df81be52f200ec01d028e2d3c1fa931d0e624c9c5828ca78e623dac26c93c2960b0b8c3ee80be94ab0e8c45a4567803e10fc2b38a548d0b34dc3298b048acf0f7435a919d0d561a9434f8684828f00745a7938506fa007c0a38433058a03ec28b450380fa0d4c12541478a061b840a382888a0700745a7837d005a159c36f8503110a1e020a3c01d169e0df403e835301e6051a64dc5490a7e353a635ce3b1dc6467262ec43327613106633854318d508a636e866f045218c25f8cd930a86360208fc11f199214fc65e4b51962215249fc45678ace10c443d83f10d3e11dc11e8231067d2d3e00e8af18dc203c254fd41919fd29667c687c694ab183c305843f1dc5282e0188ee3085710ac8ce49718bde3082111c73112910076111801c8aef2d3c32c8d6a803b00749de8d668ad7282ca698d7884cf2bc432c8cb084470efc00e4149921215dc2ea40778de6296200ec07704ce1bbc3928225003a05242b58d8b092627bc133414984ce1c94377807714aa052400ed1cb1e82088c6b386ef0e4a472c2c6950d24c210bc6fe868712e2451470b84b708e205fc11d82350a3241e400e42238dde1c948e58ef70b1a1adc36c897709ee0734627897f084a38d474d821f048a1a0403d8eba829315aca02856b14aa099c4bb8c4106a601f411181af029129561128266943f194453249ef8e4a25dc199456b84ce18ec3928077268a0a4632b864f16a1099e8fe8a55153e1afc133856b1bbe33746928ef71752287c54a89ef0b1a0a4440b8c8501ce0eac67787c11bb644ec9a84a1f94aa15ac1338d2506a601f45f8456b94aa15ac50f854f1549287e52a856b04ce47442a18dbc85231adc36f82908ad7287c52a91c1143e099c52a851d0ad628ac2a78a650ca22a822b5c54f0ad5287e1338a5506a6317464d91d10206150c0a58f251362345435084fb1de610d403e8a1f043e3a6a64dcc5d06a6099c52a91fd1936040c2a18f2518ee34542de8ef3075601f488f8223079d326e8e8826698bb0d4c1338a5523fa32844c68cb100fa196457882d9049607bc0fe83c3858a052a133ca5504ce0f0c2498d8a87872954a02826794aa)))) (q (q (ReplayFast.packedGroup 6 0x9436080270dc6217c3e188670fce1794380863f8a9e15345c88f1f0ca22d72172c027004a17941724105820a2d8a306c6c10dc621743e582ed07520c9c0978ee0820b15348e3812b026a234c7ab8c710c7e0412172c54d05ca153436086e310ce1f9c42f87c314d917963608027004a1b8c42e87cb10be1f0c1d286b70b1a17943a59513137618342628ee1026a04bc8e3832705da2d824ddc6b70b1a0b5c3a5460d8866543c4b7810d0d563b7c0fb860c8e97153c2a3874b16f6344ca5d91c68e9754444dd939f27e517962c680270dc209042f28b6f08791796013858d04821adc16b42418a9e1b04371885f0f86090440b80e7238e45ca120c54f0a8e48f2012c6e106da09042f2874b1472291c2a48a3f16620f340128efd1dfe457a3a5c6e106da1d2c35b8f3322be0f340128efe8bcb09044fa82e90d82009c3708a351472291c2a48a3f28162cc451e8a4909da4764449885f1486214c2f2806d148128d612086b70b1a0b5c3a5c58d147e150c51b8a3b2a2228d2120c6c1004e1b842a6854f04822d7c5ad8b69148e32f461e8b31198a4aa437183b302561d2a5adc2410a9e151c370858d16b62f0c2c683a516de33925adc2410dc210f45b78b5a96bf0ba45af4b6fa84e1adc799915f030a0f343788ed3011d2d6e120858d0a9e151c360802716de310c5ad8cc9102e039c9544bc39992544464f42418a9e153412093bd197909062a786e1074a090435b86f322be4ab25ded3491b2d1d162c7874519c92e868b887c697330e942c68ce5008e2f5c21994c7041623c25c3c76d1d3a514a5acc7310b121ae40fd915f05ae0b645ac86f1026e0f349a7424183fe01b41204b59874a2d62573c65315cd2d7e1768b5e96b307ec16c8af904320a4c0c082d1001a16e418c424186da0b64642824084331bbc39282189663162480c4a6da4ae471c0f180e71dea4daa52dc7251dc9090616c824094ab193c5f549d98ca6276251ac64f148128a635c8a54944f290432b89dc8437086c5eb4a1392de1bfc7539529221d26b6598910918ed26963278e86862f0c5c5a5497b8caa29a24b8c6551aa9256e5758657199524f62c6860d28764dcc2f7810d127923b63278653166123561cc8ce484830a34149878304812216771860a90e3528456f48298c9e286207ec6af01f91e2e2f689708df31bcc7a040e3821e038a317c6db0c5d11ee3798ebe80cb0e94032446988f611a2337c69b14d9037e28880de8cdb00b444245f38dee1be2279c2251a6910ae2f7842a89c7020c73840e189f603820b1c6c502c5036606c84f2873712eca8e4381833620a21b9c19506e50d7625e887086b30654a4d433f8da2235218bc02919190b5e3988ee4820b041429f854d14510416513854718cd02e6082895b0171026604c82d681ef027c02c84b6817304140fd80b9001a0bd435c86e1062e0e0407c84e3067e1bcc3c580f71dcd0c5e05c8f1b020902e6082831701721b6c22f91ab15f23c3413640b9820a02e4370833fa77a0a2218bc105074207ec18b40b9820a0e840fd80b9062f0b645689051052502e605c81059896041417986dd068e089c19f41058be60d7c1ae839b020a0d6418b802f0cda0bd49998167232119b6170835f07364bf4336866e86bb17cc1ae85f306be4a041e68027146a4482336c66b0d0117ce33687310be64c72336c66d0dc2188c32b891c8f470aac121466d9ace051c47040fd85ee03f419e8e988c7f1c9c62c431786be3a6418b4337a3822e1a18bc97b00560d9207ac20317860d7c18b80f506f904161008105066d11665ea85490a9e284a20cc4191742301a20cc5490a86300a1c8c5490a7e2e6218dcc150a8e2862110c433250d083e1cb8f36820f2a9450c83ad148103de1318220804f041c107831b004e02e61d0858d021e02e421a842503f62692023c4330c1d009e083820f004e1b8400e831b05b2238ca82809b0f463212013c31b020e051c107831b0d6e10640238af914da009a023c20f020e541416c868108321a1c37e88e3063600743708b3503fa07bc16280f706da11641c882491dbe10940234459860a3a6a20cc20f05b21a04336810711c64ef4940831b003a026c476847303de18fc74d82c51dda11642128419177a1262476c1070636083c04d82d92a0a0a3413183bb87763a6a07bc0f70a291e8e0f782c51ec603ec5dc83bb884a3b7a07bc7a301ed0c6e107831b0776514c16c93451efa1a04899872518e50eee18d8107041e1db4211801d2502514c47180a1074a0b6409b8681226607bc5dc863f14b50c6e107831b0776041c9de809b11da26b218dc20f063619b494e431b841e0c6c1dd83a5020e0b640fd8f0d15a201ec05f431b841e0eec35c94a929860e9408382d903f600341498177063518fe016801f11ce508c016801f074a18fc0ae8dee8777083c1d28107003a1b8404d8cd1194e02dc03d920b07761c945ac945c99a30b6403681ff11c63212653c20f0136041c9de8ca7135b26b48e294f31e05329e10782d90d023c3433680be97973acc92b8bca990b52ac3c1828c98cb152462bc5431af92e8629f8c1281370e9404d83ae96b311d423b8459088d2cd65d094aa95a32e841224a5b85b20a4c14781ef298118fe1cb802d003e3b6413080be8adb18ec540420f841e131e435872505a215b2249c5b5098d) (q (ReplayFast.packedGroup 6 0x9c11181bb048214fc4764241820a009c012811f03f203d41118b2303771ae436086e310ce1f9c42e913b07421e7432781bb0a7e1cc44238dbc8447122c07ac0270dc2088c12080f525ad090608484392735088e111864f04f1088e36086e310ba44ec0848215048107e611182e5023d03f607080fd03f10aee08482150746038c15d42239ace00944c5811f804a088c08f84590bf64f3c1c84459823e088c012845908e619445c1853f170911ce239865116e911ce21984732a1d11661c88c5d1df507ce6a285431a85047e01392b903c6088c01286e1023e0dec3d585fb25ad047e36080270dc6217c3e191c701ce4ae40f18223004a1b842c28587023e06cc22c81f28b0f009c95c81e321da1b04371885f0f86471c0738b5105d2009c0a5821309d2224c342458581ce1b841d28b990b0a162422c8ce48b0b1b8466892d683e703c435a94a90c16183c0f985b3233205940af456b83fe0f0e04d81f28447009401382230786193c5cd853f17250e461c88b8f0a862e421e1c6c10dc6217c3e1864f238e09e40738459130906ee2c387311212211c0d181bb1b363aec94842418c9e34546928c6d09e5088e012822304820f0c327865323850f0e04d83a50206052c15d84fd035a0b12120c02502061b8410a8d67029613f49d88435084a0e9416c83c317720902239c585121204ec23b4241966a06b601782d917720e5c52641438e6209040784105804a050c6b58105004a06cc0a18027035a1624370873101e233941d28ae70483176c2d689331d4506b60d686c108b21b8c073885f0f86471c29f8b6a835b35ac0d68472823f047c37f8948835b1b0462e8459035a2da20a1c143004a041412084592959090607381010d82009c371885f0f8609020a1c027004a04140a1845908e7088ca574459836649ba0a1c6c101ce040c08090f716d1047e2c481b30296040c0c689b1087e10e40a182c5298e2622082c105023d0b966b58024820b1b0401280272262041497542a589f251b43974105a94a2084327898d18ba32c466e8ccb1ee63352012c025020a286c2a3854d0a9e305c5f68c0b184e28ac2c28bfd2a2219546164105804a009c3608105148a1b8c42e886722761f9c17282a514ee152454c845919d62ab222cc0270b62395c1d38ee10346175a152c2a505cb1b040128027020a2914371885d22762a14a16854314ae2a6422c897b05ca2a8222ccf3906362a4480f8aac86371c9c377842f142637f2082c1050a9e15340128027063633046c78b310b12368c1d6936d1dc10c6e08282a5804a1b0401384f70b1a2f4428a81c3035b039c87b41058a9a151c01286c1004e1b846be86e310be1f0c5e8836d0386471c0959064804b009408282a50c9e286450784590dc2303432881ad14210a960128105054a0c6c10e865114210c6e01282a5020a2854507854305ca285a152c0251052041601286e10a9a04146068459177e193c3288c0917e606b615286fa820b153c0128105035a087418d85852a222f8a18dc21d0ca22fe20d6c54f0a8e2f9c1728c12820b00940828a55145604463278bfa820b193c18d40778c9e3092012c11100ee00943608027035a1b8c42e913b08e615ac082865328662cc44f993230cb6197499a89ec820b009408881048ad71b0401386e310be1f54370891d027a4424a44447380ee00943708653123106b6239811180ee009436080270a9a0444371885d227615ac30681ad0ca617943288587161918362a6854f19fd15ae2a6856a8bcb50cc80c8b2b2646197432d9335164915ae2a38653163906b601280770a9a2c8a088c54d00ee00945744077804a01dc08881ad043a194c32889e0835b06b490984330ca61adc4f286510a8627844f48a1307bd11ce012865313b906b632989de8223009403b81058ca6193c4f54077804a151c2a78077035a1614082821d2a222bea082c0250a8e153c03b8105004e18340d686e108e604442c288d488e700942a3854f00ee0b940d6c1ad043a2c42082c0770a9e151c01281050b0a11cca88821d19f62b92239cc9d05cb10cc79e896e820b194c5774077804a0b9423981050d82009c2b586e310be151c012864f0faa26b432880771aa111ce2a78547004a11cc172c2e511c111ce5978657066d041636080270ad61b8c42e913b10be1f0c08285e5263e225c073864f238e2df45da8473264619745d745e58a8e00942f28aff0cae34522f2c105004a2c62082c027020915ae2a3802512b6193c65082e59456359a120c64f238e2dc2082c54f0482162c6af4025820a2d64012421b8c9e15aa082c02517a239d410d864f0c4500963608027004a1b8c42e913b020a0b9431f85890bca2b544fd901910b228243b593230b2219743ab8a028bcb009c01281050d821b8c43387e710be1f543e183a524ae3c7c0f193670bca009c012810505ca1b04371885f0f86219c3f38f1f0c9e287c35a87010c7f18fc3a5c9fb0a9227fa31fc6c10dc6219c3f3885f0f861b8478f865105090b9636080270dc6217c3e186e10b1a0b9431f864f1732280231fc6b7238e039c8d086a722bd17963288a2485cb0b949f984f713ee144c219851b8c9e2802172c6c10dc6217c3e191c701ce146c40b93e70c9e10cc19b41058d82009c01286e310ce1f9c42e87cb10be1f0c2a685e50c1a18fc08282e50d6a) (ReplayFast.packedGroup 6 0x162401782d710aa2422017d1fd01661ae439883cd005e06141ef8329011e019c20480f4830b0aec189402f81660efc059830f0b121cc42ea85a90b5e164448481b70626080c42b925d23fa009410081fb079a0be40518315030a0f4c0738ab319d213b403391fd179e080c35c84570a020904627802f0d761a0420d865b0a1e204c89d864f0e2237d2187c0b324ba0c4c101843c85f308040fd85890d5e1a8c17c830f071a05949f4431381661ae418986a911690e4622b8418871b3a142d48067081e14c2059c0b305ea26ac09e4243817a0f42059c067016607ec16c8af92582090a059c391084e02cc78c838c884f109c8a8438da3fa0e321c8c39113562be43378934872347f461180f107190bde4828c98816702cc1c882f70b1e019c20384ae8723103c03340b3a3fa0f3417b858f0166023c798945300ce10ac1c640b385ee02cca09869d0dcd02ce03382f7016635ac1c8843c8167019c20480b308de2112239c64f1ba50bde17b845989021b9c35189ab1acd11466458ce3075230aa17bc451135607ec17b82d915f253043c1824288a347f4012924687e70fcc60d402f88de10f2011c023005e38bc24c43f387e60ecc5e28c3e8833108c23743d3804a4a3a1e3c20312550e360128d1086af15ec9b88e3885670acc55343298de22e9a18bc65315550b960648292859b53bc55142bb83f6080c6b3425b8d461abc8f14241882214da111c8311bc5061637b86f1011e52440c2420fa31e14da0fcd2bb0e9a00c2016c02d088907d60a29050839f04c482341bb8376185c30c91268377438430a90ea830b12dc24c41439b76372c2ce8df08283193c6174111817a0f4a080c6f10b063ba207ecee31cfe3a0a07ad30d251a383206cc96f030a4654237407785b2089c6a78292804b083c06c8077184e009407a91d10a92302a07ac07701b2305c2a18c2680ef083c01280771ad603f203bc10100ee03f408880f501b2009401386e10ca62b24558813d059a1eac56086ff01e20bac940838d159e25d45654111874a03f407a80250dc20b32080c07701b2106207ec07701b2193c07e407781ea4f3c07a80d900ee150c3278c1514562faa07ac0d901ea194408040f581b203d437086530ca22e64563410197e615245fc40fda75e302207ac11101b303640128d6b01fa036401280f503661b843d5814281eb03d40dd81c301b217e4013810103ea21c406c81cf01f904060dd80f527ad03f607e82e501b103f607e80f50376070c36080270dc6217c3e1925703c60ba495480e701b217e40a081f5020221c20fac6c10dc6217c3e1925710ce1f9c3ea802903e9050692b81e315ea5274080c3f1222a23ea07ec1bb0279036606c802502821b040fc80270dc6219c3f3885f0faa06ec07a813d01fa32345a583a9226e09d41ec40fd804a03d40dd80d901fa195c8ff8549168903f608080fd1acd03660fc81bb01ea00940e1812501b2081e2d58d6681b3009c95c86c10dc6219c3f3885f0faa0c5c36080270dc6217c3ea885d0f960ba495492b900860ca432b81e5116e2b7c1d48b9d226e50f43a4832720f60a5c12d88490f62178c06c945083f306ec46141f58d821b8c43387e710be1f5495c82e92552010c1d49137156a0f620ddc0f50d82009401383a503761b8c42f88670f861f543f383c703f2163c0508f1f1f12062c0e181a3036605341ab82bb173a3bd477081f5040e0eb412084590446325a120c451048211661d2858f0142062c0ae8b868483152464341f9804a39e422c80250482474407a8027074a1b844c581c32572078c87681f888b3009412091d101ea11646b185491a91116607a93db004a09048e880f50a922ef21e3c0e702021c52120c24101ea1524209424181ea09041e3845198ae363a1e3c6e11731090607a8bbd0d8206ec01386e310ba44ec07a8f330482358c6b88c6d1aa9090632a84511b7231b46ed41bb804a39e407a8025037647448da8cc0837703d40128ccd1cf203d42a18ce081eb0f1c01280f50376090410e85fb0f562c021e3c1bb04821b84181c3a50e89090601280f5037617ec8e882410c9e194c5918549168509060dd8241004e03d401286c10dc6219c3f3885f0f8647442fd8f1f0c9e262c5c985491751090612082e506050e4603e886c86af082418c83570d5a3d321abc20906320d5c35692928607009407a81bb0482087435a83030dc21eac16694cf01e21bfc940838d16be2ba4013865315e625d4576438d8dae124a181c1bb004a1b841d28241059b163c3d58ce48483009407a81bb23a217ec3278ae2844702842c783a50dae24c44bb83c705b2047c0d78f7d169e0b340e88b86837706ec107ce79004906ee07a802503762d4410781091ace272c57d420f804e359c5c58afb2572078c02341bb804a262c01280f523a21b0401386e310be21743e182410376083c3288b8900da471c6b0850b0bcd083e3288d448377009c01280f523a2088c12086c10dc6219c3f3885f0faa1f0c1d285490ca22e0c67992b9238e078c0739367172a2f5c0dd830302ba083a120cd5f0a924daa111c02501ea4744654854926c907e60ff856b05b232120ddc3a512ee1b5c1e3811f041607dc35a8cf1035e02fc75480950bde0e340c18387051d047e67894c9017d04165eb8ce481eb009408f8d6b004a041408f81f901ea))) (q (ReplayFast.packedGroup 6 0x347490c8c9d0d9e00345bc85ed00da4f743188aff17ce0844174919b0f9a1f0c92b81e303ce43b468a4101a5fe126c97f81011c4a1a02080c20502020914118916325fe347a166c20b03ee00c2102c60b20364bfc78c85f1020215c4122823122c603c4307843728d50406166860b25fe040437f870306fe0812166d2ff0d563e341668356820310d433d8100886b4bfc33e84970dfa1344102c5750a0e08121bfc67d20362ca48ce42458e621a1c33e84d3189d08c697f84971f1a134c390422780c6021c2619298819b009c11186dd019900be02d802e819b088c2c68227144618c411885130cd6088c1bf80cd276213dc32780668463088c1138489144618c4a6b84d70452101c24e86a709f213f41bf8511086a11b474d890b0956163435b844b048a07bc09e8230895717e41d28d66893b17e435b82231446089ca6b849d080e110c624846d0ea5127604d8d668913088c5118489044e1adc114849d29ae18c4217843b0852135c3358c9306fe4dec62483cf292112261a687331e22122224ec6b7044e23a435386af09f20dfc93089731001125621880f089270f34047448b816a0f2a240c4bb0942137a23fc383080511c693692530a561324506912c88d3192c0c6402d803e00b222cd025092903961f880e488af37943d141218b060482228d4e113e110fe87084c921cd10ae00e913c884f0c7c14444238d661bbc391914a8833385c4c04413a70a2c7c50543f78dba3f241138b04853f4674305805b053d0fbe27985971a410f4e1d289568793409424d43c796260eea1e1c58d021a3a5428b43bf8afe0efa0d6c1ad00610efe27c8120874718a438741f3993607ca07fc6df167e03cc07f8031093a115c29b43a185fa12aa1cdc4d90d01086e10d84ae872b07bc0fe88f11771080e632820280e701cc74d4391a06e05921b2c73322910d863a5854d0a9e2e42142c6e116ba0a121afccef0ee227021a3c42f0199058e89d87cb02c50cee42e886722761f9c386921d07b10be62fc82f8854b0d4c63f420d8afe0a92104c209041901ce27d807283af075c74643338de2463c82586ef09aa45542df4329801a52aa18cce0507dd068615481a086270ff41cd406780ce150c2a78a8481b31ccc37c40cda546036203cc079019906f6182902482bf0e7c31e411fa1da03960af804706260e940af81bd04461b84305860f29722f5c35586ad0d3e19b408f831901ca0a2486d846d05b22b42072c3a5296a182c35686ab01ca2f5a18cc15d296e1e04144411f874a0f24435811e8627057c02381bd16a103961a980f301ca05a40a2415f95e21bbc392815f23960f0a0afc15f127a057c9c2842d087e3a6a0afc6e1037a21143078313037a04f457882230e4a1ad4370846923320f2436c86ef25ae50fc4bb81650d5e191c0d7815e86272bc411186d9037a1b842db935711fe4b5a0decbf104461b640de872706650b2e11382ca81fb10fc21680fc80eb4b0430594c7290e01d216ac2d524c90c4623f8cf10d010c3e398832885eb396c3c242f388e20892118c16504610bb66dd8dcb1bda20646b4427b881a09ea173cee31c5d0b3637e8578859345a462a85de822b04549f6427ba2ee3932118c4b127d108be3778f4b122d086e70b846e8407104c6c741fb9b82378c29e8da0822b04542a7854313c904564f48547165d019e6d88547153100be02a94b4801b00348f6800d119a0452006c0670746003408a82c904f63442006c8a7001a1164033800d03f60e8c0068203005e0b2410d40f9846203e403f4219a86e1eea101c00d04322334101421b84f6359a10cc21b135507ee17a89ab078e1e3a0c0cad31be102ce0598dec801b003418883a3068e045410c82d9030100361d18347022a08640fd800d0632086e57c82d10b7108661b0820380ce491a0c0c21903020a4a0d9cd990a9637720a0c021081a17da085d145244a1c7205cc49d0a69019e03382c90445019e11182f300ce080c17340678172088c0a0896900cd03e6a34833a80cf088c0d986df1ace007417981410dc21ae403383491afe0e8c07c8e45108a086c1b24067869235fc4538a2900ce042c166839100fe1d4a10dc42308ae548c41f86f5204d06ce111814112d2359c11186e105da08bc0d9821a85db0d2414442cd85c60c3a10dc21b28590aee1fb8576844747f40124201988214fc2a48c74828347f41a38024822b0454101820c822b47f408a8313005e0d840128bce822b04548fe8313079a00bc3988a290ece08fc3434115a3fa00bc1b08313004a2f3c1af8201022a379c1ca824d15f2519a08ad1fd005e0d840128223040247f40178361062600945e7835f077e0aec0fd83a105b20a4c05082cd028206941ed87e122760b3c3f287cf0fc61f5436382ed19223de4a39943d103a4c8c193814d20f6164408a81570f1a4b4c437865d256625046e043bfa3fa00bc1b08313004a3112100d1fd005e0d84100439599322abc61b81a50fa644da1c6c45117922f6a18ad1a919a50c4e8fe8e4b072a07ec16c8293001a0bd40b68f36861f517470542f9a6b64d0a15dd1fd004a00bc1b08d1084ab10bc4874201804a453467641b7836e04e40978f68836f3e04098903c8283050461941858cae2ce2017c3a3005d03d607a83b3075a30ea07acbc107562f4a059cc8f04aa2d32017c6b90166) (q (ReplayFast.packedGroup 6 0x437c87280c1018e3f7c85790470b9a0ae43b080af8f321742056c467018e15ec85740798a3a439403c80af015a12f4870904701860ce418c8f87039e0a5a18cd0dd080e000c06480c7009e11b41da8e4f28fa1ea4262429780061ab435186af016e02d47678f87052e42bc62a8d591fbe436401a8e271372035c137827321060a6e18c90d4852f3e1c87282778b9a12a49ac8f868187439403c9047098243ac874851d05363e1c0e780c3036a42bc3c3927d0b9a207c3cb855521f6007413b407980f20a6c7c381cf052d0a6e00186a30d5e439406480c7009e436485785cd0a6e101c2368e4f1cfe51f490a86110e0e1c6426590ea852f01e47c390472a9606d606190af0322147400190e5133e21443fd831d000a420c70983d5052d030e28e8003016e02d462a8fdf1c121d3c93690470ff6420c1c1847f036a16d41e74079816e02d486e80c31fbe01e485780c71ab2436414d84e7033a411a273cf87006a02044674079a1ba068c2738f8701920ed42738f87019243641eb829b0326030c7ef90e50b9a01e42bdc12f208d01e6040923f1246245403c888289cf064c0618fdf21ca00d42e68c8309531d543cc8cda8187439406080c501863e1c86c90af07ae064c34a42978b9a04e47938c828007000c02bc0571fbd000e03880b7016a000c8578d5921b20a5c7c384a90b5e212a254c29708cf073c7c3407189524392001c2971f0e00d400190e50b9a320c09c87510eaa4a943cc8a052106119c86f808d093e128c0384467852e3e1c01a8c830ea24a9415cc59521c90a5e0608fdf21ca0a5c86f84a7018e42bc2e685950eca20442734297852e43840648003016e3b3c768840708da51f4232852d1caa1a0214bc0c11fbe000c872829721be0ae424f84a31652438a15cd0e5097a031c857835d1016202494a92a50572002422783238a4e411a15cc0c1011a3f7a14bc0c7215e03047ef90e5094e01041ae8323101101ee8418071a4fe438a001c00321ca171c8734003a1ce000c87080571fbe01c485780c700f6161c871407b818e3e1c01a90e5097e414c87280b7093e129c9f190de80e3020403190e5285e01c487284bf00f63e1c06490d9052e43542d6880b10124a5495282b921c6226c29590468573439405a82b91d1e4324761826f01210ae624f84a71c4a102486f407ba1ca12fc03d880b0952137a03dc035259a320a038d0eb00e243640648f87019642bc872886310164b3415c8e0880e3020403190e5097e0a7471488071066067c8234057818a03041244003a1ca439c25f800308ce438c20780571fbe03040628f8721b20a742d690eb1016389496684ad00f5015e87390e5097e015c3b288110b59015e873800308ce438c20780711f0e032486c829d052e43ac86a8e25093e463c74787790b024324815945703a2015a038d0e5097e16b440592cd00e1119e87284bf0b5a202c40492cd254a119c86c80c5019603247ef85ab215d119e8728ecf1da20a6c14e829721ba43ac86a85b11fbe128c74790c903a2165486f805b00e23e1c2bd80b7080e11b40188467230a1884a2245b1a1aa03047c3953721920a2c8c9407ba702437a001d0e521ce12fc03d8fdf0182030c2d68f87215e439409c805d1016201c9668373000601ba2d6c4e521c901ee87290e7097e01ec85780c71f0e00d40f545879f0e00d487284bf29d501ee04090e521ce12fc05a85870a3a16b41b9805d00023e1c06490d900f6438c72485af84de09f413990c91d86435203dc05d1f0e01ec3c445ada1ca1d3c40384df094e128c86f90e30f1211b42d5cf87006a320a2c3d0e7032a020487284bf0b5620cc40288070ab2137c24f84a30b0d16ae0d1805d1f0e01ec2eb89368b0f14e4871458590963a3c137827321923b2486a457b8ef240aa2bbc41b2871062e0c5824d0d1d15ae1d291d9188e0eac42f886703461f543f38f1707b20afc0a68cbb1ef90b9e0068b92841707fc08f41f7803a1ee204cc1f704160b9a016c1a7074a1db4a29802d0812123c5dc888d026e02647014531826e1ed47be43419cfe0d02181c58f074a3cc418145119f12490c09b450f8a1e039c67787c10f864b0c3f1894509e9143e2c780a1074a3e240c581a310f9142e1d580a10a161f8c3e187d519de4c6c4e0450ba8ee4c3c0d182bf1e2e04dc0a68ac282bf1ccc0af4507869a3d12264cdf30ca2194c3278d6d16a60c0c6f444af801a070a255c56f12a112762a0853d13fd0b4e8c682d289131e5492c879724fa035c3fd81570a3a112e2ac85bc863f0d3418f4437a93e1d2221ad3dd004910b68e68cee8233046436588e50f9e16443f2933d0bb10fde3638325288e477a1abc2e9075a2732118c4f70da23d442168fc2823708c408d8c9d11c60d5c57f411b86ae2bfc08d8d1d0e4a346437792711a2a1ad48a5865119e90d5e3298d188237046c68b83570e0e49c468a80f107ee0dc44a343f7823647d40f183f7216a0afc21a8d190ca204dc67a443584fe2bfa1fbc3ad17ce1c1c9388d1506ff47b407843578cba3462122c7e71a4d08c60068b788237046c9388d14840b2fdc7be411b87ee17b493d8be7040a19ac68e86c71a32196c57f94d1189a046c1d99040840b00345bc82051a36009c11892711a2a4f7495c8be6846334640f190ed0461081668c82050463193c68a4205a97e) (ReplayFast.packedGroup 6 0x640bb8e471fbd02261748d05238d0026025808925ae0024064878b23390326044804b29ca002486f80938bfe43a2044cf6100960222004c04b00124b5c044cf8503b9002628e808921c200640648f870126127c87284bd01ba42bc004932d0eb20422004c49f0112438402580191136113c87180091e5e01bc4c18fde81bb12f41ae880b252a4b3422780091905024e04490e100960064881840921c6024c44d8fdf0ff205dc0b68799215e420c0c7875d21c9032628e808921c2012c00c9183215e411c0c880c92206102487290e30eba498c44d40c9832202248708019093e43941ae93f50eb9022602580590c12101c22081a700323b3c768808901e603243039445230a133c26b813d08ae3ddc52b40c9800203cc92582468113012c02c8609080e104c220404b8032022402580dc818f1474292846509aa439a025c0c721c2032420390e500963e1c0449047003217342e390af21ce1354232851d02ce420c3fd917d0eaa042670480b68193012c7c390e50112031c87090470a12006486f92a325ea1d3c93680c90b9a030c857851d0339032600c92f50eb220443aa87fd0aa2120428e80c880970224000804b020601fa06ec10314a1031e06e84f70a3a439422480890002411c29985370b221b7c36b80c71f0e460c025807f215e04242e681d916f634b45f483b705d20fda063c019210a031c8be90af033b1fec0aa417d9d7205560b3908281bb0224191811a8187171c87384d50b75022608190e50032000406e8155086605f40ce846d0186022422e81a10b9a171c85790e70382432c2e086d50781068654a80cd153502268748019043202248738525208d030e6fb86eb0186086420c419da1d2006487083231846009c543417d9ec203740aa843321d2439400c819d08ea503c0be930121c6128c7ef8177215e173454a8a970c762a6a0cec0fb1ec2147406e8155084a10cc02c90e921ca142400c846d1dba43840be819d21c602b624b84d30159067600c889b09461fe47ef87fd02ee15442e690ae82fb2994535863b14cd0556872801921be4a8c237853921c6128453185c721ce13547a885ba81bb43a400c8ecf0b161f445158f39085e4f3c5a386a1058a030c86f84770dce00343b6811501ba432411d81d121b243541398fdf02fe1efa06ec603066e1142064c78921c5030e00c85bd14fa439a05bc1771fbd02b68748c230c6606ec01384c88127374470440919d72411a044ca830ada2a1a00cc01921c9017e26990e280af009c8744019803215ec8578177205604ac8234019a08e015c00c90df1fbe15ec85781250112073c0958f872056460c874846d00be437415783e707a222b4325405fa1c2149c03c805f0102067404890e71d6243ac0dd918b252a114a048d0e10102171c048821721c6128c8ad4091a1d606ec0d040898af642bc0928339055e0f9c32588ad0af642bc19c831d208e49241b781cf02563e1c815918302ce11b484190e10a4e022202bc001024a15ec85783f523f6070201fd519011900667ef8019007e3e1c253857b215e01e42e9938080333f7c00c804d0096432481590e90c06129c02080570fda143421040578ebe165200ccfdf094e0104874803f04764324301801921d637e440587ed107610842a68640803315ec85790e9024a000403f803f1fbe08ec86480570c06003425380411d9e3b4475880910f3e1fb420f88cb08420fe400c83fb21c614240f690e101d63a248158e5916ed024625380410ebe0a0c0494079898212fc8758eb121cd01c625c8c4e80af15ec85790e90c06129c02085950ebe1e7c3f68167083e1084815801901d607b201fcfdf094e106c86c8057210601c401f84e080e312f425d84bf21c2438c873840f0956163c25b4057894e000401f951b1bf2138487190eb097212fc6ff90e721ba0ab415b815521a900fe40492a50b29000e25385a68003015c00190e7016e42bc87285cb097e020403884df1012201c40692a50f320d640468001007e00d41b990c91f0e08ec86c82c1012101ae253928b0b29016eaa6879a8007000c86f80b7215e0374872805b0192030486c8fdf094e16543b087650f3220446fc90eb05a643741eb85cd0355016e02d90830006437c03c80b7215e03747c3846725ea1d3c3aa80b10f3206a42e293e50ab2055c06b904680b7000c86f90e500b63e1c2338e4700ad016e00190df016e42bc87280c9018243647ef84a70b2a030c3b187650f7a20446fc90eb05a6095c86e4003815a01ac7c380c11fbe02dc85780dd21ca1d743cd881100b6000c203840921c2438c251835c80b7439405680b7215e03743ae8795254a17340358f8701823f7c06490d9089a023402d84a30812438a06ec191208d000e0608fdf00061a8c3578ecf1da200fc01e90c920560374494406b816e42bc872806b08ce411c0c88276818f149c2ee40b7818e3e1c0e781b521be02dc05a8d5921b231547ef80c71f0e439414b84a321c610240be805b800602d4137827d04e6432486a81d300b6393c13242979c121d449528035011906d605b80b518aa3f7c0638f8721ca391c06384668187000c35686a30d5e02d4767826f04e60a6a03cd0e50a3a01e486f80ad01863e1c97a874f0eaa49b43cc9047036a1fec86e90832916067481582970573059c85742978b9a336a061c0ad00f2))))) (q (q (q (ReplayFast.packedGroup 6 0x5c871800309764392001c00921d600cc86e819321ce005c8718087000a40ac00080031f0e00dc005804880070024875803321ba439c0008003007e002e77882a08007068c00b90e3000a40ac005806321c243940018fdf0076437c28684a1002900fe019803f21b9002600480031fbd012602e8048801300cc86e82a90326005c8718087000a40ac0048f8700ba00dc024d21f1905002600490df0066437415481a3000a00ec8708063007f43940c9801721c6021c00c8e60807711b40fa4009802e438c002902b0a1a002400580150942439200ac01721c60ff4002902b008a006420e83e50fdd002601990dd002e438c0438193055200247c383fd000a40ac286804500324a649948eab0eee1fb49508793083a127c2528fdf009226241378cd70e6e436400a8e6718f64352004c05d243e0022019c0052056006487285cd00663e1c01b93768067439400090e700063f7c14090eb0b9a00cc870801721c60ffc8748fdd252a202ca8f403380020a04875801721c6135401980bf09060a5486a8e29101e0c4c41590df0cc6101c23686128067005c000918d09063dda00bc00500063f7c02b8049006600ec86f84ad08da005a01dc033007e420c02a90e70336001481580d300321cdc3b980b1027e055a019c05521ce4384290843f000a40ac01f908301a6000c7ef80190076437c01984ad21ca171c1c0855921d227440dd86331506512c6d7405780aa00f48734055800a40ac0018fdf00aa12b486f850d008a127c01f908301a6006439b877b0fe2024c21040559652437c2688005205600fc84180d300321cdc3b980b1093215640ab8197208d00fe0018fdf007e439c0b490af0ade134482190df21ca015424f87e9000a40ac286804507f2103c20e90e10fda202c1ae4055807e439c2b78ed2807f43940018fdf0032171c0b4803f215d01062e38019007f065402d81a8807b3e1c87280052056006401b9484802f1024895853880074394002902b007a006401f90df0a1a1654001875f002e06fa01fd0e5000a40ac01e804121c6128c25d803e8083015420390e5000a40ac01e80190082439c2e384bf007e4ddc24f8f870a72013c236912a8083015487280050002010485785cd00ae3e1c027846d028a01fa020c055080e000415680411f0e11b47868f3480830014815803d0032382470c849f0a7212ac2ac8041210501568728005205600f487084bd007e127c25190e3081202b2019c0052232000402a84ad0812111c939805900664d84166888480b312b45944041800a40ac069874f0ea202c495281570002066c0cc90e721ba13442418d3d008100ee4628b150e6d00d6874804f0b8a439422284410bf2127c26e880b1076009c3204013893e128c22080551fbd002601d8c82800b3b44767800500123f7c0008051002600247ef800502fe3b3c76883de8027457c0514009800a171400490df00263e1c01a90af21ca015e00c8e0900f61d5487387990265010686a808b21b100d6009800921be00140b39083208e3e1c2e290e5032e00d400c8e191c12127c251874f0eb2438c058881126be156443484b909c9004e00490df000a00648728041215e059c8c1908308da43a487084bd208e149c0cb80d70026460473582951d4206ec02f8c18808300142c4936c8013411c02080050b8a0064004851d0a4e149487090e700ae059c85785d10f2a4a94046849f094a408c8714057a106035c0cb84d5000a01042c485c500323b3c02b808d0eb61d84058879902ae17442ac90af0252170a02bc4a721c9002602080570ff21d84004808d21c2127c252930121c5015e00285c5003245f43cc87fb0ba20ae4841400991624392002d04700b24384293800921ca01ac86f80570b9a42bc03c800521ce012c00c800121d211d409d81c1001a3b5c0b3842701be420c6e78eb905660a540dd84d9017d016600490e500d6437c02b85cd215e01e400290e700b2012c00084d5015e14742e08e511bee1b5433a80c9051101e600c84c1097a136c03c90eb21c243642368f8726b21d449528585016d015e03590df21ca002403e904700ae12f4870846d00f2092202bc00521ce01ac86f80570a3a149c870840709aa0ec494085c0819303cc53c405780fa02bc8708057032e0552057c00521ce006400084d5017e0a540be40578032032440d80570aa901f600290e7001242bc057807d208d0326929926d089e005c08e40af9f0e4394857800521ce01ac86f807b015e3f7a03dc019006a38243a88755254a1e64046825f140a127c03d40af9f0e43940b69083031e360a002d0470032067c29280cf1f0e032493680af023a42bc00284b4819f149487285c70b2201ac86f8009003211b4870853301ba29fc09d90ae8193006412e40af803249b4710815480d7439405790e7019242bc82384bf0b8e01ac84180d70fbd01ae0b6806b1fbd03260aa80af21ce43948238525097e171c00c819b1c4204243c390e1105a168c2ac855b231e438a057d0e50096006400080af215e411c064813b03823b5c0bb8167084e3f7c841851d0b2a3a443fd40c9815e42bc87280c91f0d02be8238009015e3e1c03ec07d032243940258019001a044c06780db0eba420c3cb848924fa37dc08e851d051102be87285cd00324bd40578754821336cc3f540dd8b9611c43c985d08193) (ReplayFast.packedGroup 6 0x2af414440db8146151c08d40d799de013a068c00d00ad033e75d80bf0e3a0abc34140c99d66013a063c6f30f661f1c2c18ed2808b02bc0228a2f1462016c32989da81870fd4376902d047e086439d40b7801a0db2057c045015e28ba05ad1e701ce01940f194f08163007437140af815e069c4ed8653146102be5198a25023e19640ff89da8147295c05180ad8c9e00a2051c6530ca2277c0d38a4a813f0dec08f409383ae08c2020c04114b1024617f94b6811b43b4072408b86a60e8203ec34f0c49013602680f880f71404120407997ba06ca037c02906fe00a4078805b158901ae00e91d88053238401488e3194100a601483d500be0094699405f8e564d12014c029194247b402f402980520e4c629405f89e600a46298d330d7a0074371806b10be21741d38821227641740a6805f0e62349469884f30efa00b469083ef0ac2190c856405f8052314c03583a720ba053427986bd003a1b8c42f8821072e1bcc3be806f005a37f46928d211eba341a014c07900be24fc27983b30052328403d87c11d66078c03e87cd0faa13d412689d51d2501f603d87c11d66078c0148ca109e60ecc363805f05d601f203dc029194213cc1d9831d00be0dbc112913b0f9601ec08d8a5d0f4e34945298369030d01ee0148ca1237a017a014c4f307661b1c175893b00521c343b584cd00f61f043e187cb25861f8c1938325226e5254987819703920a6413a86450cc901ee02f80290116294c279876b238e3e440738d070b1a205c08d859d17ca3482014c4f3063a0dbc43988790f861f543f38bcb226e4c3c0f1802900f5022e279876b0b223a046928a5d2712046a03ec32504220d9a02fc4f31a661af41b7843d003a1b8c42f87d50d16078c03e8ca111c21ccc4ea824d09ea0e9c02f407d89e634cc35e836f087a007437188670fce217c3ea868b03c60eac8d9930f086e01ee12682bf175a2c0a03cc00d16f901be037806b11c101be27983ab18a60e9c27982fb003a1af437188670fce23841cc8389071605742c482631a62194467c80a122d212dc5c3890101ee3bd2035c4f3072e1bcc0fb806b1a4a0f1416c87c90ef901ae2c8854307de1da408d405f869a3b0202ec65d25e5016e0ff8e7c80af015c0e1864f0ca22ea40d38b8880b3303c07840579a022ae202ac4f7078d013e0ad8c5100ae3224027805480af314402c80e503fe015a02ccc5106fa007c9c2936f1c7e080202bcadb0ca6321a02acf851459013e0eb9389000a150463a40498e561acc8a540458c9e28c2020c02d174100fe89293aa803300fc55e8019008100fe0248045003200fc5038abd27e500fe4fc81d7007d01260e193cf0a3501160228abd13fd01165cf8019a7120062020c9fb093a27f201fc6551401006600c8a06807b524c305403b838619745dd402d805a00ec398813c807700ec247803d189e0fd201ec02d027900ee23d8699284900b601680a1225100b601d95290922123c2b783970b02272478b8cf1026e3df48cb84b104c2393c0188c1901f600b434387250622373c090403b807616049a685730a0a44a404f81ac807700343e3403782c2160c52d92410e4a1a6c16c884d11ea3874341403588be1b6c29d914704b61a9c35581f88067069c1054019838627640e1864f140201b40ff80e513ed005e2c783a50142062c4464013840607ea005c3ab085500160028b211b1e41f432881a71a8900261d690b4800b194c6c74003816a0ac4a7b4001800600048734003801600f2000c003215e004c00490e5002e438c2518fdf0032002c7c38005205600dc0378751245a05a484180d301de1d6440884bb0002135405f84e5052a14f404840138032002c7c38005205600dc872806f0eb2204400b899121c5002e004801721c60004872800b009e101c236807f208e031c08d803323a2004a019c009001611b42039047018e005c87190e50976001408d8033112e00d2019c009001611b42038003215e013c82380c70236005c002803b21ce14b40198f2508823a942c08169096500ee823801721c6439425d80052056171c46487871022137a019c009001611b420384d528fa4a042df400ba1ca002400b90e3000a40ac00c90df008a0ff4250850d083a200c3f785590ffa43a401385570aa6171428e80c280134384823852700120014815801721c6438400190af00161dfc71892a5090a00cc873855b007e420a019d0e1002e438c823800900161dfc71884850ab24a9492c8033000642bc0008ef121aa001481580d10082420c721803b21ba06e48df4041800642bc002902b007f05a43bc8fde8077000477890d5000a40ac0688019178e390c1b790dd057a38aa019d0e1002e438c1ff84c30012002c3bf8e31090e190c8754015870a521a005c01721c64384823800900160ffc2618455000a40ac0688019000244b4a4590e721ba0a040dd90e88017001481580d1002e438c1ff84c3000642bc00c80011d9e1fd43fc8e3122fa121ca7a912d0ff6522c18e90e7210643741408f7707da3e6c75a838507d21c5c1174009a08e439424f801721c6000c8578001094612847ef90df24e605a48418197000a40ac06890e1000642bc00b90e300121dfc93e9259044e055c14a855b21ce315426c90eb053a0a8c86c828721a900260cb80052056438400c91348007000c02090e48007)) (q (ReplayFast.packedGroup 6 0x19444e940a3874a255c04986390e56472c0508083010e028c48989a712ce25f42b188270caa1f6c4e2923b0412236a051c3a512ae024c31c872b2396028405180b712a619444d040b78e56020c0438f0b0b2e209c41287db10ee02dc47c923b144223047c988de816f020c0438f0b104a21dc41387db0b2e0214790876b23da2372051c083010e0214492899b009e00149858f2081271cac049409f8a721b448b2853a812705d41d286b300c21c12047c51706a213ec24d407f9fca404c30d900680fb208c0b24061810e020404286f30de218e403e8e3300c238f203ec63916e61bc437980a102d201f400a826d011e02f424c407d8c72021c0428e651dd6216c69c8eee80f71624396814880ef228c039c6c713690186411920e809b2af402640518ca6273a026ced700f622740288911009a0ef4878404d810e020c030804d1dae268c03989790ac6209443b89d700f62274028891100ee264c03e88f3103a0e9c0d882dd027901de0268ed700e614f44bc4051810e020c0308ed7134601cc4bc8563104e1f6c91d805080e73b5c0398061009a3b5c03d889d06b623644d18083010e01da03dc04d00c23b5c4d18083010e003446c854b12f21ba44eb80779e16209c3ed923b01b22442039c6e913ad018676b86f10b06273c32782691385014600688d8809b3b5c4d9404b803233bc022403f81ae015a01dc6f3092500c688c83a500464744018810f01ce00bc7998021009a0f1401280a3194a35046958bef06ae2dfa018d1d10046008427b86f10d3a14dc107808f242e492c29a833305021dd2017c02f0dea0b1a017cf510b1a205c01084f70da214dc20380fb0f5a0e9401d83c300461adc018802f0ffe3d2c446803f21da024a01dc2d9223203ec028810f02da04340a691d11e6600841d286b700aa0a3c14980311f36078c03986f50e621cac05b804b22c61f1c01d404ba23205b41d2829301f601541478051004201cc0118f3304de474439580b70e621bd40f18f9b021a03ec018810f02ce05b40a686b700760e1c98b822b00960184a2e941680c3009405b806100f6419c85f832100ed01ee01284c9016e185c85e80b7299a01de5f08a1d034a30a2030c06120be3fec88d910b2172448c0c88081053230d201dc025049a0c149d28bcf262e00ec8914073a41e472a028c58d0d6e0e7480a816480470144011804c80ab4cbc1494051874a008c1e2938900a23d44219800d23a2008427b8f631e66039c0128bb319ce2a8c6178ddd06ae37c2028d38914560be40108024805f00c4727838e8047008437786f314561bc437b81cd1d96023c1e6811109ee373ca3f82d48043008401181ef00a9008e8e88021004600bc026c733239500be37a834d0a0e38447294023805e008407280df0dbe13dc35b804d004608e4028827b0dea17cc3f98fbe80a3013401080dd047201cc37986f500a2007433f853119f901ce2c686df01be039401083950d6e4094a1c877c80470134017802101ca037c36f84f70d6e008c984827a804701342c6802f23a2008407280df0dbe13dc35b8bb70a2e03b4a218177072a08e40119101082201ca011d025082e08140114073847a0bcc33c809e809b008407284f70b1a210435b86df01be47440269177005e09ec76f404d8dde1bcc0268e5280a33c4411e8752805f00840fe802f0d6e1b7c01084f722ee01cc27b80df0d6e00bc81086df00420394221858d0a3203ec3ff402fa9321bdc27b846108c6144c27b80210dee2104072844329061bc48c786ef005e16fc27b80210dee210435280df0dbe2d9c0f780b8805f1bd416482af056a3df2010d1d100423d4421284f71626446407d8031043e00847a880df0dbe13dc1a1853708b611b4678824a804300841d28076804300841d284f70d6e1b7c017805101c2039406f8e830bee3d2c9b4402f80a213dc010833d074a03ca010c05109ee145c07280df074a008403d86f3005e03ba03dc6df0d6e0504741405180a201ec06f807f1d060e9407280f701be01fc741807b0bea308207bc0770bed01ee06f807f0dbe1adc03d407f874a01fc07b84f70dee144a07bc3a501ca037c36f84f70a6e3f34203859109aa51f422180f70dea1bbc37883332906053c14682b5059216fa07bc71f1d0503ce37980ee81cb037c0728e8304421e2a072c6a524f5037636f80dd0dea46c206ec58d06aa037c36f86b701ba1034741881709ee25fc1d280fb1dae37dc01881d51e96076c1a0828d17b20abc0b68bde81bf039406f82fd021a3b7a077c2d900fe2b42072c9c701bf037c17e82ff0062109421486a901fa1df201dc4c905ee4abc01d40df85fa0bec1d2802e80a301441d283ae80ff4144172807e81bb073437e8b3681b700642168044813f08e43404067813e39e4033409f813e080c06d82790dc24b5c32881f308624bbc43d846f0bde086c3db924e81b7027c3278202813f019c081809f01b64d8c10a80dc81b7150c08d82130a86046c10a80da81bb02b45c040db81b6150c9b140db934a443204fc067029626c462e843915f613f427d82cd013d019e03380db01ba2af419b93e708661b8432992870229019e55e806681b70374327806701b6037c07285470caa0d1c6aa40e58caa0d1c53440df8c9e036c03380dd0636037c2a3897a81bf193c06d806701ba0c6c4b840dd8dc2) (q (ReplayFast.packedGroup 6 0x246a01bc54f000d00be5b2930e805700b44954007800e273c003802f005622e2017c00700a100ae32789c3034e19444b24007809a01ec003400f81d60012003c007027a003c01583550106021c0408f071ffa01f4850400f8056003c0038083010e020401d83cd005e00dc48988dd075a4294800817302ea1cac77494131acd00de007802b005e0f3401d8083010e020401b88f707524294800817302ea1cac7748094806f003c015802f079a00ec041808701020eac852807d200100be041808711f224bc49288df07664bc43ec87db104a21e478591df14ba24842c8945b123d00ae041802b0b2200bc8f6803711f2237c9789305144100de00691ed005e00ac2c88083010a00dc45f8073117900de003802b0b2200bc8f68037001e0f348b180830092013c46e83ad1ef2427c0d2836b110101260418085136a4abc36186c703c6079c1a290ed11d500de041808500ee2292017c00f0056458c4db91ed122624bc31c86b3010602041e688f707523f44395864920ee0694450808306d6427a015c085009200ac01780811fe205d477780368057003c003807f005622bc2cc9389115100ae0158007001e01fc2cc872b0ca60b1c4c7407f9176194c4e9407d82ea00da024c02f001e001c35980811c0a450c8a28ef900fa15c413586d10da61b3c70b8345009201fc04780931fc2186c7ff40938e1224bc48983a911ed023e80190091f8e14ac1f94049800e01f42c18e05006f05cc798402f800e00bc8a28007005e0aaca85402f8106021484a872b000e1acc4ae863901060214849802f0b96192483a402f915e00ae32989ae801f001c3668723001e4fec015802f1b8a2c5c935810b006e122c6ff4037817e0c74041808512ba423462a80c1018a0cbc427402f8056003c00386cd0d66020c042802f006e46e402486ef001a06f44ae8f8d012e3aea024c355211900de0158007001e00bc4ae93fb0d9a003437786b3006e16d49fe92e722e2025c5278304806f00ac003800f005e257438c93fb0e461b3437785bb0b0600dc2bc8097019d00dea9486b30106021435880370656423201bc0850106425c28f907f113e0d1470b861b211d00be39186cd021500ae39186cd000e042c007802b27f600bc2b78390805f02040428dc524d60f2c1aa8fe6801f001c39186cd0106021c042800f02164242007c007001e00ae39186ef0d6605cc0ba8704801f1c8c3668087010202140858fec800f021c0408085006e0f4c003802b005e3fb4271800f24d636a2007c09f006e00bc0408087010a3fb4003800f200251a4241400f810e00bc04080370126404402483d3000e3f14015900d001e02a405280a7011e1c2428e892f1226259c1d481230ca20bd2049d389006e0204043802f000e481c8008fc50056403429280928093021c0178081006e38f4024409f87a6001c01b802f09c6021c040808526823fb2017c00707a6027c05e93fb09a60f3c01780b6813f00ac00383d3006e1acc0408085014638cc4ae80b7013e1b342118dc508fe116204fc3a50102021471992071fd2504c042808112ba3f047f88539013e36442958092816f00dc0158007074a2c5c05b9315051d02de0408037010a3fcc0158b171fe22574719800707a60e947f4808f2826027a051c02b000e0f4c9838b171df200be03e802b162e001c1e980370106021c0408fd51fae3f440478709005e24bc48989a712fa0ea42b188f7104e1f6c7e7923b0696236a047c709012626dc2c989a680570f4c0038037011e3b4c8b786b3010e02040428e3d1fda138c0b2840304a600ac35880a30b7e1c8c48b40a38102021c0428fed017a136426a8691202240141a28615201d023e21185bf09a23dc2003c3a50de6504c00383d3011e42649c485bc811f1bcc3d9808f010e020401b900d09c605ac06f8fda811f001c1b180c6800f0f4c06b93fd01ae02e41e9803701020214769808f01463fc424c80370102001c1d280852886090c7f7818d1fb2102c2e5858d000a2254075805681470e140518182811f00dc1e980d71da614e404080b9000e1bcc35983e11d96126c24c808f082a134ca2180b71a8e0cfc0c180d9070e0f2436783450f0601fc53e8d0d01d600345cb40d9810202147f98ff10e123fa206bc037010202e400386f3010e036406e944301ad037e04380812016172c4aa8651135d037601b8081010e138c0428fed070a400437983d3074a16fc8068f3119e202dc0b58ff51fb60f5c49085971249036627183a50d66021c04087230e0a05ac06bcfdb026a222c328889881731bcc01b80d70172138a06bc6f307a600dc1d280a309324fec1f0849b082a351c12180b90312476c2c685ce817305c43d940a3a886126204ac9c50c9e274a049c91f132e0eac4814037874a1acc05187230c7a00dc0518723001a024c31c80a1012a472c06b80b90caa254a05cc083010e02e42b140d78caa253a05cc0b90caa231a05cc8270fb648ec32a88fc812b00dc0518723001a024c31c8083010e0254483899d11a248ec3ec91cb104a158c4b64095806e028c04980a1298e1c8c3668083010e02149fe8917212100de04980a3012a02841d28083010e021401b93fd21220a1c61840a38126028405180b901ae2564327896081af194432a89bc81731cac0508083010e021410480c721220a2c79440b792ce) (ReplayFast.packedGroup 6 0x1c6000873e80df01846d340398ca22c3c62d80151aad000e17483ad0d82189c2e483f6800353b40108001047e00e40388e01016e000c0978dfa807302dc0388001000600e40988e5c807302dc03880010272000e11f806f000602947568e1f0172171401c8e731ced000e3598037003a0b8471640018d663c3c0388003017a02c411a8001017e13240568c4e817f009c78740bd816e1acc05e400380e21acc05b8f0f000602c405ec027006d000e00186970d2608d49c1825880e31a5c3498071189e02f4308845d1e0218d4364822d046a134c75b8e0f2a6a3c1205ec0cb00e202dc3598f0f004e313c25c84c9015a000411682351d6e383c17081c11e1217143fb9536815b186430b8f0109ae3c4a038c0b707d6192c11986970d2601c4001863508ba3062038c0cb0d26021c35980bd099208cc2e2823f047202fc06280c100e2381c30c8617015a313a060ceaf0c32185c75e80c11d8d01c6a9b8759102201c2062cedb0c32185c7958f3f01830ac426b867880e301c427240bf814a387c01c8c4f097207ac79d40bd80de019a05cc6b30d6e0a2205bc2e1016e009401394e8816f1acc35a82d91a2102c60588e6880071a5c34980bd000502c6707812d1d3d02b670a84d71c45029676282391e1d01be17194d88053165c05b402180521e840104029814a00a4037864f1a6d01be05888e300420184014806f0153193c257406f817201bc058802100c214bc014865b0c9e2fb44a180a9194501be0378d3f014a02b205cd1ed004102de27689628163008403088e081530eb417486c30bc6398c1b8887310ea21e40f481e50c021f0c42987cf106e1f9c30e91c701aa234c1ed8401024e14a40c88006814b0184010406fa0c6008655e8021014a0c7403740a584460292010c0a50c56193c69480210a92342a010c2230042150c08d40a7988e068c1d5835e814b0dd449c8d79161101be338806e8147027c8318d98813f19c4111409b835e0cd203acabd00e902461d28d1080eb1b5c03386cd0dae01d4333864f002501d636b86cd25ae0a2436a86d710d61a7c8ce8e5123890186a14872b1e5208e48b0405b802a238c5d282d903fe0184960832901e1011e0238015298e2af402d85c1017a09b45d2405b80b607fc00a807511c62e9416c92c1065200c42b3407583fe0e9400a94c7174a0b645688075274a4942023c061002b011c681801500da0b641cd83970621011e356927a802b005402386b5298e0bec379829f0d563f32023c01511c601b402d8ba505b249ec0ff87830d561a7c2f7832928e214ea00ad27b002a17bca63809b11cd00569a28d03013e0e5c37e872b253a19ec67286ab11c6090ca638abd17ae07fc14680150122011c144409f872e1ab42f68d030621026632e800a812f032402b405d8d860172020c02d00821f1c812848d1eda4eca04ac6f10b060c0c1d2866d020902167998084812702544778db7034e024c59940959aa619446df40938ca636fa047d3a1011e330c55e944f009249e2047d275197e330402d8ae8810f21ac39280ce810b27bc042872507ba021c9b78433008e1c6c41f4087a79e2bea042c6cd0dd21b64012869f278a491a00dcabd00ce27bc042801b01621afc00e91d9011e37842a78086811f00744f7801b010a087401091d905962a7a043caa918ba34ea042c01b0042007405886bf23b2021433b8290810b0b7c014401b803a02c435f91d90dc2343c4b5845f1b9e14cc27f92e30c5d001e003801a8107001c72f4081800e201203fc00717e901f6003873c80f7001c3304077800e4a12039caed08fa2cea035d063007901865d282d103bd01466ab86511b91013632a8cac809307fc046403d8092375c691804d03ae3734394803c809b2af40248dd71b12371c0268a930c5a14f46d5404d8092375c6c48541271236aa024c0491682194c6ea4049865a37340d3832d0416373201ec6551ab900ee6f887471bb900de01d8aab0c9e194401b8aa280770c5c4f84037834e29aa003c037000e00ec32a89608077193c01b4007806e193c0034037807a00ec003c083010a01244e98037000e0f54012806b10be1f54790890d1042021c55e802d244e26ba01ec007006e0f54012803b0106021402489d300d6217c3ea8f21121a0bec41089bd0d6a009c043811f157a26bc78589a102c2056433694cf21460cc404c403b8092001c01b83d5004a00ec421886100d602c44e286bf068a00f4977894a80770124026834500a200ec01ec007006e0f5401286dd004e021c04080850d6a17b4876822900c21bcc17d803d0792441c807828b1d8501860038027006e0f54043808524aa441c1e78100807b1bc42f6803d1f9243b435a8007006e0f5401286dd004e021c04282fb1fc61034717840514b207448834051800e00dc1ea8025009201341a286e100a21784344868d0162217c3ea8821022e00dc0418087010a271492f8907005a26742b1856512da4dec4c34051800e00dc1ea8025009201341a28087010a1934329865b00a22714459806110be01aa030c061006e020c04380850faa20847908907072e00b44ce85631e1625b41e289a880a3001c01b83d50869013604380852556271432986511176069c4b34049800e00dc1ea80250ce6019a01bd1fd006d00ee3288958806f2af44928007006e221c2a4806723a2)))) (q (q (ReplayFast.packedGroup 6 0x39c7ca8c8f01620dda01dc5c5007500ae2be806b005501c646b8031005e323c03880010a1e2ecc1a48079154500be0008ddd016a04f401783db0fc61f8446b8821227600b4a29870f000e11e42ae402f80e237740d28aa30692068c00083d511ae00bc79640719bba30bc0508c8f016a01c47bc81a51545028600680011bba2ecc0508597103a42dc78a887310f2078c13f87d5048a2d32050cbb30a3a00041ea80070b4a160c27f85910aea00bc46b4071985e47446cc81250a3a00046ee836f016a477c7bc887310ea068c3e188210f9e00345d988d3238e2f1c07391e11f2a001a02ac0011bba36ec16788790fce01548ee8aa280ab37740008dbb059e21e43f388730faa1f0c1a48bb307b20f6c0d18055191e29c427a8eb3016209c40038b4d074a01c202acddd000236ec16788790fce0f6c0d1839900aa001c038cdbb0cd20534333858d23a501563838161077e199a000c00d1a220f543838181075a30bc17d86f311ae0004a29402f9bba339c5d9858f029a00bc647839902c2057405a8007016e0f6415f8071169a028409b84b700aa240425940b78fc61f84410913b0abd01c61378d10805f339c017850f258a09fc5a6403b9bba163401d84f91e4a4a8c496897f01ce2ecc03887c119de323c1cc81611e3a2534268887f08120c0410683e3230e469c2414071925a2ecc96180711b76502c9c985a9191e05349108a7119cd01c689d8f250e8e1b140388399073e05bc0c083a2816b17142c8859904a21da46dd402f805e29c2058cc8f0f8633bc2c180e7029a0cd468840ad801a2eca052c43b1d35027632a8a8081132c2c0308089013a2bf40788cca813b027c66740899616333c0248aeb0ca63332040c6e100b3021402c4041a05a024a000c001008101ce000874280e30004187406f800218f2035c00105ad018e000915e80a30004a67404d800252a2022c001277d00f6493804e807300040af401780021cd2003c021002e4e2400b80c3002e3b5c0038cc719a600e42a28a3c800f00f40038017001a01845d1403d807a017c00b403d800e195c0068ab6800f001c01ccf85002d001e01e8657008a01342e28063002e00e417483ad000e0d5c05d858d01ce205c037403980720142026c04d00720144035858d009a018c022801705d20eb4038872d016e04648e380e7112e01ba038c071002d01ae0268039002e01cc03080a500d63612039c03900c6001c60e406b802e1cb42c4804500c602dc7c84051814a005a026c657007b014400b91ed009a00f46d280630e0e01141ea8c1d062a0ba436587cd0f9e1f0c3f291c7026a0f6a01ec063009a0f5403583a5007a01140d2803900e616342a28c111b4e0ba41d683570f8a039c0f186551a9a0284234813680e7018c0038c050a7a3042035c04d00c60f5400b8b3b00e601441278f7923da2b2a028d389002d013600b804d00a240bc596405180c6013401c8acb075a0ba400b872d0b120464022404d807a000400b872d0b12018c183804d00a240e4327809c80a30ee4026c063009a0142022c01700d602044f38017152202240f393eb02f60112044c0b1002d020605a8a61034e2a343278a90800f0eb4040808914de001c3f1887307b617243b54007875a1f0c92b91c7000e039c07481a3015a0f6413f89e71f12298405ac651152102b63f287e10f9e44ec46987df0ed5001e8e380e924ae010c0f18891075a1b1c1748f790c4e14f41ed859b03961f943e788d3000e13bc41e85fd0bd22a348768a8e81130eb41ab91dd0fca1f3c09588d281030eb44cc8005151615047c880eb0f821f0c044913b0fc64c8c3b583db054e0654266808080e301846e1406380d6005a026c3a5002e1cb42c4850b00e231f201ec061002d00e68f68017802e02f404f803c802f47f405e8025009a194c0268063016a02b400b8c7d034e00e200bc0ad00c602f400d885f0f8602e47598cef03c6039c032811f002d02e6056800d00c601345d181a7278102d60008063009a0dbc37982fb2952193c01c9453001a0102056c64f0099018e0008063299e2b62031d1fd15da02f400e8c470036219c3f3930f1156217489d906d032a002c14e804d0cbe01da026c0ad009a02f400d88670fce217489d88651072217c3ea87c3003a0c7435e91fd19b2320459e8c47261e002c8368195058213340068063038609c475940ad80020134a6740a79d660bac056404d817e3724026858d017e47f49e5800d00f6336404ec3a51902142c0e1407b8002028412a800d0de652a417d80412872027421480b8809b0004026950122be02fc05e801b10be20543e18835003a01ec6e4800d014e0bec0e180411b0e15dc05a40a7817a013c2a48c6880f702fc98c404d817e013400680c080c70eac92f83790d1a0bc417781570f22499c415807b00fe198c031861e809b0e9405e801b10be1f0c7598cef03c6039c03291fd017a029c0268cd4814f006c42f87d50f86007435e83ab014e1bf419d40c1817e02f400e91fd17462db42b58b1a817f00cc05e4017817a009c6e491d91d9a1a2c42f80e703c61f5400b93ba817b02f46ad86511ba502f62398dcb034e1c4a05cc0010eda0284a5486f30b1e111472780e3008212ca05bc3ad0f821f0c89d87e30ed62eac1ed40b180c22a32056c8670fce217c3ea930f179a497a052c061183d) (q (ReplayFast.packedGroup 6 0x14e036801a809b039c025c00900961452003c583000d012e2bf800680931bc4003403d80c2016a01ac4c7022d00ce2638494804f028c6cd40018006194c328864f004e01c40d38000805b194c0014029898e03c2012c09d14bd007e01e8056803b0054008c0110005004e00180590023193c0004003800601640094003802200940148067000600b400f80130b1601ac03c801d00aa038c03b807b0386078c78a804a8007007c008801d00aa009401983ab000500a632a8000803f004c02c80168027004400e8055004a004c003801f002e006c2c0802d00660eac0788117092a21ec1f8807f096e17c40f180530d8631ac9b085910e1e21cc3e18eb3095d007e0098007003a015400880250b060e9404a807d005a00cc28584ae8027156455e801f002e01f400994530eda463c1618532803f12bc01494c70022009455e8049009a13b400e8055002a011c01983ab01e22f5c00f808300fe00d400940838d8633dc73d8872805300440128abd0092013400e8055003600340e1813d01e2045c019887b00fe0eac17585e10d8600a2001c50f095d000600180008103000c9ca4037800600da03fc003099101f600188d680f3000c95940758006352a039c00317fd01c60018b8c80cf000c6b74065800632da031c0031ac901560018cec809b000c6d0404b800630ca024c0031bc500ee0018af68073000c6b9403380063252017c00318c500ae0018ae0804f000c55f4025800637d200ec8e30006344400180110e6603c470d92468037000c923401780063442008c7250022021403a93a9010d004600180110002195c5aa893111ad00460398d030279002e9b08006801313e400340038042000c004802300cd00260048c79000500260408003800600cc0054003804e000c31193bd0015000e00580330006002401385490a7e008401c8e791b5900264ca80248007008400588e300164ef40058049004e32fc001803904f1000e0028027001601246048055013e009c00580491b36000c10883ad0d7a1b84a6581e300223b8441780088023015404f8027001601246cd8003299607140f18211075a1af413786e10b921ee485b8e6d0011002e02a82230036217c3e1800b03c6004418680e70055004600d885f0f86002c0f1801100aa3acc55e86e10a9a04f4057400b801602340104011813e00449d38b2a8023006c02a80110ca647f4047806300a231ba008d3f9157a002c04f86e1164e47f4047813d022e2b5c04c8b2480172c8c0058025001600bc17080110e72005a005c02f063e00bc01d800b0bf60192005c03b005e012c013800b15ba19642fd8c5e801700ec02a802f013e002c2fd82ba8017006c42f87c31d66219c3f3801d261e002c61c91b28077009c04f804b00aa00ec075801b10ce1f9c42f87c313d62a945178a271d6609fc987404b809a00ba01dc54d0036217c3e1802f001a00ec026804a807739e4017c0270dc200ec29f854d0a9236b454a802f29c900ee01380710a92309401d8cdc80e3009c2a68549132a2a52032c02704cd018e42f87c3014d015655e800d00aa26541b04055801a015c2a780190a86152404f800d004e1b841738b8f01e200bc01240278caa01e4031807100ca01541d28031019a238c0138cb9195632cc8ec885d227601f41e28caf0b321c2c65a407d8de232d4003859d0e1501e602a8f3300e1018e03880551e66019458383d5004a01e401391d910ce1f9c42e913b00ca01c402a803104de193c4af8d5518c241b4987800b0b42167c031407980e201543798397078a01c402a803100ca193c6aa85431ac501c6111800d00e201e40f1864f0386007400d885f29f6143431b40798c9e01949a440718042015403893bd00ca19541424077911a098c3b68429014901c616c850280cb02a4111801b10be20d400e805500e201940f1876d083640a2038c0550152088c00d885f01ce1dbc31b4055a3fa0152037c72f000d015602a85f900de1f0c111801b013e195c00686e50c9e2aec5ab80a715bd01be42f801b0445018e14e807680ab17e41034045863a03d40f8403b863a0f54012400987aa0c746cd8009057e0ca201cc2a503620094010802f811603fa015cb3f0041000600091fd19cd0006056803b007237c4000804d005d0006688803b0de600e46f8802b00c60002015c0391be236ec362802b02861c3c43988790f8620843f383db07b2068c15f851105d900ee01c802b07aa37c4647818105d600ec6dd81430d8a1e9438782bf10e61f0c3ea8eb324be078c1268271175a2d3201dc039157a37c4038928e8073235c0228ded12622ec2015cd11005600e467386f1074a01bc3928df100c601c2015c02b1be21c94048806e805736ec02a803b0056323a01dc6c50072339c0068bb306de0eac175803b0e1e21cc43c87d50fce0ddc1ed81a3016100ee0068bb305d600e467383ab0d8a160c2ac89bf0b22168401d87c30faa0c2c184925f06ee034c02181c7029a055c2ba878d09d201f442985eb1bd900ee2d0859f0072339c1d585c50d8a00345d989bf0fc621cc1ed83d90e1a0a74041807f024a499c03c892701d600ec6cc4079834616449b0800d176600e467383ab06de160c2ac814d111e1cbc21682db074a02ca02acdbb0072339c0068bb31bba000402a82cf0b3230bc43982e91ef21f0c3ea81a3238e) (ReplayFast.packedGroup 5 0x151402b401780aa0194011400180920002009d1c70f8244ec016932280170024023854100a1002600480310155002626380150026008400f80250016151400580210052005c2e2844b009600ac073858d001225fc018805d001a036c02c8037049a1a8c34f801d005e07841dd40258042005c0058029006201740398147181e0104028806b012600fc0158024807f06dc0d2802f218e430430c90b08053002c02090c30042007e0a380448017002c03680131d2d002e009801700163a5c00892b08017004c74b80d11d2e013c0208509060e3d94026805b003e017c0a881530052167400590c5225e21cc3e18097007e010c09a922f0ad1017e85389c10b3a148c29287d7235a30aa00fc58d1d2e00c40a6801f01ce018428a405b9d2e01bc025814d01ce007a026c0170896164418380290d8a1c3c43987c3009a00fa022cc0f008a1954031401fa186007a016c65b00bd004e009858d0a2a1a8402d4013802616340bc802c805f08dc017401d847a00ba009c6f50d3a0162003c02f003a004c2fc8acc8003001c000406780624d144f24045808a019c600407389aa163400b846b1ca213ec2894045a3fa0112038d1fd020d01b68fe838c80d747f41f94067a3fa03d2000c7b300010196163800080c747f453a4061a41a000202fcf19000101763d7800080b747a40004059a362000202ac72d0001014e8fe8cde80a347f40444047a3fa023a020d1fd079900f68fe8a40807747f451f4039a3fa277201bc001058e086201ac001205e0102019c7a1000100c63958000805f308c000402d9e620002015cf85000100a600080611bbe195c02f8b488047030c000401d86aa000200dd389000100568f68000801f003c02b40058a8a1504002401380be0002008c0610003004c000400b8d8a1c3c2c8859d00dd000e27586c50e810006001801b0006000403e804700162f5c014400191c6000c00e800100a200ba000c003098e000402880388003000c0088001063a00f403e40118006014403a4001800600040288abd00c50006008800100a201cc1a4854b006d0046008807d002a0eac0288064802b152c01b84ed010601fc87685ed1f9208a40f1841b00a600a496286050fba0534073809a8023014403940038022000c01983652339000e02a8023002a000c0d384c70101008e0d3802d007500560d38015005a00aa001c033006a000c307807f03c6017200bd389004600c400b402380464e240144023a712051c011801a80a7131c028858f00ca00e4006800100fa00542c7802f0756001c2c6807509da1624031808300a601fa028c6510005005600e8017002a014202ac00d0001))) (q (ReplayFast.packedGroup 3 0x152c6da93bd0309000600585e30032007c174802b00021504275853d000a000c01287c100764df49de8038800b00c403284c70056008c54e4001801200c4032800b003e131c0158019000229ec01180048003002402385e3005a00741b8802503ce13c400089e2804b00b441e940c802b00c403284c700562a24028802d06e2079c033400b803e00c4008801500560064032800905d2131c0058a73154a00f40388a810a7a058c54a87e11111002e004800b003a009c2a08dbc803f001c0048015002230240158a19006201942a08c14803b00b403440198042006c00b80090056006402b801d0a962e3a00ec02b0032) (q (ReplayFast.packedGroup 2 0x14f4019801b001e024a000c001001a0062000c011060e000400480330009002618380010c9e00cc00540078022014c6ec80190012001a009c02b152d001e0098006801f003400040098012003a005c0091b3900160048d94800700246cf400180420024005801f098e00c400c80650002014400a801d1b02) (ReplayFast.packedGroup 1 0xcc007800d0042005c00084c70006001c00940038002000c6f080350a8239e455440018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37270 : (runProg 6 (evenMask 217) (s37270,get4 s37270 0) p37270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  intro h8 h28 h30 h36 h44 h46 h54 h64 h69 h75 h78 h79 h84 h104 h108 h116 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s37270 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,Z7003,(R u1 Z3 1)⟩,⟨(R u84 Z904 84),Z4793,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1674 1),Z5463,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2573 54),Z5970,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3995,Z7321,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1092 54),Z4870,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1885,(R Z5562 u117 117),Z1885,Z1885⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6244,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z478 78),Z4386,Z7667,(R u78 Z478 78)⟩,⟨(R u121 Z1279 121),(R Z5251 u36 36),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),(R Z5663 u36 36),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),(R Z6542 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z696 78),Z4594,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1484,(R Z5362 u36 36),Z1484,Z1484⟩,⟨(R u126 Z2382 126),Z5760,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,Z6784,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3735,(R Z7047 u75 75),(R u65 Z22 65)⟩,⟨(R u84 Z947 84),Z4813,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1738 u36 36),(R Z5484 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2651,(R Z6024 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z293 78),Z4047,(R Z7356 u28 28),(R u78 Z293 78)⟩,⟨(R u7 Z1143 7),(R Z4890 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,(R Z5592 u36 36),Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R Z6312 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,Z4439,(R (R Z7739 u28 28) u116 116),Z518⟩,⟨Z1358,Z5270,Z1358,Z1358⟩,⟨(R u44 Z2194 44),(R Z5681 u36 36),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3261,Z6604,Z3261,Z3261⟩⟩,⟨⟨(R u7 Z725 7),(R Z4635 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1544 126),Z5390,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2420,(R Z5784 u117 117),Z2420,Z2420⟩,⟨Z3498,Z6885,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,(R Z7199 u75 75),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),Z4832,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1760,Z5513,Z1760,Z1760⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z6092,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4263,Z7454,(R u71 Z361 71)⟩,⟨Z1184,Z5208,Z1184,Z1184⟩,⟨(R u7 Z1987 7),(R Z5613 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z6380,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z593 u75 75),(R Z4495 u36 36),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R Z1392 u75 75),Z5291,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u44 Z2246 44),(R Z5707 u36 36),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3323,(R Z6688 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z809 u79 79),Z4686,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1588,Z5420,Z1588,Z1588⟩,⟨(R Z2452 u79 79),(R Z5812 u117 117),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3563,(R Z6905 u75 75),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R (R Z7251 u28 28) u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,Z4851,Z1051,Z1051⟩,⟨Z1805,(R Z5538 u117 117),Z1805,Z1805⟩,⟨Z2842,(R Z6180 u75 75),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z430 65),(R Z4322 u36 36),(R Z7590 u28 28),(R u65 Z430 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5233,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),(R Z5634 u117 117),(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨Z3071,Z6448,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z635 78),(R Z4539 u117 117),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1435 84),(R Z5328 u36 36),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5733,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3376,(R Z6748 u75 75),Z3376,Z3376⟩⟩,⟨⟨Z859,Z4773,Z859,Z859⟩,⟨Z1637,Z5441,Z1637,Z1637⟩,⟨Z2507,Z5846,Z2507,Z2507⟩,⟨Z3614,Z6962,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7021,(R u1 Z7 1)⟩,⟨Z908,Z4798,Z908,Z908⟩,⟨(R u65 Z1692 65),Z5467,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5980,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z247,(R Z4002 u36 36),Z7331,Z247⟩,⟨Z1107,Z4875,Z1107,Z1107⟩,⟨Z1895,Z5570,Z1895,Z1895⟩,⟨(R u57 Z2939 57),Z6260,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z482,Z4403,Z7677,Z482⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5256 u36 36),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2136,(R Z5667 u36 36),Z2136,Z2136⟩,⟨Z3231,(R (R Z6550 u28 28) u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z702 78),Z4602,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1495,Z5366,Z1495,Z1495⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5767,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3441,Z6812,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,(R Z7072 u28 28),(R u65 Z27 65)⟩,⟨Z961,Z4817,Z961,Z961⟩,⟨Z1743,Z5492,Z1743,Z1743⟩,⟨Z2657,Z6032,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z310 7),Z4219,(R Z7383 u104 104),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),Z4897,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z1940 54),Z5598,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2960 121),(R Z6332 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z548,(R Z4453 u117 117),(R (R Z7766 u28 28) u116 116),Z548⟩,⟨(R Z1365 u28 28),Z5275,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2204,(R (R Z5689 u36 36) u117 117),Z2204,Z2204⟩,⟨(R u126 Z3294 126),Z6632,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z780 u8 8) u14 14),Z4651,(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1554,Z5397,Z1554,Z1554⟩,⟨Z2428,(R Z5792 u117 117),Z2428,Z2428⟩,⟨Z3505,Z6889,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R Z7218 u75 75),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4837,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1765,Z5519,Z1765,Z1765⟩,⟨Z2732,Z6116,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z366 71),Z4274,(R Z7491 u28 28),(R u71 Z366 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),Z5212,(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨(R u7 Z1995 7),Z5618,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z6400,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R Z4510 u36 36),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1423,Z5297,Z1423,Z1423⟩,⟨(R u44 Z2254 44),(R Z5713 u117 117),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3333,(R Z6714 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z823 1),Z4703,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1597,Z5424,Z1597,Z1597⟩,⟨(R u44 Z2461 44),(R Z5824 u117 117),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3570,Z6919,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R Z7258 u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z4855 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1815,Z5543,Z1815,Z1815⟩,⟨Z2851,(R (R Z6194 u28 28) u75 75),Z2851,Z2851⟩⟩,⟨⟨Z450,Z4346,(R (R Z7595 u28 28) u116 116),Z450⟩,⟨(R u57 Z1239 57),Z5237,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z5642,Z2083,Z2083⟩,⟨(R Z3120 u108 108),Z6468,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z680 78),Z4554,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1439,Z5342,Z1439,Z1439⟩,⟨Z2330,Z5741,Z2330,Z2330⟩,⟨Z3384,(R Z6755 u75 75),Z3384,Z3384⟩⟩,⟨⟨Z884,Z4777,Z884,Z884⟩,⟨Z1642,(R Z5447 u36 36),Z1642,Z1642⟩,⟨(R u57 Z2521 57),Z5855,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3620,Z6973,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7026,(R u1 Z13 1)⟩,⟨Z917,Z4802,Z917,Z917⟩,⟨(R u65 Z1700 65),Z5473,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z5992 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4017,Z7337,(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1127 u118 118),(R Z4879 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1902,Z5576,Z1902,Z1902⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6276 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z486,Z4415,Z7706,Z486⟩,⟨Z1328,Z5261,Z1328,Z1328⟩,⟨Z2171,(R Z5672 u36 36),Z2171,Z2171⟩,⟨(R Z3237 u61 61),(R (R Z6564 u28 28) u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z710 7),Z4614,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1499,Z5375,Z1499,Z1499⟩,⟨Z2401,Z5772,Z2401,Z2401⟩,⟨Z3447,(R Z6842 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,Z7122,(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z999 84),(R Z4822 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1750,Z5498,Z1750,Z1750⟩,⟨(R Z2661 u116 116),Z6052,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4230,Z7414,(R (R u7 Z317 7) u8 8)⟩,⟨(R u71 Z1165 71),Z5193,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5602,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2964 121),Z6352,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4470 u36 36),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1374,Z5279,Z1374,Z1374⟩,⟨(R Z2236 u108 108),(R (R Z5694 u36 36) u117 117),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6652,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z796 78),Z4666,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1565,(R Z5404 u117 117),Z1565,Z1565⟩,⟨Z2433,(R Z5798 u117 117),Z2433,Z2433⟩,⟨Z3521,Z6893,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R Z7232 u75 75),(R u65 Z66 65)⟩,⟨Z1027,(R Z4842 u36 36),Z1027,Z1027⟩,⟨(R Z1788 u36 36),(R Z5525 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6136,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4291,(R Z7522 u28 28),(R u1 Z389 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5218 u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2018 71),Z5624,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),(R Z6412 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z615,Z4518,Z615,Z615⟩,⟨Z1427,(R Z5303 u117 117),Z1427,Z1427⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5719,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3352,Z6730,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),(R Z4718 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1604 u79 79),(R Z5431 u36 36),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2484,Z5831,Z2484,Z2484⟩,⟨Z3579,Z6923,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3881,(R Z7275 u75 75),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1077,Z4861,Z1077,Z1077⟩,⟨(R (R Z1867 u104 104) u116 116),Z5550,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 Z2859 120),(R Z6212 u75 75),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z464,Z4362,Z7615,Z464⟩,⟨(R u57 Z1254 57),Z5241,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2095 57),Z5652,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6492,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4573 u117 117),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1461,Z5346,Z1461,Z1461⟩,⟨Z2339,(R Z5749 u117 117),Z2339,Z2339⟩,⟨Z3390,(R Z6763 u75 75),Z3390,Z3390⟩⟩,⟨⟨(R u84 Z892 84),Z4782,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1655,(R Z5453 u36 36),Z1655,Z1655⟩,⟨(R u121 Z2542 121),Z5862,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z6979,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R Z7041 u75 75),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),Z4807,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1706,Z5479,Z1706,Z1706⟩,⟨Z2623,Z6008,Z2623,Z2623⟩⟩,⟨⟨Z289,(R Z4035 u117 117),Z7347,Z289⟩,⟨(R u7 Z1135 7),(R Z4885 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5586,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2952 121),Z6296,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z503,Z4430,Z7722,Z503⟩,⟨Z1339,Z5266,Z1339,Z1339⟩,⟨Z2187,(R (R Z5676 u36 36) u117 117),Z2187,Z2187⟩,⟨Z3257,(R Z6584 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z719 7),Z4621,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5383,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2407,Z5777,Z2407,Z2407⟩,⟨Z3472,(R Z6869 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R Z7187 u75 75),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),Z4828,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1755,(R Z5509 u36 36),Z1755,Z1755⟩,⟨Z2665,Z6068,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z4247,(R Z7444 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z5201,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z5607,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4486 u36 36),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1388 u75 75),Z5284,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z5700 u36 36),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3318,(R Z6680 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z800 78),Z4674,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1578,(R Z5414 u117 117),Z1578,Z1578⟩,⟨Z2444,(R Z5803 u117 117),Z2444,Z2444⟩,⟨Z3546,Z6898,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R Z7242 u75 75),(R u65 Z70 65)⟩,⟨Z1044,(R Z4847 u36 36),Z1044,Z1044⟩,⟨Z1794,Z5532,Z1794,Z1794⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6152 u104 104),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4307,(R Z7578 u28 28),(R u1 Z402 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5227,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u71 Z2023 71),(R Z5628 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3057 121),Z6428,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4531,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u84 Z1431 84),Z5312,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2295,(R Z5728 u117 117),Z2295,Z2295⟩,⟨Z3359,(R Z6738 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),Z4768,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5435,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u108 108),Z5838,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3595,Z6934,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z185,Z3886,Z7301,Z185⟩,⟨(R u54 Z1083 54),Z4866,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1871,Z5558,Z1871,Z1871⟩,⟨(R Z2877 u117 117),(R (R Z6228 u75 75) u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4371,(R Z7643 u28 28),(R u78 Z472 78)⟩,⟨(R u121 Z1271 121),Z5246,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),(R Z5657 u36 36),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3199 126),Z6512,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u78 Z690 78),Z4583,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5354 u36 36),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2346,Z5755,Z2346,Z2346⟩,⟨Z3417,Z6773,Z3417,Z3417⟩⟩,⟨⟨Z899,Z4788,Z899,Z899⟩,⟨Z1659,Z5457,Z1659,Z1659⟩,⟨Z2560,Z5960,Z2560,Z2560⟩,⟨Z3647,Z6991,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z7008,(R u1 Z4 1)⟩,⟨(R u84 Z905 84),Z4794,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1677 1),Z5464,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2576,Z5972,Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3997,(R Z7322 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1095 54),Z4871,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1888,Z5565,Z1888,Z1888⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6248,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u78 Z479 78),Z4387,(R Z7673 u104 104),(R u78 Z479 78)⟩,⟨(R u121 Z1280 121),(R Z5252 u36 36),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),(R Z5664 u36 36),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3209 126),(R Z6544 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z699 78),Z4595,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1485,Z5363,Z1485,Z1485⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5761,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3427,Z6787,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3737,(R (R Z7051 u75 75) u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z948 84),(R Z4814 u36 36),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1739,Z5487,Z1739,Z1739⟩,⟨Z2652,Z6026,Z2652,Z2652⟩⟩,⟨⟨(R Z296 u69 69),Z4195,(R (R Z7360 u28 28) u116 116),(R Z296 u69 69)⟩,⟨(R u7 Z1145 7),Z4892,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1928,(R (R Z5594 u36 36) u117 117),Z1928,Z1928⟩,⟨(R u121 Z2957 121),Z6316,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,Z4441,(R Z7740 u28 28),Z519⟩,⟨Z1361,Z5271,Z1361,Z1361⟩,⟨(R u44 Z2195 44),(R Z5686 u36 36),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R u126 Z3291 126),(R Z6612 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z758,Z4643,Z758,Z758⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5391,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2423,(R Z5785 u117 117),Z2423,Z2423⟩,⟨Z3500,Z6886,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3805,(R Z7209 u75 75),(R u1 Z43 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4833,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1761,Z5514,Z1761,Z1761⟩,⟨(R u54 Z2722 54),Z6100,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4266 u36 36),(R Z7456 u104 104),(R u71 Z362 71)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5209,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u7 Z1990 7),Z5615,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z6392,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R Z4497 u36 36) u117 117),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R Z1393 u75 75),Z5292,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u44 Z2248 44),Z5708,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3325,(R Z6704 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z811,Z4687,Z811,Z811⟩,⟨Z1590,Z5421,Z1590,Z1590⟩,⟨(R Z2453 u79 79),Z5817,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3564,(R Z6906 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R (R Z7254 u28 28) u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,Z4852,Z1054,Z1054⟩,⟨Z1808,Z5540,Z1808,Z1808⟩,⟨(R Z2848 u56 56),(R Z6184 u75 75),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4326,(R Z7591 u28 28),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5234,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2054 u8 8) u56 56),Z5637,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6452,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z644,Z4546,Z644,Z644⟩,⟨Z1436,Z5330,Z1436,Z1436⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5734 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,(R Z6752 u75 75),Z3378,Z3378⟩⟩,⟨⟨Z864,Z4774,Z864,Z864⟩,⟨Z1638,(R Z5443 u36 36),Z1638,Z1638⟩,⟨(R u57 Z2509 57),(R Z5848 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z6965,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R Z7022 u104 104),(R u1 Z9 1)⟩,⟨Z909,Z4799,Z909,Z909⟩,⟨(R u65 Z1694 65),(R Z5469 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z5984,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4007,Z7332,(R (R Z268 u8 8) u14 14)⟩,⟨Z1108,Z4876,Z1108,Z1108⟩,⟨Z1897,Z5571,Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z6264,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4406 u117 117),(R Z7688 u28 28),(R u78 Z483 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5257 u36 36),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2140 44),(R (R Z5668 u36 36) u117 117),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6552 u28 28) u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4603,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1496,(R Z5369 u117 117),Z1496,Z1496⟩,⟨(R u126 Z2391 126),Z5768,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,Z6815,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R Z7097 u28 28),(R u65 Z31 65)⟩,⟨Z969,Z4818,Z969,Z969⟩,⟨Z1744,Z5493,Z1744,Z1744⟩,⟨Z2658,(R Z6036 u75 75),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),Z4221,Z7387,(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z4899 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1955,Z5599,Z1955,Z1955⟩,⟨(R u121 Z2961 121),Z6340,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u44 Z550 44),Z4462,Z7776,(R u44 Z550 44)⟩,⟨Z1368,Z5276,Z1368,Z1368⟩,⟨Z2207,(R Z5691 u36 36),Z2207,Z2207⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6634 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z782 u8 8) u14 14),Z4655,(R (R Z782 u8 8) u14 14),(R (R Z782 u8 8) u14 14)⟩,⟨Z1557,(R Z5399 u117 117),Z1557,Z1557⟩,⟨Z2429,Z5795,Z2429,Z2429⟩,⟨Z3506,Z6890,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R Z7221 u75 75),(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4838 u36 36),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1776,(R Z5522 u36 36),Z1776,Z1776⟩,⟨Z2735,Z6124,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z368 71),Z4278,Z7495,(R u71 Z368 71)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u56 56),Z5214,(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R (R Z1208 u8 8) u20 20) u56 56)⟩,⟨(R u7 Z1996 7),Z5619,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z6404,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4511 u36 36),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1424,(R Z5299 u117 117),Z1424,Z1424⟩,⟨(R u44 Z2255 44),Z5715,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3339,Z6715,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z825 1),Z4707,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1600 u79 79),Z5425,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2463,Z5826,Z2463,Z2463⟩,⟨Z3572,Z6920,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R Z7259 u75 75),Z141⟩,⟨(R (R Z1074 u69 69) u117 117),Z4857,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1817,Z5544,Z1817,Z1817⟩,⟨(R u120 Z2856 120),(R (R Z6196 u28 28) u75 75),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z456,Z4347,(R Z7596 u28 28),Z456⟩,⟨(R u57 Z1242 57),Z5238,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z5643 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6472,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z682 78),Z4562,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u84 Z1440 84),Z5343,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2332,Z5742,Z2332,Z2332⟩,⟨Z3385,(R Z6758 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R Z887 u20 20),Z4778,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1649,(R Z5448 u36 36),Z1649,Z1649⟩,⟨(R u57 Z2524 57),Z5856,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3627,Z6975,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,Z7035,(R u1 Z14 1)⟩,⟨Z935,Z4803,Z935,Z935⟩,⟨(R u65 Z1701 65),Z5474,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2617,Z5996,Z2617,Z2617⟩⟩,⟨⟨(R Z272 u14 14),Z4022,(R Z7338 u104 104),(R Z272 u14 14)⟩,⟨(R Z1128 u118 118),Z4882,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1908,Z5579,Z1908,Z1908⟩,⟨(R u121 Z2949 121),Z6284,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z490,Z4419,Z7712,Z490⟩,⟨Z1336,Z5262,Z1336,Z1336⟩,⟨(R Z2183 u108 108),(R Z5673 u36 36),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3243,(R Z6566 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R u7 Z713 7),Z4615,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1530 126),Z5376,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2402,Z5773,Z2402,Z2402⟩,⟨Z3469,Z6850,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7158 u104 104),Z35⟩,⟨(R u84 Z1001 84),Z4824,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1752,(R Z5504 u117 117),Z1752,Z1752⟩,⟨(R Z2662 u116 116),Z6056,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4231,Z7417,(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5196 u36 36),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5603,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6356,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z557,(R Z4474 u36 36),Z557,Z557⟩,⟨Z1376,Z5280,Z1376,Z1376⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z5696 u36 36),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6656 u104 104),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z797 78),Z4667,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1566,Z5406,Z1566,Z1566⟩,⟨Z2435,Z5800,Z2435,Z2435⟩,⟨Z3522,Z6894,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R (R Z7233 u75 75) u104 104),(R u65 Z67 65)⟩,⟨Z1028,(R Z4843 u36 36),Z1028,Z1028⟩,⟨(R Z1790 u36 36),(R Z5526 u36 36),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6144,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4295,Z7533,(R u1 Z392 1)⟩,⟨(R u120 Z1217 120),Z5221,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2019 71),Z5625,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z6416,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z618,Z4523,Z618,Z618⟩,⟨(R u84 Z1428 84),Z5305,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5720,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3353,(R Z6731 u75 75),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),(R Z4719 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1605 u79 79),Z5432,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2490,(R Z5833 u117 117),Z2490,Z2490⟩,⟨Z3589,Z6926,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z3882,(R (R Z7290 u75 75) u116 116),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1079,Z4862,Z1079,Z1079⟩,⟨(R (R Z1868 u108 108) u116 116),Z5551,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 Z2860 120),(R (R Z6216 u75 75) u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u78 Z467 78),Z4363,(R Z7618 u104 104),(R u78 Z467 78)⟩,⟨(R u121 Z1265 121),Z5242,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2097 57),(R Z5653 u36 36),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6496 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4574 u117 117),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1464,(R Z5348 u117 117),Z1464,Z1464⟩,⟨Z2342,Z5752,Z2342,Z2342⟩,⟨Z3412,Z6766,Z3412,Z3412⟩⟩,⟨⟨(R u84 Z894 84),Z4783,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1656,Z5454,Z1656,Z1656⟩,⟨(R u121 Z2547 121),(R Z5864 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z6981,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R Z7042 u75 75),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z4809 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1712,Z5480,Z1712,Z1712⟩,⟨Z2632,(R Z6012 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u78 Z290 78),Z4042,(R Z7348 u104 104),(R u78 Z290 78)⟩,⟨(R u7 Z1137 7),Z4887,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5588 u36 36),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2953 121),Z6300,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z514,Z4431,(R Z7735 u28 28),Z514⟩,⟨Z1340,Z5267,Z1340,Z1340⟩,⟨(R Z2188 u108 108),(R Z5678 u36 36),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3258,Z6592,Z3258,Z3258⟩⟩,⟨⟨(R u7 Z720 7),Z4623,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1539 126),Z5384,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2411,Z5778,Z2411,Z2411⟩,⟨Z3475,Z6871,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3795,(R (R Z7192 u28 28) u75 75),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),Z4829,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1756,Z5510,Z1756,Z1756⟩,⟨Z2668,Z6076,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),Z4251,(R Z7447 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5202,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z5608,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z6368,Z3018,Z3018⟩⟩,⟨⟨Z583,(R Z4489 u36 36),Z583,Z583⟩,⟨Z1389,Z5285,Z1389,Z1389⟩,⟨(R Z2241 u75 75),(R Z5701 u36 36),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3319,(R (R Z6682 u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z802,Z4675,Z802,Z802⟩,⟨Z1580,Z5417,Z1580,Z1580⟩,⟨(R Z2449 u79 79),Z5805,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3547,(R Z6899 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R (R Z7246 u75 75) u116 116),(R u65 Z71 65)⟩,⟨Z1046,(R Z4848 u36 36),Z1046,Z1046⟩,⟨Z1796,Z5534,Z1796,Z1796⟩,⟨Z2825,(R Z6172 u75 75),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),Z4311,Z7582,(R u65 Z418 65)⟩,⟨Z1222,Z5228,Z1222,Z1222⟩,⟨Z2032,Z5631,Z2032,Z2032⟩,⟨(R u121 Z3058 121),(R Z6430 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z625,Z4534,Z625,Z625⟩,⟨Z1432,Z5320,Z1432,Z1432⟩,⟨Z2310,Z5730,Z2310,Z2310⟩,⟨Z3372,Z6742,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z853 65),Z4770,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5436,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u104 104),(R Z5839 u117 117),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3596,Z6940,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3955,Z7314,(R u84 Z186 84)⟩,⟨(R u54 Z1086 54),Z4867,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1873,Z5559,Z1873,Z1873⟩,⟨(R u120 Z2913 120),(R Z6232 u75 75),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4374 u36 36),(R Z7646 u28 28),(R u78 Z473 78)⟩,⟨(R u121 Z1274 121),(R Z5247 u36 36),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),(R (R Z5659 u36 36) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),Z6524,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z692 78),Z4586,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5356 u36 36),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2347,Z5756,Z2347,Z2347⟩,⟨Z3420,(R Z6774 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u84 Z901 84),Z4789,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1663 1),Z5458,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2564,(R Z5962 u75 75),Z2564,Z2564⟩,⟨Z3649,(R Z6992 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z7016,(R u1 Z5 1)⟩,⟨(R u84 Z906 84),(R Z4795 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1680,Z5465,Z1680,Z1680⟩,⟨(R Z2584 u58 58),Z5976,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3998,Z7326,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z4872 u117 117),Z1103,Z1103⟩,⟨Z1893,Z5566,Z1893,Z1893⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),Z6252,(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩⟩,⟨⟨Z480,Z4394,Z7675,Z480⟩,⟨Z1282,(R Z5253 u36 36),Z1282,Z1282⟩,⟨(R u121 Z2126 121),(R Z5665 u36 36),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6546 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u78 Z700 78),Z4598,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1487,Z5364,Z1487,Z1487⟩,⟨(R u126 Z2386 126),Z5762,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,Z6790,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7052 u75 75),(R u65 Z25 65)⟩,⟨(R u84 Z950 84),Z4815,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1740,Z5488,Z1740,Z1740⟩,⟨Z2655,Z6028,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z308 7),Z4199,Z7364,(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),Z4893,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,(R Z5596 u36 36),Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z6324,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z546,Z4443,(R Z7751 u28 28),Z546⟩,⟨(R Z1363 u28 28),Z5272,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2196 44),(R Z5687 u36 36),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6620,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z777,Z4646,Z777,Z777⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5393 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2425,Z5789,Z2425,Z2425⟩,⟨Z3501,Z6887,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R Z7216 u75 75),(R u1 Z44 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4834 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1762,Z5515,Z1762,Z1762⟩,⟨(R u54 Z2723 54),(R Z6104 u75 75),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z363 71),Z4270,Z7458,(R u71 Z363 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R Z5210 u36 36),(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u7 Z1992 7),Z5616,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),(R Z6394 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z4498 u36 36) u117 117),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1421,(R Z5294 u117 117),Z1421,Z1421⟩,⟨(R u44 Z2249 44),Z5710,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3326,Z6708,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z814 1),Z4691,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1592,Z5422,Z1592,Z1592⟩,⟨Z2454,(R Z5819 u117 117),Z2454,Z2454⟩,⟨Z3566,(R Z6911 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R (R (R Z7255 u28 28) u75 75) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u69 69),Z4853,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1813,Z5541,Z1813,Z1813⟩,⟨(R Z2849 u56 56),(R Z6188 u75 75),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z436 u75 75),Z4330,(R (R Z7592 u28 28) u104 104),(R Z436 u75 75)⟩,⟨(R u120 Z1228 120),(R Z5235 u36 36),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R Z5639 u117 117),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6456 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4547,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u84 Z1437 84),(R Z5336 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2321 u61 61),Z5736,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3380,(R Z6753 u75 75),Z3380,Z3380⟩⟩,⟨⟨Z873,Z4775,Z873,Z873⟩,⟨Z1639,(R Z5444 u36 36),Z1639,Z1639⟩,⟨(R u57 Z2512 57),(R Z5849 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z6968,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3692,Z7024,(R u1 Z11 1)⟩,⟨Z910,Z4800,Z910,Z910⟩,⟨(R u65 Z1695 65),Z5471,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u118 118),Z5988,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4010,(R Z7333 u28 28),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1124 u118 118),Z4877,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1898,(R Z5573 u117 117),Z1898,Z1898⟩,⟨(R u57 Z2946 57),Z6268,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4407 u117 117),(R Z7691 u28 28),(R u78 Z484 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5258,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2151 44),(R Z5670 u36 36),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6560 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4606 u117 117),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1497,Z5371,Z1497,Z1497⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5769,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3445,Z6823,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7101,(R u65 Z32 65)⟩,⟨(R u84 Z997 84),Z4819,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1746,(R Z5495 u117 117),Z1746,Z1746⟩,⟨Z2659,Z6040,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),Z4226,(R Z7391 u104 104),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z4900 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,Z5600,Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z6342 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z551,Z4466,Z7779,Z551⟩,⟨Z1369,Z5277,Z1369,Z1369⟩,⟨Z2226,(R Z5692 u36 36),Z2226,Z2226⟩,⟨(R u126 Z3302 126),(R Z6636 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z783 u8 8),(R Z4658 u117 117),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1560,Z5402,Z1560,Z1560⟩,⟨Z2430,Z5796,Z2430,Z2430⟩,⟨Z3517,(R Z6891 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R Z7224 u75 75),(R u65 Z64 65)⟩,⟨Z1023,(R Z4839 u36 36),Z1023,Z1023⟩,⟨Z1777,(R Z5523 u36 36),Z1777,Z1777⟩,⟨(R Z2745 u61 61),Z6128,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z386 u104 104),Z4286,Z7506,(R Z386 u104 104)⟩,⟨(R u120 Z1212 120),Z5216,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1997 7),(R Z5621 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),Z6408,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z599,Z4514,Z599,Z599⟩,⟨(R u84 Z1425 84),Z5301,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2258 44),Z5717,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3341,Z6725,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z830 1),(R Z4714 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1602 u79 79),(R Z5427 u117 117),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u44 Z2472 44),Z5827,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3574,Z6921,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3875,(R Z7262 u75 75),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R Z1075 u69 69) u117 117),Z4859,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1848,Z5545,Z1848,Z1848⟩,⟨(R u120 Z2857 120),(R Z6200 u75 75),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z461 u14 14),Z4350,Z7599,(R Z461 u14 14)⟩,⟨(R u57 Z1248 57),Z5239,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R Z5648 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6476 u104 104),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z683 78),Z4567,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1443,Z5344,Z1443,Z1443⟩,⟨Z2334,Z5745,Z2334,Z2334⟩,⟨Z3386,(R (R Z6759 u75 75) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R Z888 u20 20),Z4779,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1653,(R (R Z5450 u36 36) u117 117),Z1653,Z1653⟩,⟨(R u121 Z2535 121),(R Z5858 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,Z6976,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R Z7039 u75 75),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),Z4804,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1703 65),Z5475,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6002,Z2619,Z2619⟩⟩,⟨⟨(R u78 Z287 78),Z4023,Z7340,(R u78 Z287 78)⟩,⟨Z1129,Z4883,Z1129,Z1129⟩,⟨(R Z1919 u69 69),(R Z5582 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2950 121),(R Z6288 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z496,(R Z4421 u36 36),(R Z7718 u104 104),Z496⟩,⟨Z1337,Z5263,Z1337,Z1337⟩,⟨(R Z2185 u108 108),(R Z5674 u36 36),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3247,Z6576,Z3247,Z3247⟩⟩,⟨⟨(R u7 Z714 7),Z4618,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1533 126),(R Z5378 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2403,Z5774,Z2403,Z2403⟩,⟨Z3470,Z6853,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R Z7176 u75 75),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),Z4825,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1753,(R Z5505 u117 117),Z1753,Z1753⟩,⟨(R Z2663 u116 116),Z6060,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4235,Z7428,(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5197,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1975 u118 118),(R Z5604 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6360,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u44 Z559 44),(R Z4478 u36 36),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1378,(R Z5281 u117 117),Z1378,Z1378⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z5697 u36 36),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u126 Z3306 126),Z6664,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z798 78),Z4670,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1568,Z5407,Z1568,Z1568⟩,⟨Z2439,Z5801,Z2439,Z2439⟩,⟨Z3524,Z6895,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R Z7237 u75 75),(R u65 Z68 65)⟩,⟨Z1032,(R Z4844 u36 36),Z1032,Z1032⟩,⟨Z1791,(R (R Z5528 u36 36) u117 117),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6146,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4298 u117 117),(R Z7568 u28 28),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),Z5222,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2021 71),Z5626,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3055 121),Z6424,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4527,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1429 84),(R Z5308 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z5721 u117 117),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3355,Z6732,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z847 65),Z4730,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5834 u117 117),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3591,Z6929,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3883,Z7295,(R u84 Z179 84)⟩,⟨(R u54 Z1080 54),Z4863,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5552,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2868,(R Z6224 u75 75),Z2868,Z2868⟩⟩,⟨⟨Z469,Z4366,Z7622,Z469⟩,⟨(R u121 Z1268 121),(R Z5243 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),(R Z5654 u36 36),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3195 126),Z6500,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4575 u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5352 u36 36),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2344,Z5753,Z2344,Z2344⟩,⟨Z3413,Z6767,Z3413,Z3413⟩⟩,⟨⟨Z895,Z4786,Z895,Z895⟩,⟨Z1657,Z5455,Z1657,Z1657⟩,⟨(R u121 Z2548 121),(R Z5871 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z6986,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R (R Z7043 u28 28) u75 75),(R u65 Z19 65)⟩,⟨Z943,Z4811,Z943,Z943⟩,⟨(R Z1734 u36 36),Z5481,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2634,Z6020,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z291 78),Z4043,Z7352,(R u78 Z291 78)⟩,⟨(R u7 Z1139 7),Z4888,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5589 u36 36),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2954 121),Z6304,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z515,Z4434,(R (R Z7736 u28 28) u104 104),Z515⟩,⟨Z1341,Z5268,Z1341,Z1341⟩,⟨Z2189,(R Z5679 u36 36),Z2189,Z2189⟩,⟨Z3259,(R Z6596 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u7 Z722 7),Z4627,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1541 126),(R Z5386 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2413,(R Z5779 u117 117),Z2413,Z2413⟩,⟨Z3489,Z6873,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R Z7193 u75 75),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),Z4830,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1757,Z5511,Z1757,Z1757⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6080,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4255,(R (R Z7451 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5204 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),Z5610,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),Z6374,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z584,(R Z4490 u36 36),Z584,Z584⟩,⟨(R Z1390 u75 75),(R Z5288 u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u44 Z2243 44),(R (R Z5703 u36 36) u117 117),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3321,(R (R Z6684 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z803,(R Z4679 u117 117),Z803,Z803⟩,⟨Z1583,Z5418,Z1583,Z1583⟩,⟨(R Z2450 u79 79),Z5806,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3550,Z6900,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R Z7247 u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,Z4849,Z1047,Z1047⟩,⟨Z1797,Z5535,Z1797,Z1797⟩,⟨Z2836,(R Z6174 u75 75),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),Z4315,(R Z7588 u28 28),(R u65 Z421 65)⟩,⟨(R u120 Z1223 120),Z5229,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2051 u36 36) u56 56),Z5632,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨(R u121 Z3059 121),(R Z6432 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4535,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1433,(R Z5323 u117 117),Z1433,Z1433⟩,⟨(R (R Z2316 u46 46) u61 61),Z5731,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,(R Z6743 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z854 65),Z4771,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2505 u104 104) u108 108),Z5841,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3611,Z6953,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3986,Z7319,(R u84 Z187 84)⟩,⟨Z1088,Z4868,Z1088,Z1088⟩,⟨Z1879,Z5560,Z1879,Z1879⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6236,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z476,Z4379,Z7654,Z476⟩,⟨(R u121 Z1276 121),(R Z5248 u36 36),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R Z5661 u36 36),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z6534 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z693 78),Z4587,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1474,(R Z5357 u36 36),Z1474,Z1474⟩,⟨(R u126 Z2377 126),(R Z5757 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,Z6778,Z3422,Z3422⟩⟩,⟨⟨(R u84 Z902 84),Z4790,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1666 1),(R Z5460 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2567 54),(R Z5964 u75 75),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3651,(R Z6995 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7019,(R u1 Z6 1)⟩,⟨Z907,Z4797,Z907,Z907⟩,⟨(R u65 Z1689 65),Z5466,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z5978,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3999,(R Z7327 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z4874,Z1105,Z1105⟩,⟨Z1894,(R Z5568 u117 117),Z1894,Z1894⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z6256 u28 28),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z481,Z4399,(R Z7676 u116 116),Z481⟩,⟨Z1288,(R (R Z5254 u36 36) u117 117),Z1288,Z1288⟩,⟨(R u121 Z2128 121),(R Z5666 u36 36),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,(R Z6548 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z701 78),Z4599,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1490,Z5365,Z1490,Z1490⟩,⟨(R u126 Z2388 126),(R Z5764 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,(R Z6808 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,Z7062,(R u65 Z26 65)⟩,⟨(R u84 Z952 84),Z4816,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1741,(R Z5490 u117 117),Z1741,Z1741⟩,⟨Z2656,Z6030,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z309 7),(R Z4206 u36 36),Z7367,(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z4896,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1937,(R Z5597 u36 36),Z1937,Z1937⟩,⟨(R u121 Z2959 121),Z6328,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z547,Z4451,(R Z7753 u28 28),Z547⟩,⟨(R Z1364 u28 28),(R Z5273 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2198 44),(R Z5688 u36 36),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3293 126),Z6628,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z779 u8 8) u14 14),Z4647,(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,⟨Z1553,Z5396,Z1553,Z1553⟩,⟨Z2427,Z5790,Z2427,Z2427⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R (R Z7217 u28 28) u75 75),(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4836,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1763,(R Z5517 u117 117),Z1763,Z1763⟩,⟨(R u54 Z2729 54),Z6112,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z365 71),Z4271,(R Z7459 u116 116),(R u71 Z365 71)⟩,⟨(R (R Z1206 u8 8) u56 56),Z5211,(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R u7 Z1993 7),Z5617,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),Z6398,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z4506 u36 36),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u84 Z1422 84),Z5296,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2252 44),Z5711,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3328,Z6713,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z817 1),(R Z4695 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1594,Z5423,Z1594,Z1594⟩,⟨(R u44 Z2459 44),Z5822,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3569,(R Z6916 u75 75),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R (R Z7256 u28 28) u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z4854,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1814,Z5542,Z1814,Z1814⟩,⟨(R Z2850 u56 56),(R Z6192 u75 75),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z440,Z4334,(R Z7594 u28 28),Z440⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),Z5641,(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨(R Z3119 u116 116),Z6460,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z679 78),Z4551,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1438 84),(R Z5340 u36 36),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2323,(R Z5739 u117 117),Z2323,Z2323⟩,⟨Z3382,(R (R Z6754 u28 28) u75 75),Z3382,Z3382⟩⟩,⟨⟨Z882,Z4776,Z882,Z882⟩,⟨Z1640,(R Z5445 u36 36),Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z5852,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z6972 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R Z7025 u116 116),(R u1 Z12 1)⟩,⟨Z915,(R Z4801 u36 36),Z915,Z915⟩,⟨(R u65 Z1698 65),Z5472,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z5990 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R Z270 u8 8),Z4014,Z7336,(R Z270 u8 8)⟩,⟨(R Z1126 u118 118),Z4878,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1899,Z5575,Z1899,Z1899⟩,⟨(R u57 Z2947 57),Z6272,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z485 78),Z4414,Z7699,(R u78 Z485 78)⟩,⟨Z1322,Z5260,Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5671 u36 36),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6562 u28 28) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4607 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1498,Z5373,Z1498,Z1498⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5770 u117 117),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3446,Z6833,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,Z7112,(R u65 Z33 65)⟩,⟨(R u84 Z998 84),Z4820,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1749,Z5497,Z1749,Z1749⟩,⟨(R Z2660 u116 116),Z6048,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4227,(R Z7413 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z4903,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5601,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2963 121),Z6350,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u44 Z553 44),Z4467,(R Z7788 u104 104),(R u44 Z553 44)⟩,⟨Z1372,Z5278,Z1372,Z1372⟩,⟨Z2232,(R Z5693 u36 36),Z2232,Z2232⟩,⟨(R u126 Z3303 126),Z6644,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z795 78),(R Z4659 u117 117),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1563,Z5403,Z1563,Z1563⟩,⟨Z2432,Z5797,Z2432,Z2432⟩,⟨Z3519,Z6892,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R Z7227 u75 75),(R u65 Z65 65)⟩,⟨Z1025,(R Z4840 u36 36),Z1025,Z1025⟩,⟨(R Z1787 u36 36),(R Z5524 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6132 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z387,Z4290,Z7516,Z387⟩,⟨(R u84 Z1213 84),Z5217,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2016 71),Z5623,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),(R Z6410 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z612,Z4515,Z612,Z612⟩,⟨Z1426,Z5302,Z1426,Z1426⟩,⟨(R u44 Z2261 44),Z5718,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3351,(R Z6726 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),(R Z4715 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u79 79),Z5429,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5828 u117 117),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3575,(R Z6922 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3880,(R (R Z7263 u75 75) u116 116),(R (R Z163 u8 8) u36 36)⟩,⟨Z1076,Z4860,Z1076,Z1076⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5547 u117 117),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u120 Z2858 120),(R Z6208 u75 75),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z462 u14 14),Z4351,Z7602,(R Z462 u14 14)⟩,⟨(R u57 Z1253 57),Z5240,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2091 57),(R Z5649 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6484,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4571,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1447,Z5345,Z1447,Z1447⟩,⟨Z2336,(R Z5748 u117 117),Z2336,Z2336⟩,⟨Z3388,(R Z6761 u75 75),Z3388,Z3388⟩⟩,⟨⟨(R u84 Z891 84),(R Z4780 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1654,(R Z5452 u36 36),Z1654,Z1654⟩,⟨(R u121 Z2541 121),(R Z5859 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3637,(R Z6977 u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R Z7040 u75 75),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z4806,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5477 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6004,Z2620,Z2620⟩⟩,⟨⟨(R u78 Z288 78),Z4031,Z7342,(R u78 Z288 78)⟩,⟨(R u7 Z1132 7),Z4884,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5583 u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2951 121),Z6292,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z499,(R Z4422 u36 36),(R Z7721 u116 116),Z499⟩,⟨Z1338,(R Z5264 u117 117),Z1338,Z1338⟩,⟨(R Z2186 u108 108),(R Z5675 u36 36),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3256,Z6580,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z716 7),Z4619,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1535 126),Z5382,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2404,(R Z5775 u117 117),Z2404,Z2404⟩,⟨Z3471,Z6866,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R Z7182 u75 75),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),(R Z4826 u36 36),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1754,Z5508,Z1754,Z1754⟩,⟨(R Z2664 u116 116),(R Z6064 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4239 u117 117),Z7438,(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5200,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5606,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6362 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4485 u36 36),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1385,Z5283,Z1385,Z1385⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z5698 u36 36) u117 117),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3317,Z6672,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z799 78),Z4671,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1571,(R Z5413 u117 117),Z1571,Z1571⟩,⟨Z2441,Z5802,Z2441,Z2441⟩,⟨Z3545,(R Z6896 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R (R Z7238 u28 28) u75 75),(R u65 Z69 65)⟩,⟨Z1038,(R (R Z4845 u36 36) u117 117),Z1038,Z1038⟩,⟨Z1793,(R Z5531 u36 36),Z1793,Z1793⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6148,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4306,Z7572,(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z5225,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2022 71),Z5627,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3056 121),Z6426,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4530,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1430,(R Z5309 u117 117),Z1430,Z1430⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5726,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3357,Z6736,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z4731,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1614,Z5434,Z1614,Z1614⟩,⟨(R (R Z2502 u104 104) u108 108),Z5837,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3593,Z6931,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3885,Z7298,(R u84 Z184 84)⟩,⟨Z1082,(R Z4864 u117 117),Z1082,Z1082⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5553,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2869,(R (R Z6226 u75 75) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z470,Z4367,Z7637,Z470⟩,⟨(R u121 Z1270 121),Z5245,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),(R Z5656 u36 36),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3198 126),Z6508,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4582,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5353 u36 36),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2345,Z5754,Z2345,Z2345⟩,⟨Z3415,Z6768,Z3415,Z3415⟩⟩,⟨⟨Z897,(R Z4787 u36 36),Z897,Z897⟩,⟨Z1658,Z5456,Z1658,Z1658⟩,⟨(R Z2556 u117 117),Z5956,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R Z6987 u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R Z7045 u75 75),(R u65 Z21 65)⟩,⟨(R u84 Z945 84),Z4812,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1735 u36 36),Z5482,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2637,(R Z6022 u116 116),Z2637,Z2637⟩⟩,⟨⟨Z292,Z4046,(R Z7353 u28 28),Z292⟩,⟨(R u7 Z1141 7),Z4889,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,(R Z5591 u36 36),Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z6310 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z517,Z4435,(R Z7738 u28 28),Z517⟩,⟨Z1355,Z5269,Z1355,Z1355⟩,⟨(R u44 Z2193 44),(R Z5680 u36 36),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3260,Z6600,Z3260,Z3260⟩⟩,⟨⟨(R u7 Z723 7),Z4631,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5389,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2418,Z5782,Z2418,Z2418⟩,⟨Z3491,(R Z6884 u75 75),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R Z7196 u75 75),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),Z4831,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1758,Z5512,Z1758,Z1758⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),(R Z6084 u104 104),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4259,(R Z7452 u28 28),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1182,Z5206,Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z5611,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z6376,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z589,(R Z4494 u36 36),Z589,Z589⟩,⟨(R Z1391 u75 75),Z5290,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u44 Z2245 44),(R (R Z5704 u36 36) u117 117),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3322,(R Z6686 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z804,Z4685,Z804,Z804⟩,⟨Z1584,(R Z5419 u36 36),Z1584,Z1584⟩,⟨(R Z2451 u79 79),(R Z5807 u117 117),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3551,(R Z6904 u75 75),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R (R Z7248 u28 28) u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z4850,Z1049,Z1049⟩,⟨Z1799,Z5536,Z1799,Z1799⟩,⟨Z2839,(R Z6176 u75 75),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),Z4319,(R Z7589 u28 28),(R u65 Z422 65)⟩,⟨(R u120 Z1224 120),(R Z5231 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2052 u8 8) u36 36),Z5633,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u121 Z3060 121),Z6440,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4537 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1434 84),Z5327,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5732,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,Z6747,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z856 65),(R Z4772 u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1635,(R Z5439 u117 117),Z1635,Z1635⟩,⟨(R (R Z2506 u104 104) u108 108),Z5842,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3613,(R Z6961 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z189,Z3990,Z7320,Z189⟩,⟨(R u54 Z1089 54),Z4869,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1883,Z5561,Z1883,Z1883⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6240,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z477 78),Z4382,Z7661,(R u78 Z477 78)⟩,⟨(R u121 Z1277 121),(R Z5249 u36 36),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),(R Z5662 u36 36),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3203 126),(R Z6536 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z695 78),Z4590,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1475,(R Z5361 u36 36),Z1475,Z1475⟩,⟨(R u126 Z2380 126),Z5759,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,(R Z6783 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u84 Z903 84),Z4792,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1672 1),Z5462,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2572 54),Z5968,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3661,Z7002,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37270 ok37270)
