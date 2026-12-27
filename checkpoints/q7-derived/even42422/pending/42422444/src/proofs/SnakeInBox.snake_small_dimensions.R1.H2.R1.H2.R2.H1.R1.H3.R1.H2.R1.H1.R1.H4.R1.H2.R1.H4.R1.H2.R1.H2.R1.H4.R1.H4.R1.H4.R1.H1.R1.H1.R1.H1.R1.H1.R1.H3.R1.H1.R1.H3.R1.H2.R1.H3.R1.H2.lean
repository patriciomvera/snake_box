import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s32793 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 1035953265466703896) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166948361) (lf 9150566950839874437184) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742765) (lf 8191237149027105013768) (lf 7315742765) (lf 7315742765))) (node (node (lf 79791760605864921497911300) (lf 7113736203) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 1035913683047989276) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 139654620758136) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7969741118750436147220) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 1026930675263766600) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 136347495612456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 738671711003901972) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244301) (lf 936833391868379162) (lf 3244301) (lf 3244301))) (node (node (lf 14698127515) (lf 1116978477548142616) (lf 14698127515) (lf 14698127515)) (node (lf 13356277955) (lf 8412580088802280210486) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 7969669054559328321544) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 104465953521726) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 1116978477548240924) (lf 56628540153895) (lf 56628540153895)) (node (lf 972891882211819716) (lf 9150539933640156676168) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140203773452495) (lf 972852293282758664) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1663115) (lf 85769020735499) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 11543085096) (lf 7449600047) (lf 7449600047)) (node (lf 51132995624981) (lf 1035944469642133588) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007723) (lf 7305793440084505690132) (lf 1007723) (lf 1007723))) (node (node (lf 5704425491) (lf 1138794) (lf 5704425491) (lf 5704425491)) (node (lf 104466222497946) (lf 819749695953223724) (lf 104466222497946) (lf 104466222497946)) (node (lf 999920078253867210) (lf 134704671424600) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 1071957877390688292) (lf 3227927) (lf 3227927))) (node (node (lf 10537312397) (lf 981879282806915096) (lf 10537312397) (lf 10537312397)) (node (lf 11953940559313576148996) (lf 139650191573046) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134568226422339960868) (lf 6493992579054663139336) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3227973) (lf 7674737351848366751806) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 8486322014807327686684) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465223) (lf 9150620998433449492552) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 8191020978444014092300) (lf 1007699) (lf 1007699))) (node (node (lf 647199) (lf 126452897726504) (lf 647199) (lf 647199)) (node (lf 1499315) (lf 12885426216) (lf 1499315) (lf 1499315)) (node (lf 9003002018649834406084) (lf 8486529214475047567450) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544902529086) (lf 7010501420816051503126) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237015) (lf 7114244107) (lf 1237015) (lf 1237015)) (node (lf 11732696719070564040734) (lf 119858310889516) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 52232909938767) (lf 5534653800828964536328) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440925) (lf 7305703377987562766374) (lf 3440925) (lf 3440925))) (node (node (lf 1826975) (lf 105560230330392) (lf 1826975) (lf 1826975)) (node (lf 1630279) (lf 981884781439172662) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 7674593206973476683784) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 7969930297422576746566) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 85770966892568) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 10469687324) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 16643981398) (lf 14966972615) (lf 14966972615)) (node (lf 1108019663920054450) (lf 6051225691885624573972) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957261) (lf 954863185621057590) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 14630469672) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603593) (lf 1103496267042521096) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 101165136936982) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 1117019160754192486) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575613) (lf 1116987273641639980) (lf 12953575613) (lf 12953575613)) (node (lf 1827037) (lf 7453151213295266594824) (lf 1827037) (lf 1827037)) (node (lf 3195179) (lf 7969885243834116915238) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 16643981336) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 119859653066816) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500754985) (lf 855785093397463048) (lf 66527500754985) (lf 66527500754985)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 6778298373) (lf 139646433312792) (lf 6778298373) (lf 6778298373)) (node (lf 57729796874249) (lf 116561655005256) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 7969885227341442498568) (lf 15906676909) (lf 15906676909))) (node (node (lf 900799099506311300) (lf 85771235426332) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 8486484144393913319452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 116555346788436) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 7305703368091958116372) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 1117002667811340360) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 119853881704488) (lf 136352328261814) (lf 136352328261814)) (node (lf 52233044189267) (lf 134702523695130) (lf 52233044189267) (lf 52233044189267)) (node (lf 3162383) (lf 7969741127546529169444) (lf 3162383) (lf 3162383))) (node (node (lf 8043492070650799079562) (lf 327704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 7822320307239519846454) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 6125012661583527231496) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 107764488405060) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 94568469331996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972891882211819656) (lf 1035937872303800392) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040730801) (lf 5682263784414951669772) (lf 16040730801) (lf 16040730801))) (node (node (lf 9887652990688889487364) (lf 94567328481320) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605713) (lf 1116987273641295912) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972254741) (lf 9372062998708729348180) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 882786897804951572) (lf 893021) (lf 893021))) (node (node (lf 1677893637) (lf 17046683659) (lf 1677893637) (lf 1677893637)) (node (lf 1548461) (lf 9150404810258172526636) (lf 1548461) (lf 1548461)) (node (lf 999919527894007962) (lf 134706147819630) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408153) (lf 7674728330355460833316) (lf 3408153) (lf 3408153))) (node (node (lf 14832345229) (lf 12214255640) (lf 14832345229) (lf 14832345229)) (node (lf 125907571876035) (lf 8486457137089800208438) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099004218327990436) (lf 7453223270889304653832) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211591) (lf 8191246189211708604484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 7822284264148849655836) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 9372062992111659581512) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 828752500785184780) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 139647037456424) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 1035933474257109032) (lf 1466515) (lf 1466515)) (node (lf 9003002018649834291348) (lf 1117012562409242714) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310257855) (lf 7010510428015306260502) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 47832447000599) (lf 139646433148939) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200686117047) (lf 136350985551916) (lf 140200686117047) (lf 140200686117047)) (node (lf 12913148743045081579550) (lf 6493884492663606050824) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309861) (lf 882806693175001126) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 109956934729752) (lf 12819095703) (lf 12819095703)) (node (lf 56630687948871) (lf 9371972910223507357750) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 8781397851398063046664) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 972886378143219782) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 94560952975371) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 10469851164) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 14630600794) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 828752501322055700) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 1035927979182309430) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 16643981352) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106505241) (lf 666609718919331852) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 7674737329858134196246) (lf 3449251) (lf 3449251))) (node (node (lf 10330573011789929414664) (lf 85764591550488) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115557171377) (lf 9150566939844758159404) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832836817) (lf 666607518621007880) (lf 14832836817) (lf 14832836817)) (node (lf 3391789) (lf 972878685991010346) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 1026937269984591896) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 136352327729216) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 936849886690279432) (lf 57731139051561) (lf 57731139051561)) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3359083) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 900805692213231644) (lf 94569074278532) (lf 94569074278532)) (node (lf 110514274869385) (lf 126457259802696) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076833839) (lf 7674755336560062316552) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1138699) (lf 10470121500) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 9150611967044938924060) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 8486484175180238897236) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 882806691967041556) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013723795) (lf 1106006) (lf 12013723795) (lf 12013723795)) (node (lf 12819341483) (lf 1144039658134208552) (lf 12819341483) (lf 12819341483)) (node (lf 104576584816600607743361050) (lf 1103490771497566246) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 828759099465662500) (lf 3293455) (lf 3293455))) (node (node (lf 1279072873654468628) (lf 126450682626072) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15235375299) (lf 900819988146356278) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 7231817306008113594376) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375425) (lf 108864000032838) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 126455045701766) (lf 8412490002516081475612) (lf 126455045701766) (lf 126455045701766)) (node (lf 12175328513094792527882) (lf 8412697192288196706376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 130857723101360) (lf 6493920523659648335884) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 774698310208405636) (lf 109960491499560) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460909) (lf 12214255656) (lf 12953460909) (lf 12953460909)) (node (lf 12544182333624451366932) (lf 1117012562409111638) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007229) (lf 891794097059708948) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670547) (lf 1026937269984591883) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 109962706092076) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 134703328591940) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 7674737337554715590692) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 100062672109592) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 981884780365398070) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 738665112659066888) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 7969930296323065118788) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331913224) (lf 8486367050803601473564) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449862223) (lf 126458065109076) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 972878683977744396) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 11543863340) (lf 1695883) (lf 1695883)) (node (lf 20669825044) (lf 109956934729768) (lf 20669825044) (lf 20669825044)) (node (lf 47834326425623) (lf 1117018059967381604) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243140798) (lf 7969741119849947774998) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 84023517546408279781031942) (lf 1117012563684425818) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325151) (lf 8412670155297269645356) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 8190984947447971807240) (lf 17114587355) (lf 17114587355)) (node (lf 3260711) (lf 972878685722574886) (lf 3260711) (lf 3260711))) (node (node (lf 1581215) (lf 1117002666804314136) (lf 1581215) (lf 1581215)) (node (lf 98531217821735768226848774) (lf 7822320312737077985344) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071983720075411622) (lf 7453250292487068925960) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490133) (lf 972891875701358672) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 116557292929048) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 8043735265026314502172) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513254010252492816) (lf 15301689444) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147447) (lf 7674584206371291693076) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 12886040640) (lf 1187977) (lf 1187977)) (node (lf 105015642742935) (lf 1026937269984591912) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 1103486371706159116) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 972859989864153110) (lf 3178761) (lf 3178761))) (node (node (lf 10404098780955983101962) (lf 900805692213133336) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 869299194305118384) (lf 9150611975841031946284) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 122060556402896) (lf 6272568599774962565128) (lf 122060556402896) (lf 122060556402896)) (node (lf 3211569) (lf 101166881767472) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 1144030862041055256) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 8486457142587358347328) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751456828358694338600) (lf 1071957875511640072) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 981870486713860124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 954873077937373256) (lf 119311039013061) (lf 119311039013061)) (node (lf 110621361574202983892762670) (lf 7969930263337716285448) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 614411) (lf 85767678558219) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 1144000075715657756) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 8486529211176512684116) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905708437688) (lf 972878684514615316) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7748434236364146507923) (lf 15301640203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259547) (lf 7084369473998944649260) (lf 12819259547) (lf 12819259547)) (node (lf 122610245066955) (lf 134703329247300) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 909828290805055524) (lf 3227925) (lf 3227925))) (node (node (lf 10537361557) (lf 900814488306286616) (lf 10537361557) (lf 10537361557)) (node (lf 55531042021443) (lf 119858981978166) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134568226422340206660) (lf 8191047997842755108872) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3547567) (lf 972891881070067792) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 100066027552796) (lf 26940786663461) (lf 26940786663461)) (node (lf 119860392116362) (lf 1026930673317609544) (lf 119860392116362) (lf 119860392116362)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 9060401192) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 1026920777309929512) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1144039658134208598) (lf 117112149942421) (lf 117112149942421)) (node (lf 134156258083004) (lf 7010456384819777716246) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 116558702747794) (lf 119856096297046) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823350956087) (lf 900814490588217388) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 1103512763877933126) (lf 1810645) (lf 1810645)) (node (lf 3293467) (lf 7969930278730879074340) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 105558888153112) (lf 6375858207) (lf 6375858207)) (node (lf 1026930679425286276) (lf 1116992771199778870) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 7010510420318724866056) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260747) (lf 972885278631592004) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 8412616103305648078876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 14630469718) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 6124994653782087483412) (lf 2023603) (lf 2023603))) (node (node (lf 927828394321723526) (lf 1035922481624170540) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 11437512784544503578646) (lf 1117002666804314152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151126) (lf 134700107522068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 891813891356016662) (lf 3195139) (lf 3195139))) (node (node (lf 100065692762246) (lf 1117018061242564708) (lf 100065692762246) (lf 100065692762246)) (node (lf 175926223028272) (lf 9371900847131911159852) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699612319) (lf 6493920521460625080328) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408169) (lf 7305793449980110340134) (lf 3408169) (lf 3408169))) (node (node (lf 105563720745104) (lf 14630469656) (lf 105563720745104) (lf 105563720745104)) (node (lf 927851487757353094) (lf 900825485704495168) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755045) (lf 7674638242969750470664) (lf 66527500755045) (lf 66527500755045)) (lf 3424599))) (node (node (node (lf 40133852274697) (lf 119855827861528) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511141) (lf 9150539909450900865052) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712329) (lf 136354877866086) (lf 1712329) (lf 1712329)) (node (lf 7986798679) (lf 6494001592850987663380) (lf 7986798679) (lf 7986798679))) (node (node (lf 1712273) (lf 13422911560) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925158) (lf 1144030862041055272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601495359512) (lf 1103503963892465676) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3293449) (lf 8191210137324945391642) (lf 3293449) (lf 3293449))) (node (node (lf 87421711769747) (lf 981870486713761816) (lf 87421711769747) (lf 87421711769747)) (node (lf 5570601027) (lf 9372062976718496792620) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 7231799291609604079624) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 7969885249331675054128) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 136347495612440) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1026926274868330560) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288167125515646877738) (lf 7305793433487435923464) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 6778331173) (lf 125351439925272) (lf 6778331173) (lf 6778331173)) (node (lf 57729259970569) (lf 8486529200181396406336) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693613) (lf 882780300735184904) (lf 7315693613) (lf 7315693613))) (node (node (lf 79791760605869319544422404) (lf 9329000472) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6936768500368374268044) (lf 85769021210652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 981901273039814740) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 747678908983590932) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 1035937874518523976) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 139646433148968) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 134702523645972) (lf 16711885001) (lf 16711885001)) (node (lf 3260685) (lf 6494001601647080685604) (lf 3260685) (lf 3260685))) (node (node (lf 10671579283) (lf 1144000075715018776) (lf 10671579283) (lf 10671579283)) (node (lf 13624713411) (lf 8486367065097252634678) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 8191029983444245594120) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 891820490707484740) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 1144000075715117084) (lf 56628540203047) (lf 56628540203047)) (node (lf 7969930299079227113608) (lf 9371900862525073948744) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139654017630414) (lf 999873891047030792) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 24740957921293) (lf 1116978478823964700) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450033) (lf 954857684640038952) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 9371981933915436531796) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007707) (lf 7674728321559367811092) (lf 1007707) (lf 1007707))) (node (node (lf 15944596496389) (lf 16644104312) (lf 15944596496389) (lf 15944596496389)) (node (lf 103366039781530) (lf 8043600165833586163756) (lf 103366039781530) (lf 103366039781530)) (node (lf 999920078253867162) (lf 134705074077790) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 7305766427282834440228) (lf 3277079) (lf 3277079))) (node (node (lf 12684861589) (lf 1026915279751708696) (lf 12684861589) (lf 12684861589)) (node (lf 97926681115941660810297348) (lf 954863182332723254) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497435301) (lf 828752500516749320) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260741) (lf 891817186803892286) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 9150404801462079504412) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376005711) (lf 9371981927318366765128) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 666609717644263436) (lf 1007667) (lf 1007667))) (node (node (lf 647215) (lf 126453166161960) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 954868679756480552) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406036) (lf 1026940568922259546) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902398014) (lf 7231862349700968775702) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47830433718291) (lf 9329000534) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953575607) (lf 125355869110316) (lf 12953575607) (lf 12953575607)) (node (lf 69825364451415) (lf 5682227753418909384712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490077) (lf 7969786164642314584102) (lf 3490077) (lf 3490077))) (node (node (lf 10671579287) (lf 1116998268757737496) (lf 10671579287) (lf 10671579287)) (node (lf 47833655337027) (lf 9150566945342316298294) (lf 47833655337027) (lf 47833655337027)) (node (lf 127008828350631) (lf 7969741112153366380552) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244369) (lf 8191291226307494019142) (lf 3244369) (lf 3244369)))) (node (node (node (lf 73735) (lf 85763786211339) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 119857237147676) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 17046683734) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 828747003763834900) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 100064618528822) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 15301640232) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 1103500665089097736) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 7305766419586253045782) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 136348770959466) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691389105) (lf 8412697176895033917484) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967054545) (lf 7674512142180183867400) (lf 14967054545) (lf 14967054545)) (node (lf 3244331) (lf 891803992664358950) (lf 3244331) (lf 3244331))) (node (node (lf 3422871587) (lf 17046683672) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 125357211287616) (lf 1646665) (lf 1646665)) (node (lf 57731273269289) (lf 882806691161735176) (lf 57731273269289) (lf 57731273269289)) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3228009) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 774704900767809564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745161) (lf 13422477384) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 8191246156226359771144) (lf 1957999) (lf 1957999))) (node (node (lf 900799099506311300) (lf 774704900767711239) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 981870487788011548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 1117009263874195540) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 7969786154746709934100) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1117002668079775816) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 1035953265466703912) (lf 16644513974) (lf 16644513974)) (node (lf 51133398278219) (lf 134702523777060) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211535) (lf 747687705076613156) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 116553870016536) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 900819986804178998) (lf 14161600707) (lf 14161600707)) (node (lf 1035953273856082082) (lf 6272586614173472079880) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 936857586492899398) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 7822194192156302082076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211803272) (lf 109958277021768) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906513073) (lf 6051198665889813790732) (lf 15906513073) (lf 15906513073))) (node (node (lf 9887652997285959254020) (lf 100064618266664) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 91880723694654925561987088) (lf 1144008871808172072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51132995510293) (lf 1026940568519524438) (lf 51132995510293) (lf 51132995510293)) (node (lf 208915397443676) (lf 7674737328758622568468) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5704458261) (lf 116557292945492) (lf 5704458261) (lf 5704458261)) (node (lf 1548445) (lf 7379562415175108132908) (lf 1548445) (lf 1548445)) (node (lf 1810525) (lf 1103490773510832196) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 8191237164420267802660) (lf 3424537) (lf 3424537))) (node (node (lf 8117414155484147122316) (lf 954863182198259736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182403) (lf 954863183674900534) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 7674584199774221926408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 891820485338775620) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 864776896133988380) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 14227783764) (lf 7449731147) (lf 7449731147)) (node (lf 13651140118577370775602) (lf 7231862344203410636812) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1302673) (lf 139646432772107) (lf 1302673) (lf 1302673)) (node (lf 20669939748) (lf 105560230330408) (lf 20669939748) (lf 20669939748)) (node (lf 52232775721031) (lf 1144034160576118874) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203773386943) (lf 7231871356900223533078) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84022336846697872777953286) (lf 1026940568519524363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117023) (lf 139649520484396) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913288357382577569822) (lf 7305541231908302716936) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 891813892429758502) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 981894675969933336) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 1116992771199942710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 6494019600652427411464) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 999907975907491910) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122439) (lf 100064618266648) (lf 1122439) (lf 1122439)) (node (lf 59926672416805) (lf 136349911810076) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513254010252492816) (lf 136354072559706) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523817079) (lf 7231862348601457147924) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187981) (lf 1116992772475125814) (lf 1187981) (lf 1187981)) (node (lf 135802102669463) (lf 17046683688) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882073) (lf 1103466580496564236) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 7969885235038023893014) (lf 3514795) (lf 3514795))) (node (node (lf 1261056275853262856) (lf 774704900767711256) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953559225) (lf 9371927868729675431980) (lf 12953559225) (lf 12953559225)) (node (lf 1810649) (lf 5682272789415183171592) (lf 1810649) (lf 1810649)) (node (lf 3457325) (lf 101166479114282) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 1035944469373550616) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 139650862661696) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 972878683709308936) (lf 66527500509225) (lf 66527500509225)) (lf 3539291)))) (node (node (node (node (lf 548899) (lf 3391851) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 10469310492) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311039013063) (lf 13422641224) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826438324303) (lf 7969903241739952013320) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 106507) (lf 954848891969896476) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 9371972895929856196636) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 981901274113589332) (lf 14295916691) (lf 14295916691)) (node (lf 206716307046488) (lf 891813891221798932) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14161207443) (lf 1138774) (lf 14161207443) (lf 14161207443)) (node (lf 12819341467) (lf 1117019159478976552) (lf 12819341467) (lf 12819341467)) (node (lf 104576584825607806998102042) (lf 1103512761730449446) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326223) (lf 7969786163542802956324) (lf 3326223) (lf 3326223))) (node (node (lf 1279072873654468620) (lf 7113867288) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1613893) (lf 9150485880549023481910) (lf 1613893) (lf 1613893)) (node (lf 59930430971973) (lf 7453178234893030866952) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408193) (lf 1071965575314260038) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 8486276978811053899804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 981894677043822664) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15973613744) (lf 828743704692031500) (lf 15973613744) (lf 15973613744))) (node (node (lf 774704907479523466) (lf 1105960) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879686289) (lf 954863182198259752) (lf 11879686289) (lf 11879686289)) (node (lf 12544200348022960848916) (lf 1144034160575987798) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1941725) (lf 936830093333495828) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670533) (lf 1035944471588290644) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 900814489246040108) (lf 1564735) (lf 1564735)) (node (lf 1810651) (lf 1103496271203270726) (lf 1810651) (lf 1810651)) (node (lf 3195163) (lf 7969885242734605287460) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 1116992771199516696) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1026920777310191670) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 6272640657369000624136) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 8191291225207982391364) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 109961632350236) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 14227947604) (lf 14027448523) (lf 14027448523)) (node (lf 2007219) (lf 101164465848332) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 1026915282100977708) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 981894675969933352) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1144039658134257764) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203706269886) (lf 747680008495218710) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 100615985488019) (lf 1144034160575987723) (lf 100615985488019) (lf 100615985488019)) (node (lf 140200551833759) (lf 8486457131592242069548) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070879) (lf 5534689829625983565832) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 999900283486847014) (lf 3309863) (lf 3309863))) (node (node (lf 1286289) (lf 1144024264971190296) (lf 1286289) (lf 1286289)) (node (lf 98531217821735768159698950) (lf 900825484362317888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108012517094375590) (lf 8191120055436793167880) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539285) (lf 999913473465630800) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 116557561364504) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 8412670146501176623132) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448521) (lf 136354743648356) (lf 14027448521) (lf 14027448521)) (node (lf 8523800679) (lf 7969732111551181389844) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 105562445103168) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 1035944469373550632) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 1103490769752735756) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211529) (lf 7969732114849716273178) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 10469212184) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 9371972904725949218860) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 6493929528659879837704) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7305793455477668479024) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 125351037157400) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 9150539929242110165056) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076604459) (lf 7305766411889671651336) (lf 61030076604459) (lf 61030076604459)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 1026906483658653724) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455598217) (lf 8412670170690432434248) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718439) (lf 8191291192222633558024) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155211) (lf 85771235803164) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 819749693805658152) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1026937270387376212) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 999900282278887444) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220629) (lf 15301959780) (lf 1220629) (lf 1220629)) (node (lf 12819194011) (lf 7379517379178834346028) (lf 12819194011) (lf 12819194011)) (node (lf 122610245066907) (lf 134703463465030) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277077) (lf 936849888569327652) (lf 3277077) (lf 3277077))) (node (node (lf 10537361549) (lf 11543085080) (lf 10537361549) (lf 10537361549)) (node (lf 55531042054213) (lf 125356540198966) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568226422340206628) (lf 693629116385280008) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3359043) (lf 114361558171728) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 7822239228152575868956) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 9150611991234194735176) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 385035) (lf 125351036780551) (lf 385035) (lf 385035)) (node (lf 450611) (lf 1116992771199516712) (lf 450611) (lf 450611)) (node (lf 121510599237829) (lf 126450951569494) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089087) (lf 8191048005539336503318) (lf 2089087) (lf 2089087))) (node (node (lf 116558232961156) (lf 125353654517846) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956079) (lf 9150485875051465343020) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810589) (lf 134704133898320) (lf 1810589) (lf 1810589)) (node (lf 3326235) (lf 936838889426518052) (lf 3326235) (lf 3326235))) (node (node (lf 1302683) (lf 981890277923356696) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 1144014369366655030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798886) (lf 7231871349203642138632) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293515) (lf 999906876395864132) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074183301) (lf 9059893259) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 900805694495195164) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893198023) (lf 15301640278) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 828744804740546580) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 94565113888779) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 1144024264971190312) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511405016791359471638) (lf 134702523547656) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227907) (lf 936849887629803542) (lf 3227907) (lf 3227907))) (node (node (lf 100066162565254) (lf 1144039658134208523) (lf 100066162565254) (lf 100066162565254)) (node (lf 21475369022) (lf 981879282807259180) (lf 21475369022) (lf 21475369022)) (node (lf 1144036915530023070) (lf 828743704423596040) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457321) (lf 7674728331454972461094) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 15301640216) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 9150485886046581620800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 7969786148149640167432) (lf 57731273498697) (lf 57731273498697)) (lf 3178841))) (node (node (node (lf 40134926082057) (lf 125351036649483) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 9371900838335818137628) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399313) (lf 139653412798566) (lf 14027399313) (lf 14027399313)) (node (lf 7986798647) (lf 828753600833699860) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 954873081225707592) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 119852807929896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601361141784) (lf 134699570495500) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326217) (lf 7674728324857902694426) (lf 3326217) (lf 3326217))) (node (node (lf 10671595675) (lf 1026906483658555416) (lf 10671595675) (lf 10671595675)) (node (lf 5033746499) (lf 105565330604086) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 7305586267904576503816) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 891809490222497840) (lf 3391797) (lf 3391797))) (node (node (lf 2751766563) (lf 139646433148952) (lf 2751766563) (lf 2751766563)) (node (lf 57729796874309) (lf 1116998268757917760) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176132714901618730) (lf 7453367386077380771848) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 3020201989) (lf 1144039658134208536) (lf 3020201989) (lf 3020201989)) (node (lf 57730333810761) (lf 9371972915721065496640) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941733) (lf 7453376393276635529224) (lf 1941733) (lf 1941733))) (node (node (lf 79791760605869320014209030) (lf 136348502523928) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709976289488486564) (lf 1116978477548617756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 1026937269984608340) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 828755799856988180) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 109960223342664) (lf 1812127763) (lf 1812127763)) (node (lf 12886417590) (lf 1026940568519524392) (lf 12886417590) (lf 12886417590)) (node (lf 136354006204616) (lf 134702523662358) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293453) (lf 828753601907441700) (lf 3293453) (lf 3293453))) (node (node (lf 14698143899) (lf 94560953106456) (lf 14698143899) (lf 14698143899)) (node (lf 14161584323) (lf 864791191127326774) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 675614717875765256) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 936856486981271620) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 6715389547731715719196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 936859236700815496) (lf 981894675970048072) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960209) (lf 1071931485487693832) (lf 16040960209) (lf 16040960209))) (node (node (lf 80999653353768227677749252) (lf 1144000075715018763) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 981879282806915112) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133264076869) (lf 1117009263874359380) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007725) (lf 7969876226739257507860) (lf 1007725) (lf 1007725))) (node (node (lf 1946361877) (lf 16643981323) (lf 1946361877) (lf 1946361877)) (node (lf 104465551409306) (lf 8412535047308448284716) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253801626) (lf 122058139721822) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 8191210142822503530532) (lf 3293463) (lf 3293463))) (node (node (lf 14832345237) (lf 94565113888792) (lf 14832345237) (lf 14832345237)) (node (lf 11953940565910847266820) (lf 8043735279319965663286) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1099008066820260036) (lf 7231862342004387381256) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342661) (lf 7674737355146901635140) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 7379562406379015110684) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 1117002666804592712) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 8781316788803793485836) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 136348502523944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 981890277923356712) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 9371972930014716657754) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310388959) (lf 7969732112650693017622) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 30238650343447) (lf 136348502523990) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114341567) (lf 126455380754476) (lf 17114341567) (lf 17114341567)) (node (lf 69825364451407) (lf 6051162634893771505672) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522845) (lf 792724800862027814) (lf 3522845) (lf 3522845))) (node (node (lf 12819095707) (lf 13422362648) (lf 12819095707) (lf 12819095707)) (node (lf 56629748359235) (lf 1026920777712959542) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941383) (lf 8191102041038283653128) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 936857581124190278) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 85771235328024) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 125354795368476) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 125358956118106) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 6125057704176870785044) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 981884780365135883) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 15435874344) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 134699302060040) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326211) (lf 8191210135125922136086) (lf 3326211) (lf 3326211))) (node (node (lf 48929945329673) (lf 139646433312779) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575609) (lf 8486484153190006341676) (lf 12953575609) (lf 12953575609)) (node (lf 1827033) (lf 7969660047360073564168) (lf 1827033) (lf 1827033)) (node (lf 3309867) (lf 7969930279830390702118) (lf 3309867) (lf 3309867))) (node (node (lf 6644097059) (lf 116554004594712) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453701) (lf 126456722931776) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 891813890416492552) (lf 66527500738633) (lf 66527500738633)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3309929) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 819740897712603164) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 119860189937736) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324327) (lf 891787499989942280) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 109960827576454) (lf 774704900767711243) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707709976289488437388) (lf 9150566931048665137180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102157552558725185994768402) (lf 1144030862041071700) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1693419988264484952) (lf 792714905257377812) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161191059) (lf 1144024265575612488) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 125351439925288) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 101166076616740) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 828755800930730020) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 5771690008) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 8412616117599299239990) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 6493947543058389352456) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 972886383511928902) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 774704903586414620) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1117002666804428872) (lf 1663051) (lf 1663051)) (node (lf 15973843152) (lf 6124985642184786214924) (lf 15973843152) (lf 15973843152))) (node (node (lf 6346382602072256233604) (lf 100059182333963) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215841098488869093392) (lf 864791188308672552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544200349672429731908) (lf 1035947767908483158) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007277) (lf 7969885233938512265236) (lf 2007277) (lf 2007277))) (node (node (lf 5704491029) (lf 116554004594699) (lf 5704491029) (lf 5704491029)) (node (lf 12953559213) (lf 105564659515436) (lf 12953559213) (lf 12953559213)) (node (lf 6241869909) (lf 1103496271069052996) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 882795693897973796) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 100061329932312) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 9150539923744552026166) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820014244) (lf 7969732104954111623176) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260743) (lf 7674755369545411149892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 10920940892388331929636) (lf 8043645193033766928412) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 119860995244116) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 7969732107153134878732) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 11543830572) (lf 1695889) (lf 1695889)) (node (lf 20669939732) (lf 13422362664) (lf 20669939732) (lf 20669939732)) (node (lf 52232775720983) (lf 9150621013826612281444) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204243271902) (lf 7305658333195195957270) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 84023517438318590189256710) (lf 1026940571136852058) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292319) (lf 954857684774584364) (lf 12819292319) (lf 12819292319)) (node (lf 105785658223678075989245982) (lf 7453115184498247565320) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211559) (lf 909828290939273254) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 1026930672914726936) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 1144014369366818870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846534) (lf 828755799051681800) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424597) (lf 1071965570348154950) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 109960223064088) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292772) (lf 139648446742556) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1513254010252492816) (lf 139652607492186) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147495) (lf 7305649324896429572116) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 12886007872) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 116554004594728) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 1103475376589717516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 891795196571336726) (lf 3547567) (lf 3547567))) (node (node (lf 1261056275853246472) (lf 819740897712504856) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953559217) (lf 8486529189186280128556) (lf 12953559217) (lf 12953559217)) (node (lf 1810641) (lf 6051207670890045292552) (lf 1810641) (lf 1810641)) (node (lf 3522861) (lf 891806191687614506) (lf 3522861) (lf 3522861))) (node (node (lf 15235063971) (lf 116555346771992) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 954868679890862144) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282196222757368004680) (lf 999900281473581064) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3211615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 954848888546983964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614601) (lf 136352864600136) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503516619794991923246) (lf 8191264170624869285896) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 221195) (lf 954848888546885643) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 9150620974244193681436) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 9150566961834990714964) (lf 14698569923) (lf 14698569923)) (node (lf 136905775325369) (lf 909828289731313684) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013756563) (lf 14630469643) (lf 12013756563) (lf 12013756563)) (node (lf 12685041819) (lf 1144040757645852712) (lf 12685041819) (lf 12685041819)) (node (lf 122610379350171) (lf 134702523826218) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178773) (lf 792723701350400036) (lf 3178773) (lf 3178773))) (node (node (lf 10478164980977407000588) (lf 136347495235608) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734143692867) (lf 116560447045686) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731139018789) (lf 7674539163777948139528) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 972888582535184458) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126456052375686) (lf 774704904928591900) (lf 126456052375686) (lf 126456052375686)) (node (lf 113263322349706) (lf 9150566955237920948296) (lf 113263322349706) (lf 113263322349706)) (node (lf 15839396016) (lf 7010429357724455305228) (lf 15839396016) (lf 15839396016))) (node (node (lf 774704907278172292) (lf 1138728) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953460881) (lf 100061329932328) (lf 12953460881) (lf 12953460881)) (node (lf 12544200349672429617172) (lf 1035953265466703958) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1941693) (lf 972858890352525332) (lf 1941693) (lf 1941693))) (node (node (lf 85771907383428) (lf 116555346771979) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356211759) (lf 8043681230626878980140) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853205) (lf 1103500669249847366) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 891802893152731172) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 900825483422728216) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276696404162) (lf 1035927976699150390) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731273252903) (lf 6494001586253917896712) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 936856481612562500) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 58826892337187) (lf 7822320292945868685340) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027448519) (lf 136353669906516) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 909804097522712588) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 1026915279751708683) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 1026930672914726952) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 1144040757645885542) (lf 65426780905495) (lf 65426780905495)) (node (lf 1148553160883421374) (lf 7969786155846221561878) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 819742003734659206) (lf 1035953267949748324) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019871287656606) (lf 954857686116761644) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 17114587343) (lf 6051198663690790535176) (lf 17114587343) (lf 17114587343)) (node (lf 3326247) (lf 101166210678822) (lf 3326247) (lf 3326247))) (node (node (lf 1581213) (lf 14227767320) (lf 1581213) (lf 1581213)) (node (lf 127007083520195) (lf 8412616123096857378880) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720617126) (lf 828759097586614280) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359063) (lf 999917871512141912) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40133852209157) (lf 9060401176) (lf 40133852209157) (lf 40133852209157)) (node (lf 95119232770189) (lf 8486457122796149047324) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448521) (lf 139653278580836) (lf 14027448521) (lf 14027448521)) (node (lf 8523800663) (lf 8191093040436098662420) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940553) (lf 1116998270033264704) (lf 14026940553) (lf 14026940553)) (node (lf 135801968320663) (lf 116555346772008) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691760790363645214744) (lf 1103492968776024076) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227913) (lf 828753601236353050) (lf 3227913) (lf 3227913))) (node (node (lf 10404368998033204142090) (lf 954848888546885656) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4765294659) (lf 1116987273641803820) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 828744803935240200) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 7969876242132420296752) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 126450683002904) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 9371900858127027437632) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 7453340364479616499720) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1035913683047612444) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 8486457146985404858440) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911055) (lf 936823496263729160) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269899) (lf 981870486713761803) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 864785690750451752) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 9150611997831264501844) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905573990584) (lf 101165002719252) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1677893651) (lf 15435874315) (lf 1677893651) (lf 1677893651)) (node (lf 104466222563498) (lf 100067101294636) (lf 104466222563498) (lf 104466222563498)) (node (lf 122610245001371) (lf 108864000188486) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 972878685588357156) (lf 3162391) (lf 3162391))) (node (node (lf 12684861595) (lf 954857684640038936) (lf 12684861595) (lf 12684861595)) (node (lf 55531042021381) (lf 12214681654) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134550210374361710628) (lf 6125057697579801018376) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178821) (lf 118759604682840) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 819740899860201500) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 9371972920119112007752) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7674512144379207122956) (lf 974899) (lf 974899))) (node (node (lf 385031) (lf 125351036780555) (lf 385031) (lf 385031)) (node (lf 417827) (lf 1144014369366392872) (lf 417827) (lf 417827)) (node (lf 119311307415701) (lf 136347495776342) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 6125057705276382412822) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954848892909928580) (lf 126452897726550) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956063) (lf 116559775957036) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832803997) (lf 134704670769240) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 828755801064947750) (lf 3375389) (lf 3375389))) (node (node (lf 1302679) (lf 1026926274868150296) (lf 1302679) (lf 1302679)) (node (lf 1026937276495052932) (lf 8412697182392592056374) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214755541699262988326) (lf 7305658325498614562824) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342667) (lf 7969903275824812474438) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 116557292929035) (lf 13221666949) (lf 13221666949)) (node (lf 11611234467) (lf 9150485866255372320796) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 15435874390) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7969669061156398088212) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 1116987274916986924) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091763) (lf 14227767336) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215052822) (lf 1103489669972656136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3252619) (lf 972878684648833046) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 126452897759334) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 21475369008) (lf 1026915279752052780) (lf 21475369008) (lf 21475369008)) (node (lf 14967087321) (lf 7231790284410349322248) (lf 14967087321) (lf 14967087321)) (node (lf 3522857) (lf 7969876236634862157862) (lf 3522857) (lf 3522857))) (node (node (lf 2617548835) (lf 15435874328) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 116561118134336) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498665) (lf 8191147077034557440008) (lf 57731273498665) (lf 57731273498665)) (lf 3277145))) (node (node (node (lf 79790579942186610048679940) (lf 126452897726488) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577741) (lf 981870486714236956) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399313) (lf 16643981418) (lf 14027399313) (lf 14027399313)) (node (lf 7986667575) (lf 7231871355800711905300) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 109960223178824) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 125351037157416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 1103512759985618956) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 882790196339834906) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 1035913683047514136) (lf 10537361555) (lf 10537361555)) (node (lf 5570617411) (lf 7822284278442500816950) (lf 5570617411) (lf 5570617411)) (node (lf 6913024035) (lf 7453160220494521352200) (lf 6913024035) (lf 6913024035)) (node (lf 3424565) (lf 882809992917844030) (lf 3424565) (lf 3424565))) (node (node (lf 6778298403) (lf 1026940568519524376) (lf 6778298403) (lf 6778298403)) (node (lf 44535120437257) (lf 8412697187890150195264) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 7674728314962298044424) (lf 1941613) (lf 1941613)) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (node (lf 6778363941) (lf 136347495776280) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852041) (lf 9372062987713613070400) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941677) (lf 7674737322161552801800) (lf 1941677) (lf 1941677))) (node (node (lf 79174032212100) (lf 139647037456408) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707655931444491223180) (lf 8412697168098940895260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933395) (lf 1035944469373567060) (lf 5704933395) (lf 5704933395)) (node (lf 17114783927) (lf 828759098391920660) (lf 17114783927) (lf 17114783927))) (node (node (lf 10134659219) (lf 109958276907019) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 1035947767908483112) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 101165137092630) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 7305658340891777351716) (lf 3326221) (lf 3326221))) (node (node (lf 14698111123) (lf 105557411561496) (lf 14698111123) (lf 14698111123)) (node (lf 15235326147) (lf 109963377180726) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 8781325793804024987656) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 972885284000301124) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 7379472334386467536924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972888033719779464) (lf 1026930672914841672) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960177) (lf 5534689831825006821388) (lf 16040960177) (lf 16040960177))) (node (node (lf 9887580933094851559428) (lf 94560953106443) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416605737) (lf 1026915279751708712) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133264076821) (lf 1144030862041235540) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007709) (lf 8191237155624174780436) (lf 1007709) (lf 1007709))) (node (node (lf 46731190542357) (lf 16644137080) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581245) (lf 819749697295401004) (lf 1581245) (lf 1581245)) (node (lf 990912328639266970) (lf 16443179112) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 7305793448880598712356) (lf 3326231) (lf 3326231))) (node (node (lf 12684861581) (lf 1116987273641295896) (lf 12684861581) (lf 12684861581)) (node (lf 117111478853827) (lf 8412670160794827784246) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099008066820260004) (lf 7305649318299359805448) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162439) (lf 7969885260326791331908) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 105563585773596) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214727) (lf 1144024264971468872) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 6124994649384040972300) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 136348770959400) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 1026926274868150312) (lf 1466531) (lf 1466531)) (node (lf 9003002017000365523092) (lf 1035947768177016922) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388927) (lf 828753600967917590) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47830836387863) (lf 136348770959446) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691372703) (lf 11543593004) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364418639) (lf 6272523563778688778248) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 855785095410728998) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 954873077803057176) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 9150611981338590085174) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 747672311913824264) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277139) (lf 8191327255104513048646) (lf 3277139) (lf 3277139)))) (node (node (node (lf 319495) (lf 9060024344) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 126454307012636) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 126458467762266) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007253) (lf 6493992585651732906004) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 1026920777309929483) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 868392) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 1103463281961631756) (lf 66526426882121) (lf 66526426882121)) (node (lf 3416479) (lf 855766399552307222) (lf 3416479) (lf 3416479))) (node (node (lf 1261056275853262868) (lf 1144050654123114616) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953575601) (lf 981879283881033772) (lf 12953575601) (lf 12953575601)) (node (lf 1827025) (lf 8191020976244990836744) (lf 1827025) (lf 1827025)) (node (lf 3375405) (lf 972868785957175334) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 981901273039798296) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 12885770304) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738601) (lf 909828288926007304) (lf 66527500738601) (lf 66527500738601)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3342697) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 864776894657396764) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125765) (lf 125357748158536) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076833871) (lf 8781541966586139164680) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 109960827576452) (lf 900805696441352220) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719403) (lf 1026906484061798428) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8412697198885266473044) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 855785094202769428) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 1117018059967332392) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961242) (lf 134702523793446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260687) (lf 7231889378995314442276) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 125351036780568) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 8486403093894271664182) (lf 14161633475) (lf 14161633475)) (node (lf 59930162520101) (lf 7010456377123196321800) (lf 59930162520101) (lf 59930162520101)) (node (lf 3350935) (lf 999907981276201030) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 100066766635142) (lf 8043555121041219354652) (lf 100066766635142) (lf 100066766635142)) (node (lf 12175256455500754599946) (lf 1144024264971305032) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973843120) (lf 6272559594774731063308) (lf 15973843120) (lf 15973843120))) (node (node (lf 702640716170477700) (lf 109960223064104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11215908654132681310224) (lf 900819985864507432) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544200349672429731860) (lf 119853881704534) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007261) (lf 8191246162823429537812) (lf 2007261) (lf 2007261))) (node (node (lf 83418980732527781374738436) (lf 981901273039798283) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559197) (lf 8412580083304722071596) (lf 12953559197) (lf 12953559197)) (node (lf 6241869853) (lf 1103500669115629636) (lf 6241869853) (lf 6241869853)) (node (lf 3522841) (lf 8781532974780047196196) (lf 3522841) (lf 3522841))) (node (node (lf 2080595991) (lf 981884780365135896) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 9371900852629469298742) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 8191093033839028895752) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 909834883848290372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 10920940888539839889416) (lf 8412580074508629049372) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731143) (lf 125358553464916) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 828753600296828940) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 11543085067) (lf 1302667) (lf 1302667)) (node (lf 169328146415636) (lf 954873077803057192) (lf 169328146415636) (lf 169328146415636)) (node (lf 48934106488855) (lf 9371981942711529554020) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204243271870) (lf 7674593214670058078230) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 84023517546408279848181766) (lf 119853881704459) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 17114325175) (lf 8043735273822407524396) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 7674476113383164837896) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 936849888703545382) (lf 3227943) (lf 3227943))) (node (node (lf 1302685) (lf 109958276907032) (lf 1302685) (lf 1302685)) (node (lf 98531217821732469624815622) (lf 109964048269376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720846502) (lf 7305676339897124077576) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473749) (lf 936859780147445834) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 1105944) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 954848888681562140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 184723389923344) (lf 126459138850916) (lf 184723389923344) (lf 184723389923344)) (node (lf 8121147479) (lf 7453223277486374420500) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 12885426187) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 981901273039798312) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 134702523580428) (lf 48933972287513) (lf 48933972287513)) (node (lf 3383707) (lf 936831192845123606) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 864776894657298456) (lf 1269787) (lf 1269787)) (node (lf 12953526449) (lf 1026915280154820652) (lf 12953526449) (lf 12953526449)) (node (lf 1777873) (lf 6124994647185017716744) (lf 1777873) (lf 1777873)) (node (lf 3178801) (lf 909820590197129258) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 1117009263874179096) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 8412670166292385923136) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 101164197412872) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244383)))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 85767678656540) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125705) (lf 139651399532616) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503584176538181550126) (lf 909801898499457032) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 352267) (lf 954848892238331932) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 1116978477548781596) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 9371927890719907987540) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437720) (lf 936849887495585812) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161240211) (lf 14630871130) (lf 14161240211) (lf 14161240211)) (node (lf 12819259563) (lf 139646433312808) (lf 12819259563) (lf 12819259563)) (node (lf 121510733373595) (lf 134702926594110) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 882806693040783396) (lf 3195157) (lf 3195157))) (node (node (lf 1279072873654419468) (lf 139646432772120) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 55530236715075) (lf 12214517814) (lf 55530236715075) (lf 55530236715075)) (node (lf 59930162274341) (lf 7969687068957837836296) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522881) (lf 111063023288394) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 7084369465202851627036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119860593516682) (lf 8486529204579442917448) (lf 119860593516682) (lf 119860593516682)) (node (lf 1007735) (lf 7231790286609372577804) (lf 1007735) (lf 1007735))) (node (node (lf 253969) (lf 116557292929064) (lf 253969) (lf 253969)) (node (lf 105564995944592) (lf 981884780365135912) (lf 105564995944592) (lf 105564995944592)) (node (lf 119311307530389) (lf 125351439925334) (lf 119311307530389) (lf 119311307530389)) (node (lf 1810621) (lf 999880488116797460) (lf 1810621) (lf 1810621))) (node (node (lf 954848892909928580) (lf 119855827861590) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356211743) (lf 8412616112101741101100) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853149) (lf 134703462809670) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 7969903257133114802212) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 954868679756480536) (lf 6375596055) (lf 6375596055)) (node (lf 954873085387358340) (lf 100062672371766) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029808136231) (lf 828753600028393480) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 8191327254005001420868) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 900805693153017884) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966989007) (lf 139652204838996) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 6051207677487115059220) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 1026915282369413164) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 1035937872303685672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 1144050653250650218) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 855785094336987158) (lf 3187075) (lf 3187075))) (node (node (lf 86871553228934) (lf 125351439925259) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 9150539918246993887276) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 6124985639985762959368) (lf 17114587295) (lf 17114587295)) (node (lf 3375401) (lf 1071957877524906022) (lf 3375401) (lf 3375401))) (node (node (lf 1581201) (lf 704536) (lf 1581201) (lf 1581201)) (node (lf 127007486189767) (lf 8486403099391829803072) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 7305703361494888349704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215))) (node (node (node (lf 22541666230281) (lf 5771558923) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 954848890023739420) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712335) (lf 15435907174) (lf 1712335) (lf 1712335)) (node (lf 8523800631) (lf 738671709728833556) (lf 8523800631) (lf 8523800631))) (node (node (lf 1450129) (lf 13422878792) (lf 1450129) (lf 1450129)) (node (lf 7010591510958326464662) (lf 1117009263874179112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103972048106303450790821912) (lf 1103496267310956556) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260681) (lf 972878684917268506) (lf 3260681) (lf 3260681))) (node (node (lf 10404368998033136959498) (lf 85767678558232) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033730115) (lf 1144008871808679980) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 7010438362724686807048) (lf 6778806339) (lf 6778806339)) (node (lf 3326257) (lf 7674737344151785357360) (lf 3326257) (lf 3326257))) (node (node (lf 15235113123) (lf 7114244120) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 981890277923536960) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609002) (lf 8191210127429340741640) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 85769020833820) (lf 56627600613411) (lf 56627600613411)) (node (lf 119311039013001) (lf 954873079279550536) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114718415) (lf 8191327221019652587528) (lf 17114718415) (lf 17114718415))) (node (node (lf 1400971) (lf 1026906483658555403) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 900814488306286632) (lf 7449468967) (lf 7449468967)) (node (lf 51132995625029) (lf 9371972926716181774420) (lf 51132995625029) (lf 51132995625029)) (node (lf 1040507) (lf 1071957876316946452) (lf 1040507) (lf 1040507))) (node (node (lf 1946329107) (lf 868363) (lf 1946329107) (lf 1946329107)) (node (lf 104466222563482) (lf 7822239236948668891180) (lf 104466222563482) (lf 104466222563482)) (node (lf 120410684874907) (lf 134704134553680) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 101166076461092) (lf 3211543) (lf 3211543))) (node (node (lf 14832345243) (lf 94563771711512) (lf 14832345243) (lf 14832345243)) (node (lf 11953868501719538221060) (lf 136351656640566) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13134568224772871192612) (lf 6272631650169745866760) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3195205) (lf 1071975470918910040) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 8412535038512355262492) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 1035937872572366920) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 7969660049559096819724) (lf 1007715) (lf 1007715))) (node (node (lf 385055) (lf 125353654517800) (lf 385055) (lf 385055)) (node (lf 417811) (lf 900825483422728232) (lf 417811) (lf 417811)) (node (lf 121510330671253) (lf 1144050653250650198) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902529118) (lf 828752501456273430) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 116558702747780) (lf 126453166162006) (lf 116558702747780) (lf 116558702747780)) (node (lf 11732696719620923834398) (lf 11543429164) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 828759099599880230) (lf 3391773) (lf 3391773))) (node (node (lf 1564831) (lf 1035933474257109016) (lf 1564831) (lf 1564831)) (node (lf 1026937276696404100) (lf 8486484158687564480566) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407143526599) (lf 7453232278088559411208) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 909835983359918150) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221798021) (lf 9060401163) (lf 13221798021) (lf 13221798021)) (node (lf 94569476931722) (lf 116558702215196) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714443) (lf 868438) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 675621314945531924) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 900819990092513334) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 704552) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 1103490769484300296) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 999900282413105174) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 126453166194790) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691421873) (lf 94565114232876) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967087313) (lf 7305577260705321746440) (lf 14967087313) (lf 14967087313)) (node (lf 3162411) (lf 7674737338654227218470) (lf 3162411) (lf 3162411))) (node (node (lf 2885984291) (lf 868376) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 12885606464) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755017) (lf 792708308187611144) (lf 66527500755017) (lf 66527500755017)) (lf 3342681))) (node (node (node (lf 79791760533807327459983364) (lf 126453166161944) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 1026906483659030556) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712273) (lf 17046683754) (lf 1712273) (lf 1712273)) (node (lf 17114800375) (lf 7674593213570546450452) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 109960491614280) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 126450683002920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 1103472078591655956) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 7674737332057157451802) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 85769020735512) (lf 120407060603027) (lf 120407060603027)) (node (lf 97322144410151951708749891) (lf 8043645207327418089526) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181459523) (lf 7674521149379438624776) (lf 7181459523) (lf 7181459523)) (node (lf 3473717) (lf 891817192172601406) (lf 3473717) (lf 3473717))) (node (node (lf 3020234789) (lf 119853881704472) (lf 3020234789) (lf 3020234789)) (node (lf 57730333745221) (lf 8486484164185122619456) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742821) (lf 7969876220142187741192) (lf 7315742821) (lf 7315742821)) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p32793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea43dac8410f6944ee04f80d88e13018c0628709107e1bc40408005043544e615980d8a18b0314862814c8877028421d513787fa11aa89ac1b1012a44d2857c2d5215d44d608282d521b510de2298436a26700e40544711818a1c443f888210c2d1b7607184470db944c621f806306f60fc41e6512f81c611342da86dc8e1b1c34062512d8142117c21b470d8e1a1bd404047138e260312895c6bd068144a637a87c28dbb092c1fb80630db9449e38480c4a24b1024238421b8436089a414c8471052192a891c381097a0eda890c05b0269447e031823b007a01f23b9c6f50ee54476031803f080601fa866c6bd0c2d42be03190cd0fe21d4c112800f000a42ba866c0630df21c94866474b8e9608a23c5c81f0f1542ce00a80c521661b623b2c7f10ec9446e083911882b301b40ac511980da072c0ab511380da041c88947a1905e1e8288bc1e9051144560369113837a055a3d8c78f0f61444602b8275221f07a4108470b8e16031285ac0c5216a05c2886c36f061d3ffe06284711ffe1c22885d0f506b944260f390bca20f1a2c185510380c6037488151058d160c3a881c0a500fe440637a8700a1ff04140a550fd861e0bea84cc06f2131095e04b8256a1f70a9c1ae503780d6013c81b50f986de0be287bc7c50f1e1c1a1ecc07108aa0e041ec47058eca1fc438250d1813603b413d90d0a1eb20d43ca4a77a1ea04940958a76a1eb27b4096897ea1e71fc437050f18d1e43be3558833108e21123adc8250eb543b6035804f211d43ae036810702b143a624284f10a5a4222375c6eb0fa1439e335868e8fc7211c3f150e58e421d8a41ac8371069438e38880c48f97211c3e546e78dce1aaa870c57321bf17647f7509b81d6426a38bc71710821bca86ec45901b1428e03681c921451d7e41f875e8e9f20bc3a746f5905e1bd20adc06d02b53fc6033823f1fe1436e03280c5218a054286cc0a1086d435e1658771a0fe1a3a058c09b01611d863b087710559435602780889fe300ec03e46ff90821bfa3b7c76f05591bbe32586ab1fe2209a361c6ef0d85434602b80aca1871d3485fc8410ec11d2e861874e8dc7019c86846d78e961d4c36b86e30de21ebc85f47ab8e1a031236ec0c50e121c3436b86dd0de21eac85fd0bf0101434e41787aaa1a3078411350cf86f6134c1e950cd80fa000c0a550cb81f218c23b8c8410ee143260278086a18f028422980d8a18343040624721905e1c82862c721218720bc38650c18e1e40840a547758dc61dd285fc0070799426e04d81a121351c7641f871ca13b01f4062909d0de142f603782e3045d1cde40f8736a177026c05750aba1561d2a85cc1af029542de41f874a8e67210439947a7907e1e9a85ac7332167210438550b181960ada3a8c0e9010d1c8e391881f0ea142be0a5807d215b1c74855c83f0de142a64208716a02f028480b50a78dc61d4a852c8551027211c40950a385ca055210dc753018a1b8c38842138426007410d50a183c2089284fc2ab0edf03143b7909d907e1c2284dc055015942660f3822ea12f12f409d50958cd61b047f2868ca12701c41c083dca123007c7fcc033042121460298ff88ddf2144377884390861aaa847c0f1010d4236230855a9fcf19ac7f347898c361b3a376c6ed0f11422e0f881f30cc11a5e33185010d2d422625790878fa21a44375c6eb1075421633685df0d19420e335906ea1030b3483fc8330ef7211c3bd507d90661a42374c8350dd21e541ac507b8f7e11b283cc6830cc60c0c34c50778cf20f1c26b50758d06198c181869a83d707ac01a507383d2015c10a50718cee1b0a3c2c8530f0941be34f86c28efb1df41ad86e90f2941b642888530ef141ae166901b8d56406c3be506982920b62833c2bb04420b5a415c82b0c951f3641b87cc8fc31f84429873ca0cb19fc36750638292059a830c78102da1cb6375872ca0bf01ec2748d80a0bb1f2482dc8530fc1416607b82b6a0af198c34b47d590a61f5282ac31f06420b1c12f504da09a1982829c74120a320dc3be504f856a0362826c02f0062162a825c1f704bd412633285a50d661302823c67706720b5a822c4830959410e00d8031076d410602e83bea07f0c8c81ec09f03d2097a81dc345063d40e6035903781e6021a81ac10b026940ce050845b071210ea818cadd18aa179c627502fa05e38641f78e08a05f409c70e83f31c0d40b609a802f042d40ae1948322a0530cb435c5027880a0fb4706502580e20f62044c06b01e20222811c7ad2043207c391501f81a2035401a501d8d561fec80dc837109107ae0f581ed0cc14066038845b07b1405e22e843aa02b01c434b868107c1404e316901188ca0362807c43f08dd4036078900b80d6021a804c0f1200f01ac20e80888d3b140c34e50058cc61a72801c06b01e6022a800c46b0f4e3ffe41f87be9ffb15b435c443381420e0c2194ffb88aa01c4206838107b53fe603580f508360222219c45308653fde22a841507b13fd63558359108a211c3c946e790921ba43be88450dce20cc7ec4ff38d561f847f8c85310853fbe347859b1fdb20cc3fcc8470ff13fae2e482369fd311cc23d80d89fcf1a3c3608fe590623f8e42988509fc319bc27586909fbf045c0c44fdd8ce21a427edc491092600d27ecc6911faf18f4165423783de08da126c2210499) (ReplayFast.packedGroup 6 0xfd47ba51eb8a6606248f4c01b2175479e08781588a37146c7ef51e581c2011405451e380b202c220fc41f0119478631386b8a3bf13340a842e18826056417091968b8b00c4085810d07c216fe2df85c50cc1476e07b91daa3bb1ad431642eb8a7a1ae2170c2e105d60e361c6838b0cc142d604b8299216942ae8558226a1ff0b5487f87230449476e02a9136a3b3069c8d951d786da1ae28eac27d0161474e80681bd0036055a8e8c61f0d99473e07b8367056d47368558224a3971bc422187b2a39301b40e480d8a38f00bc09a51c586d21ae28e1c03907fa01fc8e0d101014d46fe203807f237b1bec8ddc7c508e146e60e5815ca147428c00d900aa3570d5419591aaa2c701b48b1462b8c561ae28dbc5730b3d46d614d87aaa36718ac7fe51b180aa42ea8d2c0ed00ae46928d7c1bf03b146b61aa91ab85820c8a8d4c1cd22a5469e02680f3234b09ec05851a3839a40428d0c3750795467e02f83b685e7055c018902485df0bcc1778660a33b11841f0519b88c20f7a8ccc38108c24092891c05d2245465e22a9024a32b0b2c3bd879306b1464e0a68281a0421b7a13fc28104fe1ae28c8c3812049463e1c083b6a31b1ecc38986f10f6202048c5c0070795462633186b88be3089c3a687550f3e1ec440783a3079e138c2f8518789a605428c2c4a9025d1c6e38d86dea3070e041f0518186ea42ca8bfc025042145f6365855aa2f7015c85d51798dea02028bbc46307020f6a8bac6e50ef145ce028900aa2e30dd41e6515586ca0c1289bc1a1217544d602690ba850f11e431a4283850e1ad414151338d960d52897d01d0b3d449e07580b0a20716d41e850cf8392056a866c05701de42ea864c6ab0f2e0d6a84ac1a703521ae21c3c387070a1982838c1b30f6540b602b902c815f015c057502d850202c2813c44508d9405616582d70ec31e143bc4259851e098c0ef876104b13f9e027900a90a7041c0ab42ff80aa068405742f785ee196417f484f88a2433210dc06704351d2e033874a8d871a7c36146dd81321b72426c291225d1b5e03486d69097039489b4849853a44d2423c449219d2116049910290831a7c7f3483f8cc6405241bc05b205920be03891549057024c89948278d3e4252412c69f20e1208e20390268d3b198c34e408180c6020203ec06300f9020e031808280ff018c03f408580c602122fdc6a10bf517e635085f88bef1a842fb45f58d4217d2289c6a30a2505c604a8170844b019c11240a9812602a2055c0930155096604b825882e702540b94177812a05da1e7c069079d0f3603483cc814b024c0524431813210c21e5c06907950f4e03483d287a301a41e84175812a05d2115c0670455089e03382268453019c114415180ca05420a6c0650299053e032814e829701940a5442f813210ba053c093014d096e04b825a8d7f1a7c35f45118d461442287c6a30a1d1b0634f86c0904301b4864481f906e20aa403c837100d1f6641b87d88f0f20dc3c3472b906e1caa3fdc8370ff5202e42388268ed3211c3b4473f908e1cfa36dc82f0db51fd6417880a8e8f20bc3a34719905e1c623d9c83f224d1e6641f87b28f2f1e643cb47838f321e0a3b6c7990ed91d763cc875c8e8b1e643a2472f8f321cba3f4c7f50fd11f463fa87d08e871fd43a14817904a205a404c82510111ff641287fc8dcb214c372437f90a60dfa408c8531021200e42988028f1f1e3c411480f8f1e203a3f9c78f0fe51f7e3c787de8f8b1e3c3e247a58f1e1e923f8c7f1104120363f8880c8e931fc43a4448d903e12323eec81f0fb91b6642086d88f3f21043cf46ab909e1aaa416c84d0d55209e42286aa8f8f212c355479b90921aaa325c82d0c951b96413864a891b1f1c246437f8f360dfa00ac6e500291b8637080148dbf1b7c00a46db8db6005236cc6d90029428603390a0a173041403290b8a2df1a0434b504b813e412a81ac05b20693fde0388ff6816b026c05a45a78cca169a7f5c06f1fd508be037822e886b028421a4439814210e2119c06f046508c60378230846b01bc11a425f813e097a261c66709850f6e03883da82bb01b40ae408d80d60232056c09b015902ce04d80b282af01b40ab45a58cca16922d6c6650b5916a633285a88b5719942d544c98cce1322262c6670989130633384c0898f199c263408b80d6022a34cc6630d311a6e331869a9fbf02747ef4189813a06221eec07107b90f7e03883dea2db1a0482b501987124062801c051200540260299008846f01bc11b514b80da452a6b0cd61031a35323b5c8250ed53fc60718ff0a2d706f40ad508f80da06f4847516984720ab287fc1b100ce0b5487f40af813603ac05743e180e20f82879c1c10ab51e363f8878c8f7b1e3c3de4731907e1cc23a9c01521e61d4a8b3c09d038e454a8b2c2031fdd055603781bd05ce05528b1c1bd01b145860f38214a2bf032c066855aa2bb19dc377470f80d6014404540c58e1e03123a8c04d00d61d428adc051201945661b78304a2af014481c515581f6115406c515381f6454622b80d8a29f134c62c4087804a0074043508f82aa006c847408f80a6023a8a6c0d90052055a8a5c04d0ea11c6e40f871aa29303e431a514781ee03628a2c7a70de1450e3cc879706b9450639987a8886f028421b474b8e960312850c297214144fe07d913aa27b)) (q (ReplayFast.packedGroup 6 0x35ea9bdc07100d6178c1e38e0ca6f318142d253618f3e1bca978c60325e122de9b088b6a6ef0fc41f78e22a6eb085c9b9c6090d714dc609584b4a23f1a0c82b4223a23e1bc411187b2a32b0aec8ca536fa2ea0b2a9b6c2390476376a9b5d2d705954da61998300a6cf08fc0b28e66a6cb35cc0b08d58a6c701bc036806b26c635bc0b28e58a6c701bc035816302c2355a9b0c933044223829aac79f073d21ae433935510d5238e49e88e3044222e2391c22b0e4605429afc023002e04ea9aec15f1db53b7e6f68edf02be3a6a9adc12b12554d661ac88598f2e21626efc2391bbd4d5e3bd82cc9ddf0fdc7775355844221f29a9c07100de0fdc1218f5e912709046d0486191262182469c1ff0406234a9a8c5370d713a367468d59048639e29a7c87d10da0f1c43a48ab90ce22e40a488aaa69b08fc11d8f10a69701c4037861b0ba94d26038806f268f16042e952c18d624b029a2d00b2687007411753418522086a36bc6d7044d4cfe12f933d85824cee194831ea673070c0ab533786ea0f9c1e5533583ba4cce14f8226a66314f4260532f88d645e68bc87c287b7118c1ed532d819a1b2c311532b870610ea994c101031a05ca993c6870d9d4c96845822ea64714340bb512b83720a848954705851e1c12990c1af020a054298fc065036e438a056c0eb033602b298ec3910cc14c6e28e9032a63306d40a85317a42a1a4a98ac45f26270e4421a53118f8e205c2fa530f82ae0c02931c32724c521c6438897b025629ca438c125025a27a2430c861025a21c2449c1250256224a8a6c06d22994c3641987f90b314c2e2ba857918dd1f863f08192a61319fc82b5307864e1ae2982c61b0d0a1b32981c66d0d1949361cd924d09621914324859f25ae0b32926c7cf0fa61ff43c1924ca60315d42cc52cb8c7618f496552ff8d0e0d2436852fd837e44ea97dc66b0d19128e32284a30b3d0ec62c085a487530ea41d88034a5f30ce41ad52f79b6e3d241f58f4aa5eb3cf47a685f31ead42ae8558080a5e714c409392cc8f131a143c452f184021682977c67f0d314bb63408698a5d700ac11752e98fa212b2973c09b0052006404e92e5827606aa962c53325894b8e09592e1859a1e0c41e8690922f14bc48b52df8136006404f802b042e0a2a96ec4fd09814b6e3388feea5b3166c96bc7fd0efd4afe196809b013e0ac495f52d58576049416652d385760b32968c1ff040e22fa967c5750b354b16050809d0aa21492490c6011241225e24284ae90e7028404e8535258921964328125025a21ca432c8650256225a834c67d20d14b3624184e5095d4b2e25792c9859a4b1e3c187d2a58b123c29352c3819e00a40ae52c1a3da0a2a95fc60705114af63e387fd0b314aee14592b9803200ac10b5101807201fc880882aa56f1bac25752b5890a489e913879aa47f48fc25652b383de08c2958c4030492165456a41f583ea07dc33052af8cc207dc19152ad812e0a3c87152ab83ce08c2954c0f706de0ada953c5b707a14a9604c84490f654a8e1258f54a5430a740dc87aaa53f03b413980b0a53b19cc360529b81ee4a660df80d8a52f03dc94ac1c101b14a4e74b83fd1d214a4623183dea51f394c0208e9ca51b0d6c3c987950ef620d47ec528b9fda1a3a944c5750b3d4a1e89d80d9013a0c8a942d0ef1fb94a0e71f81631c4d4a06182869aa4ff03e40758e3c84b317cc12c470584ca1c1293ec05b02751c16052870504ad49ee0d7810502e1461602491848e2f1004254871700fd49e607f81051c511c5e38b812ea4ef181c05850c580ca431293ac05f006949ce0ef826704ad49c62c3926f8d121982936c44f0b620f32928c45b24a149ae2fb833304a60c72934c3192355499e13e80ed016149968288794a4c70d0c309c2c1063915162a286130d7d49862b9859aa4bf132c257480390061fda92ec5390d71496e29c84c0a4b31a0c34c4139827e006c09c52578cb6169292ac54f0869494e27f923ca4a30e241ed524f8ff62052926c2cf0c8e167a925c6050c69492630286b8a48f198c1dfc3310c0e1ae21dac3b5003e0efa922d057248719542d3524185761e0c165523f8fa220b291ec535091e130a91dc5ff2409144e2a18512a47307e41655237875a1322809c0f70ae2070480942d985760ce416c45f98f8e205c2fc52358cb6169c2d2805f070a0eda3b3c8110ecd48ce32482cca113138c844523186660c7a917c537245148b63a1882ca4570e4c26052298302148a824c3ad20911f9604a809923f612143f292278f9a12ba912c66b0d21488e3cf87c0a43f487c16652218b0a160c01a521f8c7a1a4290ec48f0a41486e19486b8a433485c36951fb8a5a47ea90bc61f2425485687a835aa427074c0e780d8a42304b40ca520f8eda09ba906c4e32401482e35586370d214826877868ca40f0ac431852058132025c8fe5203906a2052900d0ef0d2147fe364831ea3fb15d42fc51fb890a14428fcc0670f5e434c85387ab0016089a8fbc09b01d6036277cc01b04213b961c0840f20493aee02c90ba9d733ae40d78ee49d733aec75c81b71df13aee0da81b103723aea772c1b303623b928fac3cd228a02028f9c1bb03a6146a8f8c1c122a303e48a851ef80ca134c423902302a147b633282169eeb00fc071824b080602027b9cf751ef210047b94f7587d6) (q (ReplayFast.packedGroup 6 0x39411f93b89ddb01c4037840926a63d7c7bb8fa10522038c9dc4ee980e201b47744e0b8abe01c47d4856f22fd34de7768d371c153bb61f180711dda15bc9c5917fa7920ff42018fc49ddb0f8c03893c69c1701c408d83e3004e005c7768eb71f5246cc1db83b90ada130c32d85a704f2382a776c56b06de034c06481d90d720cc49544d3787c601c49d58d37080634aa774cee908123bb2705c01722fd35ee26688748abf01c403584bf1bca4dec2af485f8d760d522afc07100d64f34704856f00da35ec2af80ff10be37ce0ea830e90bf01bc038806b1b7a01b46bd80d3019215940ec8e0b06de0d942b781b71bae37cc703829101ce0b54221885f21b54f36035807100da35ec0b08874a6f701ac03893cd1c0e4dec4118e08a7af48f41db53d58082063409753d3804e005c29c83b6a6f701ac03893cd1c0e01b46bd8de519be21bc0a481470ad61594705855f27a21ae4303844300de01c40358dbd27a64dec148829f1bae189c707537ba7ae01bc038806b1b7a018401287ab0e9e4dec9ea53d780e201ac012809727ab097c6e753d3819201c4035801701c202c46a5537b83c20a5c850937b0455157e1f18027002e13fc1db855ea7a30dac18753cfa0ae195c26153cd80d601c40368d7b0ace15bc70584cd1c114ec632d84c6917318a42e8455f80e201ac2af93b11bf1157e7758e0307ca387225fc8b9097e157c9cec07100d64e746fc856f2763381c1fd8e0ca73b01ac9ce856f1dd6380a9cec56f07d20f949d84eeb87de4e7245cceeb08060ff445c855f00e215bc7e253cb84d202a2775c8b9097e01c477593c99f4a10247d553c18c0a0ec29d0c8390d252516269887491730fdc1f883eb097e157c2b78fb4897f157c25f83e3004e005c9d083b7097a22e41f883f70ade3aca45cc06b07c6009c00b83b7097a01b46a98d6909a613fc4a285eb11714ea63cb8358a74301c40358eeb2752357e75593a11abd4ede0cd90baa7534ea42af53b5865606229d6c78305a14e46292850d126d3bae2b7855e9d13356c74983f11d2d157e2af83e3004e008c00b853b0a720edc775813d1d113dce33786909dd7008c00b813d00e201ac7758d5f08023a82775c3f507ce3572744c07100d6359475683eb1d49157e25f855f0a7e15c22afc3e3275a157c1f583f707ea4f047dc8eb527164edc7fe455fa75a01c4037855f1ec2102c7b1455fa75a01c4036855f1a6b3bac2058eec8abf157c9d683e300e234d474493911ee534d69d6823f097e4ed469a5081a1021a3a69ac3e300e23ab469a93b70d724f1e9c58fa8a77f038c11f82910f664314378800300f94ed626688b8a75b12fc038806b275a38240368d8109a601bc6e1855f1bb6388412088b8a75b4eb49db83e3276a4e2c1f193b527561ae29dac07100d64ed49ddc3f307fe37e29d6c07100d64eb284bc36b0d71157e038806b0abe425c9d6cd5f1aca0fcc6b450978abe425c1fb83f51d69425e0388ead08163ac22afd3b70abd3ede7db83f507e23e627dbcf8d080e3e2a2afc55f097d18ae038806b277a40bc31583ed1c393ea67d48fa708163eaa7d4c40108063f222afc3e300e2157c9d593ad1d5e34d42008d2a9d5f0fac1fb83f51f71157e29f855e8c5701c4035902f1c41157e3158570897f0f8c7578fa9212e4eec1f883eb07ea4efc25f8fb70abe3ec29dfceaf1f52425c9dd93b7277d4f160f0821aa7870a5c93953bf87c60fac1fa93bf27834eac69753bf87ea0fdc1f583e30d724e2c7dc53bd87ea0fdc1f88fd0a7773ea484b80711d6e3ea484b856727751b8e14b86e2a77701c47e3840b1f954ee60da90aea12f3ea475783e300e201ac84b93bb1c12381c1fc93b91bf14eee03583e3277638641f293b91bfd4eee03583e307da0f9c6fe93b9897e4e469c893b78046005c0d18134a12f3ea42b39096a76b01c403593b39c1a0f9c70153ad80e201ac6718cdf07ce33729a0c23926814eae01380170cce19941dd44bf804e005c25f83b6a12f01ac0388e0b1c3e0fcc7114fa99d5e01c40358fa9212e158c7058e2307d24ea470050979d5e3ea49d593ad27660f940118017212e01ac70153b39d5e3ea49d593ad276301ac70e53af83020b0418f53ad80d60fbc1f493a91bf94eae7d48eaf00e201ac70393ab07f64ea46fc48978a5a225a9d5cfa900d601c47064fa980e23ea41fe83eb0ade15947e14fa99f523aba9d4c4bd26bd3ea60118017212e01c49d483f10aca3ea29d4c56f0aca3eca9d3c63d05994e96419877b25a53ade75b840708123f2275bcfc108163f12757c07100d63adc6af8eaf1d564e862048eb09d5f3adc03580711abe3abc758840b0ac63ab275bd3a107e20fdc1fa8eb51d66158c75b53a180d6359c03593a083cb07940f186e4a747133c43a53a18aca159c6b283ed1ac54e7e3bf875b049d4e761f48dfca73715d42ff859aa73316042d34ddf9bbe371a9cbc5730b314e5614e90ae8bab1dec16845d18baa19542e85393a726102c1fa8f90a7273e341fb8f9ca723009c00b924907714e3e324863d09ad49263329248a71b19ac35f538b804e005c30283b8a6971a149a5513da27a10ba9c4c0d5004e10d29c3c37b085d4e1641993838ef60b2a2d0c2070c0616829c0c7f90fad4dfe038806b1bca0fbc6f751f5802600148fa537d80e201b40358d8507de) (ReplayFast.packedGroup 6 0x45962f39164a81b120ca06541b803e085aa0cc6d1282f193435c541588be18c2844c4832111504e1e385b8a82315e430685faa81f140c2b8540d825a4222a05c5230ca2486a844c66f211150263c182cca74b4e947ee5215a42a3f72a03c6ab0bf21e0c32382cca80b414416654038576207c40a5401837607629ffc1bb01b14ff63cd905125a54fee405883321cd17e635085f8a407480c98153f98cd63fba829d05305a1223e030888ea7ef12d49fad2c705a14fce03088faa7e319fc36853ef830a03629f5c6a10bfe4faa9f6d233095d4fae2ba85f8a7d31a7c9f3c66b240143be8778692a7cb19bc90053e3860e34829f0c0e5265d42d60d890b48ddf176437752c18d5a4b029efc0f101191c1606f8704a543019c95051ef836e47ba9eec299068143fe14e90fe8b8b118c2e2504b8cba412a7dec4691f794f560dd8e12a79704049ea4fa980864f2a775c3f71dd53abe7578fa8a64706cc99151df836e477a93bc0ef24ed4a9e22792a6a7b7038405351eb8a7647aa289c4890a25470e07091c2a7730a6412b484780d2211a422c03910894b7629c92dca67314dc9dc4f798a6a3de27afc43f1ebd34de0e38d36a51317fc9445133821e4ce2412c339104907360e691328fcb14b43f251d581de4752415c0dd105540ee193903a8a37071c28d520584ee4f62446c093012e22844469205113d02ce30393d927b6033405980b12756007c21c53db8c0e4f6486c84352756007c05a53d9a7224f2405853d3a1b210d424793cd8706131a914d0d9086a0e3c91453c9803a097a9e3c6b30d9a1b4c32b831b0a454ef62db86d6a773060429253ab8d6a1acc9d1c181273b148c32f8322a7271acc9bb5391819a4e2e12f803308694dfe2308ee4a6fb196418e537b840e09ba375c6eb1fc14dde27e8570a41f20d43474f7983023de2467c605119e2462902d205040e483c40d48cf8c0e17f40498097119e081c48f826f0ece48129aec2c105f14b3609592cca6b7080c45353538cae415a9a7c48f24b50d261a49326a6831774100860324c14cce3fc8758a61b00bc00d8216a0970c7c1928329209547d60f38232a39719742e9513586de382a1e7c375079d40be07780b28daf47d436b4ff180b604f27eac52d0a62298a7e5c53909853f1e7e3852d13b13f1e4f3852f12e93f0e34483dc9f7b0fc48bf4fb78d1216042e64eb79d6e40ba7d1c32304e240fa411ceb71c3a208c7104eb7a77a3ada7d0c39b15993e3e0ee829d044903a607491349f1b14cc7bcc48f0a453dde2c480349ebf0ddc2174eff86aa0c9c1914eef83de097a776c04b07f616541d04ee99dd207fc1018a309dd3282c1038a1a9c3f181c15b4e13833e14cc0c44e0b81ee076415b83bf8a760efa6f6ce871ab6455c734493d8526039c7ff491187f2038422083751222400499b49338f8611aa488c3f9008a0384272839f244611aa443d02903b122160468089019a1d1e00f90248ddf19b42b9930d0d1d12ee15d86ee833b16dc999406180da12ec0ce80610e8e0fd41fb8ef08e8f01b40358d8107e6361225dc56f0975157e3808747041512ee0ce84bb00da01ac9be8d7e897701840ce806d07e23bba0cec0610abe0fac1f883f709763ed42b7819c8abf12ec9ce819c897f14b424284ac897724440ce855f00c212fc442815f110e12ec037806b0ade37042da8565127a134c70d44bb87c64e2c0af83e3126613fc25d93ab004e005c35c83b926921a241b583089267009c00b83bb12664d2434a8504926701bc0358887126616d42b78dc0926704ac499488780d615bc70e4885833a137c03083e300e201bc0138017076e0ee427f8875269e221426984d50ba24d243058685110e365e35f8fe50d2135ee0ee9340922301840ce856500d64ddc26989109a6f14740c449458ad21ae243cc2110b55217e30b836310bd18ae3e584ac833b01843158061033a12fc0af856710ea134c03083f707ea3f520cec4bf033a01840b093a2833b0184315819d00c201ac2b389451c3d06760358061097e046c0ce8dff07ca38642b685670992387c269935a833b01841f184bf0236157c315806b19c6034c0648ee92716384c9e985671ffa387c84b84d303b206749c88d968abf12fc035855f10f234dc0af81611bd534de43c806100da01ac6ba83f51db921e625f855f00d6018403688791aea0fc42b7935c90f301ac2af84bf02be15bc69b455f8abe01ac43c8d37a6fe37a243cc55f00c201ac2b785671bd637b4265887490b71d24105455f80c20fdc1f88071272615bc7cd4541836e134c0a640618a82157c03880611f2210242b78f8a8a83157c25f806d00e2018476c815f1f6e3e342b38d7b1f1d01862af84bf00e234dc2a080611ef2102c7bd40618a82382c25f855f10b6057c071811b07c601c403780611d6e3ba4776840b1ec63efc1488ff10de2159c43c8fca9ddb057c071807100de01847b08fbd05223fc4378856710f23f1a774c027002e34d69eb843290f306dc952485b80e201b469a4541897e157c2b78d3701a60324038806f00c23ba40af80ff10b63bb41b281d90aca062c7d084091ebe3ddc7e1829101c63fc40db86f10e3a1cc43d9814d0a8205cc43c81811dfd3e860af807100de01847b18fc51ef63f2c14880e51fe206dc8e54eed9dd201c40378eed1ec63f147bd8fa30522)))) (q (q (ReplayFast.packedGroup 6 0x50664808434a80f1a845f887c7102e20b43e886ab0f0610b4972881b24824fb663993ed18dd4b963508bf10d561e0c972538b8d422fc43e3881728d210b45a18b4b16924c4440d860b168a50a4316839128e147762998bf123ba1a84355878327164f6633586ab0f0604b490082d109be13b4103857108f2303a9c5c12d25cb31d4920c20705a147765a586a117e2202c419882d0fa21aac3c1812d1686439c16882cd0b2a521a5f8c5ff283921e6019801f10f124060668bf0903715e430685f481f7477431780fb056d17e623c862c83ef0a142168253120207dc2fc852b2716490440d523992024f249ec92e490371aa46298b3d189e31542ba91fd040e205440d87fb0eda166c13685e5054648e2920c2850bf214ac9c58531280e49049f78a68a717198c983938aa80f29ac9f7c32b0302148c32886b8a48310b4129828527b24f2448081f70bf214ac298924123fa20549ec93c9120214ac9728fd9906a41442988a29040e3f6425382d0a4834b9453245f98bf20a1448081f718a6094c21693eb189d336692086aa8bf350649f785f9050a24040fb8cd914d14fbe29b8181260e19442914cd984a610b429993070ca2148c0c093eb14c917e6a0c8285120207dc9e4818b027a17e466c832727de31f266cc253085a1a8409693eb283a501a2fcc42d0bf250ec096853319b1518619382c106860c7a66cd3070ca2336429186ab02de5232a1dcc710c062d1a2fcc12d04a61a849f5941d105a17e43e88645095e137c27684f10a6615c423c89cca83b18045a152e5865606049725419850a4e2e9c8938b17e30adca0a4901805e097a0fbd3c903ee00cc43cc391070621e20fbc43503ee407a142c9010a560ca41429419283a486c328852306365242142d461065224042959189085a2fc4a45947718a631545ee83290a5646243548c5728fa194c332831d189e0ccc2ba8285287551de194852b23121aa42988a6914da29ac523947d0cd6194c332831d14ca0ccc2ba9477050b20cc41e88130f2e17d41ac860b054618c414290cd05112fc6a308901085a094c194852b23122fc46298c55065214ac8c48c5728fa199462791fd102a20d4a1dd03121cd48e61438c0897e30ca429591890a6229a45368a6b28fa19ac3328a6523fa205441a947692030ca4050946112022fc48c4851706420c8c32e82c7058248e4a1d8eb7291d50eea458354a473032c06b8435003e0e0c85d828b0b4a085a5f8c3291202524c5f84bf5857648e25f8d43b18a65184a1d83291202522ca34842d292a2fd4a3e864d0c9e19945f793110c1618342e68bf0a92b0ca4216947d0ca6199418e83330d42313c2ff93111fea182c151862ea9274df41a89491814214cca0b948f886a009c89c91f7051150ee4809461291e29a4194853328fa4e743298185025a50ec63e548f86525184480948b291e291c350832928fa194c332831d29060ccc864548f8d420ca4480853328fa4e74329866502de0614096943b290a1aaca46c745032150eea1284df09c613b42b8845308f211fc47e9286a84b4b2ca1d4a51a84a2942a45c2b1050a0a2402b90bb01de18d2a44c6a1240150ce19c9432a90f192425954858bfe31ca31dc6ab105a202c90087830fa220cc31d866b0d263f6425685951525520e2ff8a64a7db45b426f93ec92032404332947ca0ff41fc3465481886a51fe229845f0c59510ea218434a8fb14cc90d541588a65052a3dc497030e148aa3cc20324c151de34884f112e551d61a294190da2145ca39c659207551c62298434a8df1764347546d8f021e0c3e886ab0c8212caa33c34f28cb1a1c3685233a46612ca480c253085a240462793eb18a52406194890127df14cc8c4490184a65184216890127d64fbc63e940b89be138c27685330ae211e461553efa7d629a40968c7d25961a44419877b24665192480c25328c2028421685332816519c26f857101f2114c23c890127dd519ea33812d14c9519e63992cb0d2220cc62d848328c9502ea059466a8d70b0493854698712116c21a54678a46197c99d540b8636502aa32c7cb095e04b4534881323fa2992a31c42100a610a2a30c5370302502a8d6c18923594df69be86d0a0bb0e6c82e545f85820d3418e545d8d4215d42ff901d0b354e1615d9384a6231a842ba85ff2621516e2f585df16155166a1186908d8719d42a186c2a79b028401a81352799515e06b8354a457137c915490980c22422482c3392429240648293eb00c22402482c06112095156018801f0275514e08d82cca8a30aec167544d941204ac278944ca89f04ac1665445804e5112885d10b0d2143a609590e8a89b4b2c87451fd8bfe47f258bc5e7162d512e1878d0aa89319dc19c86c0a88f19c4347544581aa10eaa18c6a10af219b441494309fe73fcc8fd544387220e0c2d241f783ee07a42d35441857645d4969543f85f650f60e1810f031150ee348943990661dec3e593eca86f19242575435a70a1a4aa19c77d25a54fee34f93faa86320cc347542fa41e20529d3c80b0f3620cc82893a70d1d50b62c09428a45b48b40cb542b847216eaa14c6810b99509e3bc82caa84b088416d505f8292417a4c1c12d0256260aa11c5d510653ade33f91d090473adc411505d890a47ec82e84aca84304b45455417a82e4742a0fc12d025625baa0ec3512831) (ReplayFast.packedGroup 6 0x4fac63a4baba8fe4362480c16f05720c8a251c18909451d0e43c89010875128e8d6832083ef07dc2fe86ad0d66181c30284a322864c14a33874324522eac91c8a2b14e629d451d8a79040e15d47604bab96aa326c6508bab194a081c33d90e0a47331549828c4f167a31445ca867b2755450e2518c5303ee181c91c84a32286297a988c4d31c81450e9f681f7094618146279311040e15d430385fd18aa450c5ee949b172a0aec9c58c0913aa0494166877f0ffa166c2f48adca28715d456e82070bfa0a9c8a188010b3617a49c58c08a8fb21c4969540783fe2bc29f6c4a303ee1acc30285fd2622313c62b866b27554f1e23c8632a757081c2ba8fef0bca302423c857109be1a444ea9345906604942ea53118c0e2cf231dc0f32689128e0fb86b30d5a18ec3a19229094629a49888c7c894707dc31d92290d661ab43a184a3280e29aca339305271217f405093ed0aea081ca3e52298d664eac914845f278d51f65338ec114714fb630293ed14c9501e9c480a10c0e28a49f6d3ab242e4f1a792d3890c0e1ad405086d326fa117c9c880d88e8719fc9f88eb70d9a10d498a838f0a460c6433044a38a621a840fb863b28ce181430386b50d6617f4216812d105a1e6c3a1905109463c8e9208f22894704b429894671e4a4fac12984a28c7707dc30392390c7629a430286070bfa14c4638812d28fa2d1a964d2c909694b9615d8fd99dd20b2a31dd49703ee181c91c92e50c0a299410385fd085a4f649f6863b14d645b426f924d2716294a31dc42d0c0a4fb4532820714da18ec3028a650aea181c2fe842d1fb2506440a8a390bea182ca4a53ed8c0a29942fe8a67280e20543fd934114254f660958972a5cb525c0fb86050d6617f497293d9040e04b429886a128ed4f6609685310d4210b43e3882d0f36205c3e8905110364f649f652e58c0a181c096853125c9525ea4b81f70c0e48e435a86b30bfa28a409685310d4210b49f5882d04a61d0c251c4a32739525ea4b81f6a9370b0493183430d060c0c77782f8a933080c55554978c0a181c5a1451f8d120284a3092630a3e4f240fa946b006948e6359923927554e2e359938aa92b51a430385d1292a3bbc93154958d1251a430385cd072210d40668453056e18caa48c3c70bbe139ca485493830a0d4429186570da152463488839101216e2a47c4df2611520615d867b0dc9504e2bc860d282551d61018aa2a8df4b5c168545d85821a2417e54378f2a1cac0b6541d86564622a0cc5750d420aec33b948b0efe1de43fe86e5093e4a22a0bc12b12e1502e1039385a70a3f72255c69110661fe43bd928909560b42a01d437059d3406168924d0f02274c61787d12599326696492cc894705bc0c843158cc64c1a142c67f0d9907de14281f70946340464c8c5317e2519c2169403189e15d459e8b95062a3152a01cbf1260a313c2ba8b3d18a22e541038ec18cf6437a680c8792831326614281f71d823404534842d28ce3b049828c9917e229942ba8a29147229ac18ac207057619fc18a82ca99332994a018c990cda299aa01cbf10d421e6c828948f14513b0629b832b282e48a2680c1f70946519c1428ec1025a14c4638943b03162e745a392d3040e24043c184350d5600cc018801f043204f46805311825a14c4a0594249d830a140fb9467085a3b049884315862a1dfa988cbf10d4204b429886ab0f06500c988860b0d9a19fc9698b9ea80704b479153a38cfe4c4e28190569e4b4b4c5924f23a5a62e6a760cbf10d4204b429886ab0f064b4c58e9241284a138c5d944a3864e51d218ac8170d9a182c2fa43138cda51ba0fbc285094614ac9d184a3050a07dc9898c57167a314c2959469189e081ca018c550cc646249838bdd120210d4019801f071e0e4410c852318960c4c18a86610d062e548f383391d823c942698f22a807313c10385750d521a2c33590311fdd4c4e29593132747199443c930728314c4e9d1853114da29a429586a70d5210b45328575262629ac3319189260e240421a838f0722148c5308315090619d433086830d0228e4a019406a62714c4532866b193314c451482070aea1aa47ec88150bea3fbc30585e50c5a11e452944a38946314c142941d094607dc142842d28d251745f886a118ae1f1c40b881b1932498c62793110c1618b42298435006608bc2e88c50993310b45f886a10f8e205c40d880b10aa3264988860b28d2314462a942912024c4a64cd469193a32645f78663120210d41c7839128d650a4a498ba6a8bb315ca2e9480a3bb182c8ee545d8d16313c103903128b952065f886a1101620cc5a8866b0d1e179c55151dd854618ca251c1f7274647745348285283a128aa03ca6d1036299a251c28503ee4e8c8ee94811452524493186a129061e6c3fd8a6514da501c51c8575040e128c8aec2bb22b9524e3059448a9231a84a4187c7102e51a42168a6b14ca29b44809311103610d43058a67072250a2a40d3a30c765202a47ca6514725236103948b85760b2a31dc6a129061e6c3fd86ab0f06299410392410c76521e2549288a90328a49d1c53706564e8a8eec285283a0a148ee9480a63b0e3c98e5481825a2d1ca1d8c7128fb31fc103869f28ef4eb435551dd850a4774a0ec8792901503e9cc85d11f6e42628eec28523b94e2e23c940ea3bb47749c5812d280d)) (q (ReplayFast.packedGroup 6 0x3f6626f8a3f05761a44419877b1fb1421629a848f098248f4791c38300ba0ee263dc0b3091e14d429181850cce4c1c79286052712181c2fe947b20ba1b9c28f8c7b0cd63c8c5a18b31163a1794873890110660e4c3bd84c720c7046c9694f238a6a123c79183830772017426184df0d2220cc41d872d20c6081c797506393b62e6c62d812520c53c8e26084c709be046c34888330ef63c8a63dcc751696305c5d08575040e179496d46e78bfa14d4247930b111631ec3738c6f168a081c60885e51fdd417623c93928dcf17f4216881b102a20d482e8383086a114c2b893930dcd417626092dd0dcf137c3739085181d31ee445930b18ea2d2c63d820721bd3c961a28f24a03b48043cd863d2809222e335866d18f51d8e2ba8535091e1fe43bd88131e5e47f42fa81fd040e082414d888b144e095c2f2876326020e4c1cb84c70db6046c15f82cc9feb15e4a484f2f8a6a123c7974ff3a8de4a22797c7f90ef64a2464b82d09e5717fc3008a309d8702cc7bc848f0a6a148c0c2947b1d8610d40198027003e4f32761c0cd03b1325e1c9811b098d175e96c82d083ef420c0b79230816702cc62985d7016607dc761903321b210e4018845f072250a42298f0f064e2d4c43c8eb701ae02842168c5718a2325c199905503aa062264bc60d1036429494e4b538c0a18b243cc5ff189d175e0fb8ec30bae181486c843908a6117c90388788c2719642e945d79d86184c05981f72066436421c845308be00cc01883911e1e097c62a845308be3c3c5f8842d24c6035c19386a103aa062419182b90cb2175c64b8b531e5614bc52f4f2b8f36414416582cd040e21c2725c48916992d4e5a88b591c962d4a64bcc8f192e392c6484f0f8c0e481a374c6e90d1d3b0e0fb843721b2033422f8ec18c5a387c3194e4b8cd617fc2ec942f10352f9e160832497570ce48ca49018bfe4a2c98047438912322a373c5ff1036176490140b383ee02cc3028baa816702cc0fb86e70e851f363fe93408e871d0c059861328ce07dc86c843901ae114c22f91d1006600c436986590cd20ccc3e6825f1c9615c426f8be7120231f49469215040e2c9a480ccc319a243a450147438166184c0fb8ec11202199430287430652486c86c84390a76035c8e8941500620e441c1865903123e8c2d54ec183ee1b9a54ed30125d21ffa480c1f7086e02cc86c89011539392e35b853b03120c8a680c4851943120c6584a9d88be1b4c19991d10cd2519c31686b30ae2137c54e852d17322f8490a8c6a953b2fc435094890c660a8c7fa8be8920307dc3e6d0d908be10dc303862c8e8718143a146e79d6e4362309c1f7068a44b436944a3840e080c54e40b383ee40cc76085fd0d661ad430388cf0166181486c843901ae10f4229845f006600c400f83830432097c2b884df0c264e2c09d815709461b9c638944d0f9a081c5b389a516be04ac2a18ea68f9b39ac7878f2b1e4e392c7618f291e5e0484095829b01c206dc26990c48dcf526c2168b4b18ea081c373816f0356260c68046e798da417460b44a383ee3b043098439003e00c486c845302760e4422f903328524e2c35986070066097c302821907060dcc06b80b3119e1ad42fe80a1085a1f3448094a30276128c0d5816f19425294103852d181a27641cd86e699433284662c52d18c93286350882d10861fa440891fb10363302480c42d03ee40cc76085fd0d661ad430388cf0166181486c80d708a610e401883730706007c01982190722117c309942902761f3412f890093ff407498047cd8d4215c426f949b198a31b46508b4b03aa260c3e646139d8207dc86c84530d66181c21c8033003e181410c838306e600c405988cf0d6a17f4819842d0c2615c426f91430d3e52844ff8fd5027a29dc3e68b4693ff1a7c0c589ff027614b40d5816f1fe552866618cd10a5a4fa2373c12b1cd5184e0fb8ec10bfa1acc35a86070166181486c84530dce15c426f84390066097ca50852d1faa31ac5a08c6503aa081c5f08905251a184c5cc54a183ee3b042fe86b30d6a181c059860521b2114c21c803304be007c10c838306e600c422f80d7119e40cc050842d2942528ca52c6a1094604ec0d5816f294a20b43e687e9025647ec4ec54a58d423fcc5a054a183ee3b042fe86b30d6a181c059860521b2114c35084390066097c00f803108be035c050842d105a1fa4a5094a383aa062482a83670c655286251813b035605bc8fd8c648dcf4364229842d29361a842b884df198a1a845a582070dce3202662ccc50a5a121441687d10fd212bc8fd811b025a05bc0d58a92a93f1fc43d745d7845e175aa26c39b18252a2e09584ae93ff2d9c6618cc91516081c335853b0ae2137c4ff812b28b1450e6658cd70a5a51327ebc7831fad24065a08b45090a1a842bc860d0ce6206c480881510aa207c8a186c0a93b1fec3ca549b8a5a31b2650d49b0d42328441682530fd2128c8fd816f23560c82a4dc5ff18e9525e300882c920315e424286a10fc6204c41491fb12025042309c3330c2552563369200a8ff183433986bea7db121491f53ab857620a483e523984023fba8d6d41521b1450e19982b90639438609594248f9b180c103879b1ce239b47358e7520a21f342218069073a0b3c32482bf057a12bc36c84cb0f524cda480c25312013b060fb8baa9943) (q (ReplayFast.packedGroup 6 0x5424a9b451f8cd64594551433d89be41f426142a98a3e166a152c5430912081c33585750d421a44a2c8833106220d43fc88291fc61f549c19289057a0afc2a2908309ae0a941548049067a01a48c047d98b0e3dda361c5ff10aa215c3fc87d9259e5494944450f891220b436187e9066650bc28747fb8f3641443fd9486aa73081c255536982824da20fbc54303ed54de9428b26aa6b1a8c9f2d3e5250a2c820fbc83310621f8c7f181f70a1d3fb62ff82011fd948e62ba85ff24714e869d0859aa6df2d3c5918b5b09064eaa915c2070c064dbc24082070ce20aec165877f0f061ff441e859f24561a42a99d36b251154463fd905105a20b2c08d86472a22131a8bac207057645d263dc85510ae31ec414552587d2135aa4bc66f0ce22ec2918c5ff246148e62f39238a833506466c481f857619dc40f4b758c0617fc5ba54878c06081c92094872941210e87b846a8bef05bc129949710861fa4408850f2a4a17daa98c0e708d954be301952d840e5282a95c61b260a18bc8d4862caa5352345cf53a18ffa4e82a93c5e71565549629f860b0da93fb62f38feca75719c49d5552389c64e12255c4ab094a129c7f955218c0617fc5aa476b8ed6094c1364fed8d1a3fb496750f586b643d47f0551f857615d42419174a10b0b3484284d8a6df0aec9b754a7865600bca5354d9865653628bac67d22ea522aa8bd5170f35547633e82bb22e9546e18292eea89f0aeca275499840e526263dc48118f532ce1018cb2aa331224a8bc2bb0cfa207aa72d4e5218954568f38159005e0b248625513840e0a9c1364ed582be3b52a88c3930b3d543e412906da0da522aa86c5750bed542e101950aa55f4abc86249ff8d4227faa85d48b25ae4b3aa84c6a30d422d9a999d33304a1541e35186a119852a762f48a9caa0b1dec3945503844216eaa26c45f263a10ea91fd44d247d54062ed9260a9ff4b5c2cf54fd968e52345ce4b7b965a52345bd53fd82564ff2a7dc9a302922d72a7cc67f25015376a7b86a129b953de5f8943aa9eb276c4cd948d135153ce1c683e0a9cb007401794e4a9e3017c10854978d42525aa77c6911fca1b02a76c11302b153ae85487a8a9d30074017813aa9cf10d400f94e58276449aa71c6a30d4231a2a70c6492851537e893805903555376355878316822e64a4581ff15c13fe602f8ff9076d536e171831ca9b306fca6bc355063d32660958c98a9ab0d3c9c45055868a415266bc69f0d42335aa69c45d0869534630f84750c59533e27890e0a41b19bc90654cd8c0a4e62a65c393299318142d654c78e6e1b7aa62cc530c022cf2893d1270355530e00e8033076d49be332858124dd16463508590a943482c3c194a10595530629f947ea97f52fc2ef85e1159d52fe60e85eb15e552f635186a119252ea6338866d175152ee15d867105ad52e61538358a96f018443654b5813a0084a5654b3a94a0c72a58c09d00564312a57c15705ed52b618f8321013e5292a55c09d013e0c82a54c6710cde2e5aa53c17d2189437e195930b02fa0cac98590df02f6055aa52c2c7059200d2a51c09d013606aa82ac321013e4152a39d4732921332635186a11991482e41e920aa943190c31e9200a0ab0d1482a50df85820d3c34390df060152461a286d0a9130e0c21a547b8cca0b1c2c28660a53b31fc3008b4aa4d715e4306926b2539511626f84c8a72712043249392a88718148c4542f82de0c7a9acd3590d814c3e1a182c1261d50a60ff82caa80b174c2e793ed88c640929e6d44906724d629c9d453098d4e2e0fc90d6a7131a0c16090a5865642929c1c79506b9164634f86a3199512ee91f859109754c2e160834f063d4ba6160834f06394b6e0ff948aa51b1a8c9f652078b0216a2852c31f063a05ec0be8eef261d42163bd87d6a03b0e0c21c4fefa03a18dc32192e09e4b439c791cfef1066191c9c1451f8c7a4daa059c0a10166199c28f90a49d87508c349451f8166123c29a851f09fe494c2b8925b08f2481c791451f8166199c29a9215091e148c0c28f790a3e3b0c9838f2520ba29a45a386670a6a4c1c302908509be199c29a93070c0a31c41038c7f18fa277c335928b824a5162918cb770c06334a90ac6072435481e302920388a6510a8cac60321d128d654786031469450e2ea88548a3f02cc28f853909fe15c42298437086a123c1c1925aa25b0494a19451f8166199c050851f214b511429c90d90872035c0198031003e0e3c1c190a5279a131c19581990d72181c12f90c520aa46ac32c91d096d32da4a468bc2a1d3081c66c45898d1216243304aa9840e080c55450df9dde0c72862c25f0645429629c81d5279941f608d906a9fb3179455f4f2f8cd6325a569c5e515a532ce1038aa4992f19bc65946e7880a0ffc1f98fa48a3f1b9c059851f1ef229aa28fc0b31d861b9c29a8667260e123c29181851e4a147c6404c7ba0a21fec1678c970b3d147e3338535260e18149c486070bfa51ec216905d18e62d2460a90850aea081c26f89e118c2049463d8c790a3e2e7c15d8149059a3cbc7f9877f0e521ff40b484030b3531ee33a85750c1a206c1e385db102a201c2dc46e78dce3b0a3b1c5e715d51b9e059848f0a6a148c0c28667260e3c943029389119e181c2fe947b1ef210b463d905d0dce147c536866b210a137c7ec876320f9) (ReplayFast.packedGroup 6 0x196c2488be908ce0d6c17187930f221dec7f182cb0c7a3204360860b1059119e5f4835b0f261e443bd8fe3059618f4a0283dd08ce182c3608c80896f12ec3638199096d1b0e837857518f619243618c60896f12dc19582c12962199c27f8b7509fa0c7c8628323255e0d34012803304a63f0c2fa8bc118fa10e427f853b0aca484c233860b2a1a20545549510978314ec7bc8ba1a4aa149a363c53b097613fc363865f05722e842638393155254cc63e4ba197821b1c163832b17412f2e2b28f7897831b1c2c78317039e49a2363c32b0b1e12ec27e84ff0d8e2f0c5548bc1063a0c24a8a81d30ade066c9e4818b0116097c01981e9077239247348ebf1e363c5c6d1815f238520b6109882c8d8f0cac363858f29b22f060bd835497330c3c17b46c981960d522c7c4bb0a760cac2c786c91732197c16384c31743097c0cc8320973314ec19586c9063e2e6432b819909852e66195831d29621b4412f8555004a484a364c6670a760cac35c834f06a253e4364865f0cb20b2418b864b173205742aa81cd21b2281a364c53b0cce2e84261819906a214ec19590c5255e009436485f50ae12e865d0853b069e0d44a53815d17820cac33394f90d72195c24884b9173210e40e68bc30636281e1848edd1f3e3e547b485f3179632f40a48a06978714ec19590c5003a449a5d0c53b069e0d44a53815d178213042648657092210e494083091dba3e547c3809906ee0664032832b031640fc8628ef71e3a076c93d81050096531a5ccc5710c4a1b32382c5710aaa484a2c7c58f0cb212ec27e84ff0a7624241958705294641f2382c58f058e196412f84bb0cce13fc29d90df061213f4484832b0d7204cc25e82190aca062c9828f770d9a08cc04d88dd0c4e081c382458f897613fc27e8909065652c42c7856524311b1e0cc831e8b1f2da419594b1097613f427f89090bea163c363482d9e1a3c842f98f188d8f13f429d907d0aca484c32b86850d8e02cc2339093098d163e27e84ff1212163a382cf051e2239247868f1703c2011438245f588ee11fc943458f865652c483e81990ade159490986850d8e4314059846700660f722a2c5750be9147e23c84288977163c28f82c1057212ec8c0943b105a15145b5c52d18a5163e2c785ff0d42147c16084bb23022dac1038b410a5a4f925b5d4a1270a2c9e2968b988ff7052476e458f8a3e0b045e1451f8976163c28f8c5317421fec5938b298a5a31a2593d4f727d11fee91891651651147e2c784bb0bfe147c5d087fb164e14b49f48b4a964f17fc5b5866b27d232cc25547fb8976147c2ff86a1164e14b43fd4b278976163c28f8ba10bfe1a84593866b2a724f9a593c5ff040e528464b84aa8a3f15d42ff858f09762c9c28f8b58964f15d42ff84bb0d16081c81893a08b1f12ec5e08ca5196243a441686a30a5a1214a978b27270a4eac2c79284a1d332945e085ff21d214b4a9a852d0bfe1a843fd50e98aea1a849b7952f040e525c2554cb1994a2f0e5e18b3c994b1a1c1a790a4978712ec103938517292de61a7878896ef081ca1a864727412ca6a968b76963f1a7c3508ca68a130ce41ac44bb89764a340ea8b750582197c58f8cd72302392c5e18c7d0aea31ac242850916f2457459445098aea2e7c640850917d12f0e5ab90e917592c7e3258cc9178631f42ba8b1f169212142ba8b9f22ea318258fccb109062c7a5e1ccc919162d5c6528bad192a12245e1528d83aa0b0432c9229860a1a628c0c2c90cbe14ec1958181245e149c2a794e6a0fb15947bb4a9d840e51d2325c551245d143e42b944888df43dc2374509840e19dc66c948d2a1e0aec3c185090c9512ee25d94f7153a0cac2878ba118d6335c640918118c1143e66b832b191632a45d08e4b0a1e32525d0c32b0a760604a724a9da9ee0cac91481810b222a746348c5318fe460462f4a9da45206042c894f720fa2a74625852d18c62cfc103928d28320e6c5cb923f18152a7691481810b220cac54e9181174148fe34193129743150c33a848917421a0c9c49313066641bc59e8c09040e1b0a5d0c4890aea2e548ba8b3c953b12242ba92290302164462b949b169645d45d0868315d64c4c60b839b153941f662c85750b22313491f868304264c4c1da907d15c2303465985e91e5948fe2418b4122ea2e62914c32b0a7653928c0c52d0a1d4596665852d194d420e3da87c0921f1a0498944bb978212ec4878e4b98d614b462a490f97820caca58867f262653543548e4b0a5a314c59e8b95121e312c604867d1eee122429f89d515ba052410085e909b24e049674e4ba9aa1a9c6268c69173231645a08575090645d25e1c57522e92da6195835102f60c7a5aac39b18292c7e5e1951d16d117de2aa86d2897753dc25d867f16922f0433f8cc90d0a31e43e387fd26822ba225dd08309762d2484184bb0e861a8ca7b832b18fa15d435587832a524c2c974834f0bed12ee35194f729aa4c4c8b28e4b097648fc5aa44bb9c961a8c2ba8b1f167e2c7433e84bb2a3d2c7e58f951716994596a6a94f70d461aac3c1820705a253d4a46812b1729420e5e08c6b178231a4a6a94dca0fb0e6c6064f77a42e1b32725c4851c951d0e2428742978314ec2a8933924524fba551c53d0985143e2a1850e867b0aec19e9284905b2f04a058b668a8b482c3c182cb040e))))) (q (q (q (ReplayFast.packedGroup 6 0x17c78654358c0e4c1a9a4c4e3269248925e1c073134e2f0a386c0630e1950be07382ad0eef11b43e28776a14b05cc852807ea83306dc2668ef6a817113499b53ef8882133c99b53e7888e0dec1e553e5821e34da38bc03b0e2d4f760d7814c86c30d8435c5187836e461a9edc0e301014ce61999338a79f1e841d0522f8cbe0c7a8ffc6590cae0604917832b23fd270e19989c2a77f0cac18f53b180c223f29c4d4f724014e0e09692d289af120c26b538187d63ed29b7c53109692da6a248b69208d4d9e038806f1e96134c7a94e5f9cb201b40358e5f0486354a95bd2b70d194d3630382b10c5d4d2641987cb20894ce6038806f00da1a2483e865d06012d5e2c0807100de2d5a980c609259f4ec42d543b18c0a0eb41d841f583ea4cfa957c5c904611d4e0ee87531f1d4a360d893dc8a8b17fc2a252878bfe5432942c5ff26013ea606f8fa882ff14dc0bf420d8c120832111c0670445213e150884ea1830194860526984764d9a92ac04707e60dd42ca84a9074548c61fe803f00fd48ae2c39024a433013c04551d18c0a4606a958788a2cb01741db50dd81f2437286fc1d721bd457609292e0a287187c06c50e98aaa474286fc34b01b1407e311862c9bd73a646f5815f1db932fe04e80a10a4d32567578dff192a3882654c4490a1a4e1a624c6570cb204622c1c32b013a027c06791ab29690eae2c183ab0b49138665f8c4909c232a25f0d01f17c1394672885ac97af2f5c3068bd8a14b1ccc37945c78b8e198283ec6890ba508362c2820d0b4d41b62c28f20a0bb00d40be94aca07f2e847c6458f8b1e138c2768bd29ed73c7c72982671ed5407e2968bdca01f18147244ff9875612442634f9f813a027c1914f9597b618ca786c0a11e193de602880889ed3031c15b4a078bd6177c58a417f82fe281a79cc60527823fe49cc4f3780a60222792cbdb056d3c8630285a69e3b033415b4f1b808a4f6a77cc02f1df13c6602f85a49e1b0e0c01a4ef781fe0532779c2b105193b1631784770c4539461db85830b4d393630286651c930cac4d04ca18cb6149a0bcc179037a046216cc67705b132561f48e08968f14dc24b817f174214dc5a38523086a05fc80f47438e86328464a4dd58cb24d24a524d9780c22dec4574cbda2861b02658c689180e1982652c03b00fd310e62185e115b52dee5bd8da3269a3c1264bc2fd18f7044c3304c078586301a5edc0cd0c452dee5ed8b7a980f0b1401a4c018c4618ca5fdc061115d2fce33594ee97db19ac6cb4b8580ce4efa5c1cb850c1a2e0a5edc245047236da416d057200a1a0c18244bb897620b25e5cdef17873dc411f8f54978312242a19076826314f47ed80350262130a5bdcf3f269a37525bbc05d02752da63c3885696c314ec8c4410b821604343304b578d02174a4d3c9a71e7e090c6ea4b478a6e1482569d06d2891281e24b852293870c3ca5749a78482092c6db49a18a761ae24cfcb5b166a13a44d0482d905a2fca25dc4bb09c612ec27889b889772fb427589b688cf12ec23384ef09ca30b2416cbfb09ca270a363c4ed09e62792361c6712455167e2cf84e309e2267a2cfcb4d09d626722c7cbd109ce2fb225dcc8b13de13a4610446793a213844fc42c796ae2d8427289a6854b075425d853b08ce0a9432f82c10b3e130c260813329ee0b1c1dc83830b1e20b2163c4bb08ce0a9429d865f0b3e1304261868b05820c2416381330592062c1f183a7203e10d47ca84791f3206640d090eb087e3bdc7288edd24f603848dd873a8b3f0a941608467097613f4a7b8bcb10590a962cf86c7097653dc23386670d86073c29d832b0d720a9482e855b08c211e40e9893d8852518c805459f8d8e12ec2338ca50d160c24a538b6902ba3b743618f9d00ca0cac34583090a76199c35c85e50b3e417423c85551f3243647ca8099295210fc3488833107a1dec3cb8b7b06ba0d6c0da893c8d8f12eca7b846709fa1b1c152c6c3105a0a945038b77168d281e34988311fc620cc40987f906564b3c1038b4b0cd649ac5a28689214a0ccc8378b410a862cfa152c5e51826179433386c30a760cac35c8a07182e2f3c5988c0b119e0a92503c5e715a520b62cf85e510591b1e36384670976329436194f7105b1a4c41987f90ef653f43508575259e081c5a08b3f163a12249d546c788ce179465284bb09fa119c2cfcb3128162e1a25bc2071e49119e25d853b08ce12dc32f8659058e0b042618133250208641848aa91e39163e0c08526896f163c25d86c3294e53dc29d8467039e055c3638c7d0aea2aa425b882d1f96132432b8393214a167c19988010f2e0d6c5f4482d839e0cac0c581a1033240fc8628ef31c9a3b14012803324f617d421c873b1e723cdc3e280e1201d12de33386c3294e073c0ab853b06561ae425b83091f96132478e849100be10e41dc821920ba07a42ad8465140d1b1e2c78467097614ec9e7911f096d1b0e195848f030243140198bc0896f0cac0e7819929ad108e876842288cf163c25d853b065613fc5ba86c7058231f45548467214a195c3449511102a215c640926b18f1119e19586c7058212ec25b8bc302f613f427f89090bea0c6c199858f16ea335c0c08c7d155252c429d85652426119c263951107261e54a99863d06b62f6c5fd8c01180e150c361446781660ccc63e8aa90cae) (ReplayFast.packedGroup 6 0x5d46be87b90a0e21cc3dd8d792af20eea3ddc37b088e0fa489e83cc8f73351c6a541758146351c06880cf014200a404e815d0ab60bc42998ca120f9037e06f80cf0052055a06fc5af1162028404d802d003202746b58d411b0635f4286844d03660dec21787b70f72434c39b83d3079a4ca426583e307d2354c6c08d79097a0eea051cd47116201a4050809b0122027c04e88f51bb24b0c6bb88471d72037c6b58d411ae2360c6be850d089a0dec21782990a1a1eec3dc87bd0eca1cdc389932302ea028c00793b8908f352c4398681005a006448788f881bf37649618d770b5e026c014809f013a037c6a88d991ba60a6442387a9217e1ccc939927b1b5e062c0c691211acd211e0508e1506f6111c0168019079a0f8c1f483b91c01037e34085af014200b400c809f089a134c06f8dd10532211c1e983d106ea0f8c6fd951d0775211e04e80a11b26027c6e8809b1a9a1ea485f873324e649ec6d4818b106e358206fc5af0136027442387a90e6622e406f8d43020a4c8a45cc09f013a362c0828dca81bf16bc42390d3089a06d40348091013a0a646f387ab01be03846c68d9525d622e26bbc5af014202746fa8d8f1be235dc6f38df69be31a040168019121e547447cd0570776158c77588f89bcf0dec223850d227a211a47ac8f51bb3027404f8be691eb23d46e6830691eb351c4b3809f013a2f9c4758dd91b9a23d26ecc3391bc1373604f809d1b99351e6a387889b9f027c04e83290641373619383209a8f351c97789630142027c6e68de70c3617cc6f84dcb813e02746c58d711ba6367e42391412645353e04d8d9f1a92039c2b78d4e9b3f037c070856f1bb1351e30d802b217a174245fcd471b3e09a46e548b1916222fc4934d4b81a2033c2ad4cdf819e027c04e82e31dfd22fe04d8cdf019e006404f802b117e41e410b8da71a96382c1414d4b8136352c04f8dcf04ce3da445482471bad22fe2d7802b045e36f400c9571013e373c11e88bf21861b8a45fc09f1b9e026c9e18d4a916355d445f85dd0bb655e445848bf803200acab988beaaf300b400c84790852550421255779c1e16cc6de5575918600640159573846236f411e9571842e369aa16c0d1261245b43114e05813e373c0508e051c1e17cc4b1942d12bd4e7e9cf82ceaadf181c8c4550b8bfe542aa04d2851202200431e9408aadb1aa47a2c5e71e8955ae01a81872959047e15f811f059925b63338773935604b44b642af8ee60aba0f1c1dd03c60b2a3b8c6710ee2522aaa9c647059555463d387da950b554caa88a84aad30604a3055518cc607541878d26a28b45149f355438c06550a542c6672aa22a14278812514dd559e378807caacb1e9c3ce5563a0024f9aab0c5732901557e0da8ef6aabb03949184c8b83d250ea4ffc5ff13fd2a163318667191604b4542555b825629e2809c6af0d5a404aaabcf0b0c59404e23c9013050d554eaa9955b2aad554e33186672aa6322aaadc6650cc6556c09589f8aab7179caacc4f113e5555e3318667131a2bb42788b00aaab11f431a55538cca199c64285e715d95546333954f92ee04b44f2554d8d120c02a81c67b2a05552e7aa8ee105aa3e02aa4c1c1037651caaa3c66706620baa28cc20127350e3e1c785190875325e17c82fd0392325c0ab5545868a0dc2aa1c20705510bb6176822e9e8b080c1544f0b88ca4a5a6efcf0b1bbe36c2785cf0b047e08ec78a4f0b9e1609147a25541877a13f41dc553f857a0b3225bc66b0c0612da8d4c6670a6a1ae2832c28523524192a9ec05d098154ee02d9035026a061c18f55378212043429155358a7a131aa99cf7f0b6a3d1aa97c29d04514ef622793bcaa53037404052f988aa0f7a7b8d2f91e3e3dc411c8f54a5f34be4123823d1e7d4be678882411e09216642c92f8aa4b03e42b8551f8a62202aa8ec4ff20ad545e00f808a8abf080c0ff8b248087010c134855f1f51545697580d8a9df00f4a77550f84960212a86c03d00fd542611a823105d2422aa7ec03901490536082814c9d6704140b94eb19d660fc475854f98a0e0622155c773055553d61dc8031026953be122807ca9cf090c2da86d6a9cb133c27a54dd881a0f62a6cc03900fd53562299488a96b006ca5a54c78396056aa5ac0310771427e04b828f04c6427aa58c7a50e0d107e07a841ea95307bc11754a7809e04ea99ac45b07120f82407c5b3266a1d5440785eea94747e41e6949b801a004c10d54258492355a9abc38329a5167e032806705b50a0616d859f00ca0a028c0c5330aa2148a791c12b26ad0aa6791863905513c8e791868e965b04b42989424919b2cfc5968b49119a234455085e10bce17ac5a28b43166219949e0860507260eb48c08b3d16964d242988e491451525e21f846c965b2cfc550949729362cb491f8b1c965b525ca4d850326264c245968b4aa9372cc42f185e9168a3ce45a14b2da92e2cf424186550d022d142ee8221168618149bc85a7072607e4596812b13351d863b0948a965b0aec16787790f021e143e8904709662cb42958314a92f13fc82b8681168a2a842f18b310a0245b434b8b450cae19542ee90491685521e02f9405045a0842a3ac53908f24dda3f6c66d0c1a1afa1c8c65b0a46149c1c894d28b3f0b5c16d81b502990b1e2cf82c68a9315240b987330fd9518e3058f0ea877)) (q (ReplayFast.packedGroup 6 0x3640bc830f1a4e342c681824902ca23fe4c5812d12d123d626f80fd0062006c3578571038223d247cc0e5237d23d633286630cce0c3c0ec8d1f1a06062c07281650e2e0ef468c48c380360acc15888c291b3118c1f048d791ae16cc2da8d3891af344c2d88d10918f138c61348c3a01623ca1ecc2b307c6231c47a83d9118634ec6968d3307ee023c67048c391ea0f644618d311a560fcc1fb8d2f083e3372461c3e311850f661ec88f5118e0f8c3328667076a34b21ecc8d711ea0f8c46c83d919b9236647c840b118e0ac446c48f991ea0f8c3328667076a34c247ac66305620c3c47a84031a4d23d615888d711e7198c1878cda91d7198c1838d2691d300cc00f92c091b3198c1878d210ade347a46bc3e31121231e1f188c707f60ff44488ce4918f0f8c3328667076a0f8c698840911223372461c6650cce0ed245fc011079522e645c8f1f1eaa08ec6f748b99172090c11e8da291733c141248db6916b40ac0e2831c915325f40958a748c27269c5e542ed9d1a0bb46b4823f1d050bb630982411aad028e6ef88a901460bb2458c4a3158d22a66ef8247049208f46da48a387e20f94701489b81e6023a449c3fb1f812246079808c90ff007401983ba90b314c462848478906138c25743218142027c04e8321064a1adc32f8526904b245c44847ef875a495c96e47bb8a7213f491b47b989fa3f2a010c7b9004222d42f3891a8f73199430287b91b9a0c9c1b38ffd0c691ee63028665019e031c72481d88ec3216441246c5805a00a424c46138486092c73c4021804203440168927204a243c1f042198cb219742e6417582be3a3a06fc3f722fd0086010817501be033c063821924b20b747cf832b03b108666ec817582ea037c1824175819e037c04f809d25de0d5434c86590649037e0679079013e02746e683451dfe196442340a38486092c1248f028043028c46382490496090c0638019013e00ac04e80df00422f9c10c82b704223c0c1718f108043028c46382430492037c06880cf0042031c00c802b2a2a0c1c5e18f051c3e0adc10b87610d8a373a06fc09d28c237341a288eb0666259c15d86772029028e05180df02ea249c30286830c6a0d7e2b7905684cf16d47074219813e027410c417581be031c04f809d02ea0adc10cc2c1205505d606f809d28c1037e05180df01a2033c01080c72a2a1b1430940df84ce028c06f80c70032027c015809d056e18146e6835f0646084432e85a681bf099c10c809f013a05d46e7834520560d8c06f86590d3225820bac0a30c1208640688761245219fc0ba862301be38123b0c09b013e23ac4b088c70cf6088415d8dcf06520ccc14582d703f21d82133c21901461eec3dc87ef068a099a3dcc09b013e18243dc4267803200ac10882672a3623723f7c7ef0f76033c04f809d06aa3bfc06f865912c2211e1b286988fdf1eec051802b045e1b16067809f013a4d1c36286851dfd099e04d809f117e099c6a282631a91099e13282671b411eee3dd80a312c61a84475809f013a0c941908dcf0cbe197435a86b70656237465f85a7114618044a881f90a5e33623ddc0a30f764fc498486050ac618d23ddc0a301a21eec31186050c5d037e0688623005608cc06f95768f7718143dd40df8b6a037a3ddc5810d02174c84c93988f730ca414446c58cb2472a309c09f013a0c9482586128c3338ac2ca8e36867f14cc29340a3814608660638019201505c604f809d069e2f9a051c171014622c400c809f00560274160902b04320cfc2da861911ae4b441188d9c8c3322c42da80190056086405185dd005608c445482071b390cfe00c802b013e0274160902b0432498c063895511b2081c11888c3056e0bb64498d9c82e3028c45880cf00520064015817101be16d4474887f02ba230c10b833f029208f46b640df81a2188c0158233014236fc04f80de82e300ac11980a1013e05c41768dbf01bf037c6e485b112bd0bb635d80cf014200a404f85b512aa23a419f815d05da21fc0a48d711afa361c14b844706f617cc30c949f24d90cfe2da893e82e305c42da8955127e16d447480cf0142026c014809f02ba0bb443f81491a8235c46be844706f60f343d790d3214e1f0c37182411ae618a46bf80e108d905c60158233019e00a40b888e9127e05746b7814910fd0bb62f488c282e300a4067802b046605c40ae8d6e82e300ac11986bb05da37143658171099e15946e14171813e36cc04e8d891b720a640d78105014236fc35d80cf018e1b141f193e70f521eb4399878b02e20cfc0c5835703b11b1647f85db12750bb604e8d89035e02846df837b088e00b400c84d30a1a15343f790d307960f8c1f483b91b7505d60158233019e00a40ba867f12c205744a385b50b6235bc6e484d30d8a37120bac659019e027c04e8eff0649037e6d985f31b91028e067809f013a351c05180df0cb21a2477f40df8f761ee406f80a30666351c2d788b1019e031c00c809f005602740ba865d1dfe1644493916d20f21a6410b91ab19be40ac15b8d4f05da134c4a1893b11e6226c49c85ff0a5e4322176c0a10122027470a8d991b5e37146ee8447035e35ea0bac0a30056174c17685d30146351c0ba47bb8146351c050809d0a66149c32b865b0cbe174c0baccdf2af21a644ac88c70bd2242a06fc5af11620284016801901be) (q (ReplayFast.packedGroup 6 0x389a682c0f124fe34fc6788245007a33e20f9c15d1c4d021e0f38e2b03e6021a141ce2f1c5638c414182631a1107ce0f981ef1c5e07e406680f31c620a0c1318d050822390c2d486191a13091c5534d0580664092681c1bf1c1533f61b78e32901b006c04445ed86ea33c422080210bda33dc71880e7101a0f2c67e845f1c76525c9118eec99fb03c4035916301b2389c0e09310901b0dd44064cfb8492091c69f8cf71c6133e6072808099ef38cc6798e3f201238dc8ab8e2b0bda01ac0108f0b1c820dd4678844119ce0dbc70581bd1c4e134c1e5880d8f521e7c77645ed99e638fc8048e3706ea33c472285ef0b6249b471887af22ae203430c85ed0d1644347194cf381e20f0423484df19e610840464cf380a64032678c3f107da0f9469f8cef9c7e402471b4ced88be10d486c80330a2e485412f4ceb84c645a2672c2e71c65338632f865719ce16bc2d894f31c710e3e22e838e99bf0b8c7194cdd8822023a18bc31706223e8a66dc097278933661208e429997039c14f823f07e24ef265fc1c11c81328698d8e3a978716cc120896b150b025c04a899d9c5e25b618d8e2892d70a44033821b0ede076c0f082611c5e0c4418d8317218923d62d9895d11e9257e71e85af052225743848441088a110c71c8e4512b239024aec001001642aa4acc5af0382118403885c91c5a390c1488241004247c406c8e3d01e234fc204895d1c76256480c495d813210fc384495981e21594215838129a525467139283215d1fd671382f102b917be2f7824b048e34fc3bbd15b1c5517be2d883ef01ce11042f79001079917be07383ef088224cc1ba8e370026001c14a80e70eee0ab413085b107de1bd43a787f50102089c2f78d3f1c5a163402991611c56098c7778e2e8eef0fbc07384410eed246e22793151c89245e8f38e2891e706b40ad48eba9724994a1448e991d237fc1f88fb091d30f941f58e1891af180c5a548c3a772439499048b5865222d2422c98313e111c62388125025628aa238c99d025a25aa1ecc0e522f2525a052c2b1014a23cc3328663056211c418383d91236402431d915b127e23a44758d0f0b2a08f457143d98562198c2388307211e34141ec8d0300d62a1426784cd1a36348c0e0884488e3198c158830f07b2199433382b11a06455c68584711a4240244748d270b2a313c09589da88e30f64681806b08e22a1488a864d0ca6341417d84cf099a06fc68d8d23108b118446143d988e20f62383c463255e172401983e087b3199ca5340a58cc60ac418780a504e6026c38384710cce0ac446b89171a2a4454682895107b211e442243d982be00f43578d1f01ca0f64690857111f24a5c22080711a3525460af803d087a11dc68f80e511f234841ecc0630aca348c22189510de20f624a8cd23036e03fc04b871d0f663bdc2a08299052e0a6c9b38d1b1a2e34a44a1c4632535235e0d08954908b19943338d27076a4ac468c43d98cca199ca86923107c60ed468c40a58562257c1ec80a505660ac413088450316198c333830f0272235c48b40a5928603941ec8707007a198c15982b104c20c3c4af8951014a1c0437a80810492349a4a8c663061e199c0c581d90272245c0af81bd1a09250e1ec8707007a198c33382b104c2250c187895f1a3e037469382492a521bcc37f80a5031604e44b6891692870f64331866705660ac4130830f12be21140c589430272245a4a1ccef108a062c46bc18d28023422383c3d912860ac44af88d712a2199495c847105660ac4130870691d3198c4ac470781ca198c333910110561c1c187927d122e1f140af846d1a0a10f48b148d787b2250c4a8827111d22f0c67b88d728e233d246bc62919fa09c43278cfb19da199495c864d0be632844178cf30b9a16c4955895d11ae11d44614ca199fa1abc3268651037606fc0e08ceb0a461b3c6788cf90d7a14346654bc3856211c44a88bc304c22f2e06e91009787198c333830f24fa245c68f896d82ca259e2b78d2092bf198c1878cee92b30c3c68c495580aa04f24a8c2b1127d250e158827b127f198ca2548d78cca198c46b8c4115ae179c61b48f5853e090c38448c38cca1ac41598607227244ec04d92ba88e3198c158830f11ea230c00d82b308e2037489b8cee88e3008c014893f227223d44618665261a342c01e82610062006c21e86650cce04e48ed818b19de11dc0528d1f0e0e1f1423883e307fa0eec68c493f918619949868d0b007a23d40838d05004600a4017864d0ca6199c13080d70272062c94d81a105f6345c677822f01ba0294687870104760b543a78f8e91eb008c014802f0c9a194c331865105660ac4187891712a2250c08c8d0511ea03640bc81c505f6345c117896d05aa343a47ac8c30562198c1878665261a342c47a8d210ade00c400d8667127e0eec68c92b11a4d250e08781bd004600a489c843d0562198c1878d09118623d4690856f1a3e039403180fd0d5e193435882b31285254646182b10cc60c3c48b88f51a4215bc68f80e500c603f401180290d5e193435882b302be34140879163037a342421e894383b215940c58f77035609cc68a91ab216a345a49fc8c300e600c400d86650cce181c49f83bd084924fe231862c9237198c9f149178cc60c3c68148f59186199498680230052194c33186670ca20acc15888f508ee) (ReplayFast.packedGroup 6 0xb9e1f291a085c301dc71e8441029e38b414181bb038206fc69f8e291c8238d407284d3109101de4278e43029e38b412181bd037606fc7138e291c6a0b5403b82e721fe1c948108005214e1bdc1f985af2a5d01de17080e31c6201dc3148e4485c335040a78e2d048606b41708e390b6a0fdca5188c3853a06fc71a42e1829e38b41218d41035a339c6a18e3b013235144618077028239140df8e3519e6389c9f6803105c238ca679c29d05aa1d2c2d792909187350c71d8099029e38b412181c11c8235040d680d7118639140e28e3f19e644746a3cee51c6d33ce0a78e2d00ce06b43788cf3254907160a78e2d04860704720840b038935166a18e3b0132053c7168243038239046a083e3082638fc0a081c5810a1bc437a871d254238d40e481c51c4e38a4266927927b9350e0a78e2d048635040d6901907c6104c2068e37007e23d47228d3919e70a446794d398282053c7168067035a427404a8e290386071469c48f584860a7c47a4d4181ae0704720844d089238e471d8389086934e64a88e3499fb4cd471d4ce18d6618d265fc0e3109f021c69f43f380fa020c072840307ee38f471b8ffb1c710b9e0de81bb1c4e42e4714414f829e0fcc719414f810e053a0f8ccdf1c69053e0f88e451c4e34fc03b814e83e3389c0f8822f255e0b4c71c80871a7e38cc0dd81c1037e49e47208e35230e1c7c39390bf0f620b9c0ed81e703de38ac71793b904c2098c9548e3085cf08c495785af1c72390c22683f70f15053e0df8e35038239040dd8e2905ce07c4118822f029e16bc1698e4521721c943f8884e83e306fc0dd81f103de0c9230cc74701150b9e30c8e2701960b9c69f900b003a339411742e78c32389c7198ce105ce426230cccbf05a6021c69f861900ee01ec7228ce1037607040f392ab24f2390495785af1c72461c269844d0e4e1ec41e84cbf819608bc00e81e72016338469f46199c8634fc0d68ce7038209247208e2b1c66426417382e305be0b4c1748e271c6a06ec714927921721c7c39287330f1a4c8c0bb912b1c76141ca268e44829f08c472192af1c7208bc16985af035a032c65f86191a7e0fdc0e08e41089a339471384d30f16408c0a746199c86402c8048051240e18644c74cbf9c7e32fc9578e3909962632670ce2b0492390a0a0c1bd250501de7218e33028238b403b8e2707e70b9c1f9481d889e11142258e391c7a38ec3c7c413203105062d982430282185e0de8e2682830a7c0e081bf1c8238d416a82290eaa1e3c4274077837e38d40e08e410d7a114471981412506182c032861701ca01e471e8e430da6338467e881d21a61e2c03b8adb082638e23c5c4d307a1185e0df8e350542070472086bd08a206ec7148095035a0314389878b0f1e185c2d7823525660b4c9468e2e99fb06fc71a82a10382390435e84510c2e338606b8ce70b5e3384a844cfb801a38bc1e985af256533dea5480971c5d33ce3148e3099df0b4c11748c380c60a7c2d9821b0f660014ab346d580e2008406c463ba8d238ea2f8c0e50e1917b607b8e3087e708bc017815882ab03dc8b1408787e6021c71c82831c8617b471f8cf31c7a2144719915b201a186400e801b02aa389c2678231240e2bf21f9ce330be2389c0438e390506350471a8e43004201ac8ad900d07e638ac30c801d048e33ec7188e3d0c7618a420f91f104620ba47228e3f1c821b547db84cf0d7a32e2043c2831c8603c40438e3322b602347158417048e38c431d836f05d2415c1874087810e17c61418ce5211d021e721806b01e2021c72081c10042118406c40879c4e021c1418d411c6a391435e853f0bda38fc26685f0810f0a0c04392ae8be30a0c6a080870462172c36a8b0287e7402471f805301e2022c42884111c7a33cc71c42839c5a390c07882831c8a0fcc7189157011a402c71583e300a608f42f843f387e638e4721824101e202348ad83e3082238ac2f8c619101d0a0e7168e4301e2230c71883f31c7234e4046915b08221864a64828287e7390c12085ed1c7e33cc71e88511c6e0dd41f985b5052203c4805915b006e38ac30c81dd0be117b672180f1083e02348ad8e3d082e38ac2f68e389187390c07888c3083e023471e841719ee38e2461ce2d19fa230c1b7836719dd230e67e82d31c7e01ac72180211e16390407890590c52098471e8cf71c72118c69c929b01e6458c7178e350376389c0f08e29099a230a67ece3f00d6390c0108f0b1c82423c71384cd19fa416431482611c7a33dc71c84631a724a6c0798e2f1c6a06ec0f082d5118638a2677d1d305ed17b62f68cf319dd350671982e32686403269dc3771dd934e623180f100d6027c97e8e3501b2458c14e81c10376389c72082d524f234e439290a70eee0774112823d1c8534e68ef8e3f082e022400f93ec9a67159c720400f836a019416a87230f56436c3a7800f04551c8e004800b0e4534b671382f11c6931ee0888c7a9a570a3c1318256846f1e9c66f8feb046e38e42d783d107ee390a694ce33221238aa691c0211c8503ce03580f301b1348604b82990f55347e05c80c1088210fc22184451c7238ec7208e4501424cd478589591c61346e14882971c6244fc7174d19870e49d268bce3305ce389a68ace27226638a2689c3e51c6e014c1f180889a230f34684c5b51c85245e0db81b3122e)))) (q (q (ReplayFast.packedGroup 6 0x38e4011802900ee113c2208e4521ba38f218bc02f062e337c11748f58d96457a417c2291c7202f47138095035e03f405d90db099e1c9671f84d308f7159472043179c6a08a471c8023005201dc18b843d08821c9218bc0bd045205bc18b85cb0b82389c0d780951c72019405d80fd0062006c0118029005e01dc67390e3018a1e348108d13230e390423283410d76156c24b8cb1045d0c5e62482190b9a196c08c4229810e34fc47a85af045202f471380bb0062008c0148d1b1c5a0b5471a8317016e06dc0d781451c8238a4230831b253638bc71881e1047e089c85b86f119e50c5e68d8e2d010e34fc1f98029017a389c11482d51c6a02ec47a85af08f601dc4b68e31105e38f40e28cdb1c5e0c6c71480950436077418b8e2a92db02ec65f847b11ea16bc0438d3f047e336c71780bd1c4e08a416a8e3512d602544b64d1b9a2608a2650c22f1c5911ee011847b1a3e38f223dc031087a409423d843d004600a403b80d891eb00c447a83e087b300fc1ec8ca09a2b0c6c71748f584520b4c05e8e27006200bc21e846108aa118c1198e411c7a391471681b7038a0f741f1808711ea34fa114c0bd1c4e019405d8031045210f4230845b08aa390471d8e3d036e02640e287130f8a34541ee83e3292d345611484611c8202f4713843d036e115471e81c50176116c71d809900ca1c4c3e280cd00360f5c0458d3f224a390a114c031204a02f41f1822920421bdc0438d3f1a2a38c468d9283081e33f667e8e369a3732fca878e4285e3104c20692831c86447471b42e5847e098c002822484530f8c03b8d1b016e030468a8e31010e34fc1788e2d047e08a493f82e4845302ec01883e10b5e08a48dd87549a3734e471a83e3017a389c05d80fd0062008c014814b010e0f8469f85af2506104c71e8e432536071468f8d1a9a730f8c05e8e27017603f40188023036a052c1f085af010e34fc94184131c7a390c68f81c51a2a346e68d8e2d0b9317243194d1b848625743a54d15804600a403b914685e300a4011807701b202f4713802f19ce06dc0d78e411c5247cc08a82f10461344e0178cee9a2334fc67ecf751c851dde65f85b71af61dda47ac8f51c8533ce04283e320491b5603b82e58daa390a05ec023005201dc17280d9017a391407c815523ba38c2672ce3b0b5e4cd2479c1771093141c21d45c399e24ef469f40bd8b860b9408981110062339c31185af0b7e38e405e84351c7502f64248029004601dc17280d901b602f471680bb088e021c93f8cf10dae34fa2e1c029004601dc17280d901b6170c71a80bd1c5a019c0878e29012a02ec07e80310d9639040d984351c76112406287372645212601482e5017a38b43b7c8491c850b9617280cd0b8638d405e8e2d021e044c0e285cb1c7a115c22985290ede38a40e28e3d08a638ec22b8e410a1a115472285d11c5a071471e84551c7216dc583476f87e634fc8518e3285cb170c71a876f1c660b94479476f8ede1174059476f821e38a404a80bb087a02f47168067018a1cdc3b78e450f56434c06680fd003638ec9918e4108c2115c71c8e3d0b6e0dec89883cd1a7e0f8c045476f81fa119422f876f1c81230e21d8e3a909301dc12082431c6203cc69f476fa64638ea392d27f01b1172e011802900ee036c0e280d908b238f22e1c10f0666044401782f5864a4cec12f40bd99ca02f2178c5c30b96198214cc02f046102f6017822e817702ec017822f017602f472282a103e107d614c8150817b02ec07e802f017a1164231846508be38f471c8e411c761c9411982d319e207d471384d3230e0a6681193e683eb00bc05d87250466339c087811305ea0bc471a81f505311c9605e84631c72117c71d837b08ca390422c8e3d0176030c07e80310036008c0148ce70b5e390c1f783cd0f521ccca5293230b8e045c71440bd8052008c05d8031003600bc67394a5017a08c42e3c5c10b8d02f601880290046006ca5280bb01fa00bc03b8113092e045c713843b1c5238ec05e85af0b9238e41888d9f22fa3902188d33b1dde0c9205ec2330c460d3c99f8be68177008c014802f00ee38b414882971c6238bc05d913904bd02ee716829f1c8a117c71d84631c720dec2328e4100461c9471e82971c5e0a44718829d1c6a030c05e80bb01fa00c400d8029294a0c6c1888e2926461cd48698fa31c56077436d803d1a7e344c6884725853e391403b84591a351c260db81b31a2918ee0ab8e268c3317cc7174299853238ba30bc4091c850b8622282a10f550a0e03b815684c708fc9ed414f812e098c3b7414181ea023203bc0771a7e05041f182e11c72035c065861880ef050403b8e3d05c238e406b840707fa351c71f414180ee38f40a082e11c7210fc31d414180ee38f40e28141029e38b40d68283037606fc69f8e291c6a025414e870907e7090c72141c581ca213a0a0c5af05c238e40a08d3f038a10447218e3707e60b8471c933500ee38f40a78e2d00ce06b471d837708d61f0c3df87a10f663bb414b82911c5638bc71881e904e2097a0e2c2e11c72035c1ef41418b5e0b8471c80771c7a053c7168067035a07140a092511c7602647ff41c5829e230c71641418b5e053c71686171c7e05047218243038a000469c461785c238e40a78e2d035a103c7218e37048600fc38683f3813233f2170c2e10c2d) (ReplayFast.packedGroup 6 0x390c2da891d109a34ca0f8c54d000638b414880871a7e08fc65f83f10882342436b41e580c61ecc3d5870d231a1bc43a78005010a0524112414f85aa18ea001c06f00ee000c71e90c71c7607940a78e3883cb000c71e806f00ee11540f2414f800638f40378077029e390422b81e59a4603620a7c0031c7a01bc721854d010e34fc03b802101b2116472285b1052a1c2436e400380de153415180871a7e01dc72180210496102406c85c303e238e42f78e45029e119422f82331c8238ec16981e51a2e134c0fa93e700061ec437d84d48b87390c2a684690546170c2e48e388b8716bc21e80871a7e10242a685ef1c8a117c71d913121a61f0ca98454d853238c226ac3f119f10f4e203932e841708ec0ee803d19f2082c3a486f8879b422c118431787ee1b5a14cc07719ce44d4719428380a6402a12cc381071238dc71d83fb292d08a6028910e8437117c07941c588820f948b8414f9c8a11947208069038a10f40f381ef1c5638bc147814f03ca245a0f8ce31197e118c22d8e451c7608c40f381ef1c5638bc123825883cb06dc0dc8d2c8233003403b84cf0fe9045e11f8291197e003403b86f50e9e0214172928305a6057208ac469047e32fc4af40bd9c4e06d44a840bb801a0a0a007c3f724d9003601882291c720464714800d087a113422381f11c810036011802900ee0034720800f1c8a119406c927f0436003c72281e5001a390408a8317022e38b41148e39017a389c03280bb004600a40438f0b19e234fc718918d05321ebc3d890a70df60b940a28084853308a471c8cf1001e39140068e41062e119408c8e2900624f9c0f8421b801e391408b8e2d001a39040118029010e3c2c69f823f1c61003e14c800d1c82008c08c8e29043638c48b38e3d062e02f471381171c5a045405d82291c7216dc0078e350052021c94b836719e234fc22e8f1d254e08ec71d87af1c561fc413886190c290a660068e4100460464714821b1c62459c71e82291c72045c71681150176021c2e1421b845238e408b8e2d001a39040118029010e47c469f8ccb1c7907c610d8e3a822f0c5c08b82291c7202f471380fd005e021c69f83f1053216bc1e887ad204208bc169931903e10c5e0068e41045238e405e8e27099e159471f422b88ba086e28e843a822f00347208023005247c471e4115804600a403b80db038a036422b8e3c801b00bc10d8e2d19de086c716800d017a389c0db82291c72134c08c8e29017603f408a90db012e345208ac02f0229003610d8e2d005e08ac006811599e616bc118400d9c6a045c1148e3901fa02f4713822b230e1c9c3d8821b1c5a06dc26981191c52045405d802f21b600341e985af03ca08cc72282fb0d0e1af44a44117845238e407e80bd1c4e08ac8c387270f621c8410d8e2d036e134c03280bb022e436c6908cfa822f0464714811719ce54242d78cf28457086c6898e2c843702f4713822b05aa086c71a422b845238e41158e450b6e02f471381b709a602ec07e8cf30e46436a10dc21b1c6208ac29f807705a638cc1b18355050a0c32115c21b1c6202f471381b7045238e426981191c5202ec07e80770b96079486d82d51c6a0d9c07b817d03b1079608c8e29006202640f28e3a8437213c65f80bd1c4e06dc1148e3909a602ec11f819d9a1206720f2c45f030e10ea0ced1f929360f4a08cc2291c7202f47138065017602540d783171c5a0f3471881e5197e16bc08c8e4109a6113438987b10f160f4c1f1801306ea086c71b823f1e6e34fa08cc3cd03ca0c5c05e816f189208a471c8119088e38ec48d85d282330464722819d1c6a1b2c01483cd1c62008c03b8cbf0456036405e8e27035e025403280bb01fa1c2c39981770a0e457a0cec3cd1c620c5c71680bd1c4e0b540ce43cd82323914011802900ee172c8a3822b8232391405e8e27035e02541148e3900ca02ec21e845f08ca11643898e3b1c8238f43d883cc83cb046472280bd1c4e06bc04a82291c72019405d8e31197e08ac38987b103ca117c23284591c76390471e83cd86f6134c67883ca83cb08a471c80bd1c4e01dc08c8e451c62079418b8e2d05aa38d41e68e4109a600a401180d9197e06bc05d809500ca08ac38987f300622f6c35d854d0a0e143446143cd8052008c99680d8845702f471383171c5a079416a8e35023239141148e39004600a403b843d089a03649968e4083cb38c40ceccbf12da20ba08cc2291c720c5c71685b7017a389c07e8023005201dc08c80db038a036471e845708a639046cf8e3a823308a471c844f062e38b42db80bd1c4e06bc04a80650176438c38990a70f62079408c8e3119b21ddc0ce8d3f002600141e981492139046605e8e27062e38b40f28e3305aa38d41148e39089e06bc05d809500ca438c3f881190b6e01dc42f41e5845238e422780bd1c4e06bc05d809500ca1c4c3d890e3214e0c5c71685b701fa43043a5822b19b2004c0ee8e31079a38ac1f1807b200634fa08cc2291c72113c18b8e2d0b6e02f40b78e27035e025403280bb01fa008c014807719d20b4c1628119090233cc87187132182436c3a590a70f62134c26a8cd904563904718801303ba07948a983cd0eae38f403d83ef04a133ce1148e39017a389c07e8023005201dc06d81c501b238f422b84531c8247bc71d4317805e0c5c118496d8452)) (q (ReplayFast.packedGroup 6 0x38cc1719154800b021c69f80051c56077400180db001202f400586f1216e0894006875f053238c46958e2f044e02ec7138a850636088c0d78e28801b001471581dd017a002c37890b7044a002400180db010e34fc0318145150a1eca005c0051c56021c69f803d017a02ec00180db019a01f4941927f03e613540058e36800b02f400180c9010e34fc006811524fe045c37881f31c6e00143aa874f214e1ec403b8097013238bc6458e3a80ef021c69f80030176389c93f81f31c6e4a0c06d80630f564c7c18b8e4126fe38e41f8918b09a9001605e80030176389c0438d3f022a49fc08b86f103e638dc02f80050f7e03dc71880092506036c11382250b5e05140a480771c8638e45e18259081e0f6c7224005810e34fc0f98e3700060324063800d03b6001401a84d5070238e208bc009010e34fc05d8e27022a02f400180db00c642dc54287b3028a06bc850899c822b02f400180db053238c408b8357055e02f400180db010e34fc03e814b0002045208bc2991c6202f400480bb1c4e000c0438d3f150a04540d781b71c52390493f814b0de242dc08b8e39199639140e682d32142345208bc0030176389c93f81b71c8206bc71480bd019a032406380871a7e003408b819d07b238da0cec05f070200d40ed82270b5e460a08bc0030176389c93f81b71c82021c69f83fd080e045c71b414b800602ec713927f036e390406d80871a7e48c40428e3719e2101c71c8117a6fe38fa08ac2991c6202f405d8e270006036c06680871a7e018c3d987ab213a2e14378874f000a021411383e3078e16bc1ef8e38817b000c06680c70edd002e7728e388013000c2f68009010e34fc0058245047e052c71581e71c59002e00180db010e34fc03180bb1c4e38d40da800b0f561d3c3d986f1019a045471b80bd1c5a0b549ca874b05ca045c2d7807509aa460c71c40bd8012021c69f80bd007a426471540bd801202ec7138e35036a021c69f80630006036c00587b30de249fc84c81e11c55002e0048e350176389c00180c9001a025c04c800b1c5e38ec05e8e2b03d250ec71b814b022a1bc485b819d213238b20cec2d50449052e0438d3f047e328208ac003010e34fc0f9927e817b002405d8e271c6a021c69f8245017a38b416a88ac817b33dc004ce35000602f47168115033a38dc93f800d012e38bc0f780991c76000c064943b1c56002400082d30176389c0da80db019a021c69f82991c62052c94181e10de21c747728e39230e11ea0f0c0871a7e091400180db0c2e02020a5c14b215a53ba0cec0030bda045404c8e3b012e38bc00180db010e34fc0ce86f90eea390c12582ad04c24e420cec0871a21045605d8e27036a000c06d80871a7e018c3d986f1022e0a6408a8cfd1c61045e93f8002822b02ec71381b5010e34fc00180db0192031c0068ce7053238c471982df05d20454715803d048a185c386411583ce346205ec0bb1c4e38d40da800301b6021c69f80bd07e64e5205ec2d30176389c71a81b50006036c06680871a7e4a0c93f80f71c6208fc05e8e371dca38e41f881e50002002c8e68262817b00fc0f983fd0e1a1bc400590b7044901de00180db0339000e0f88e39017a000c23087091c81000e05e80871a7e02ec71381b71c82000c2b29282800707c471c80871a7e15340018e2d047e01dc038913b1c5e0a4465f81150de21be485b87750dc60ab467585af04c238ac84883e0822b045471e81f11c72021c69f854d000638b411f8cbf03e6021471b83e3232102f608a8e3d017a07c471c854d000638b414880871a7e08fc65f81171c6e00fc1fe870d12ba0264672411783c238bc04f80bd03e238e4038854d000638b414880871a7e32fc03180770702045c3d580991c76116c06c414f87c6406208bc1f11c72045c8128117017a07c471c80871a7e15340018e2d047e32fc22d8e3b01320f742d7814f12d638d20f0c1151c7a02f40f88e390a9a000c7168291010e34fc11f8cbf00c6025c0f08cdb255a1eac2d787650dea07cc71b8381022e49441ed8e3b1c8a17cc12d4117810e34fc2a680031c5a08fc08a8e3d0dea07cc71b81f11c720f8c207811683e700fc1fe8cf8829f02f42a680031c5a0a440438d3f047e32fc0068077029e1d2a08ac1f11c72115436a40bd83e238e4038854d000638b40438d3f047e32fc03b843d01760454941913b1c5e02f471e81f505e239147fd8e37007e01f43788e43216e16cc37140bd83e639042a680031c5a0a4465f80871a7e08fc05d8115017a38d40f88e3900e2111421f8e451c7602848d142f180ee07c471c807103ea39142258e3b087a15340018e2d197e021c69f823f017644ec71785af0dc6406485b86f105e107d60f98e410a9a000c7168291197e021c69f823f0176045405e8e3503e238e40388d23234507ce0f88e3900e201dc0f9411583e238e40388077022a39040f9c443089238f48638e3a822b207472280c103e238e42a68cbf26fe38dc08a8e3d082625649484115810e34fc06081f11c7215340018e2d087e0ff471d8115266907c60fa80c103e10516169800d00ee05140f94317801a01dc0a3863a83eb000c7168d09010e34fc2a6823f052232fc18b8e4283e307c471e854d000638b414880871a7e08fc65f81f50b5e390c18b844d1a6507d60f88e3d0a9a000c71680871a7e) (q (ReplayFast.packedGroup 6 0x1efc2088e911d3a019c0568e87052250bc13082291cc607cc0498085000507ce03384430452398c00681f31d1e0c6c7424229812a41c2056c02100e2110c03380ad0452398c0d987b3053a0a7c74789431d3d08a605680f100e2110c0dd81f31d0a08a489d8e6908b634ec74a41f380ce0a5c85087b305a606dc8f38e5a815b025c04980951d0a000c7318273010b0134056400180023a1c07b8d5b01ca110c1f1846b19ce1f0c73486f5010a07cc4b58e91000609ec8f140859ab6090c74e40019ab60394221806707c608fc1488ce90f861efc37a874f04c602140f982e500023a4416987b3081e06cc73191e703e133a622183e308d932a674b844307c63a4c6748d5b01ca32a4743829129ce3a72654c0e508860f8c23680670f861f043df90d30f6a33ac2698e5b222a00a40878e63012a06cc3d9829f02aa3a7c22f8ca91d2933ae1f18ceb07a133a67498e9708860f8c67490d30f8611ac0708751000533a62218ce91d220714675c5b51d3933a61f1841d1d323a74265910299cf00f411d93e099cb13340a64cdf982231441cd8c6e936b15cc10189b499b70d14193831c99b33f747f29448963702cc4ac4a2780a60ef24cccb3313322c6c38b8a26936731542988a6a935726ac66c89b309c626b266cc4e509e22ee24d5c9ab174613ac5d6428f812e0a3c3d54ccba8da0b320fbd0df03ed083e304820f041a0ea265fc6590cba173a5bacb7516e218046684cad846e4f4a650c551260929ee0668a4581ae07624dac5dd0b39260e52281251369083e10785a4908b260c422812514f5322e018801f0279312662485e70bd62f52624cfd9158d083e910820f0b592fd6112812d13cd2f0ea9281d893df0d6c3c987950ef620d490f498193020494aad498193de04b44c04bbb8cba0f325c2cbdd165a291a5becb2d16f92d1ea5a84c695b74c5429042cfa58e0b3a3c5c6710cd62eea3b7c5350f1503e607c876e8e9319cc3a442d5858a0b52451c3ef114524e60178938854b1634152481f8d3e207a48dc91b0f112a162989210949308fc951499d888e4e1a3dec5390f790b9e22082e684eb09d4839421b8142086a4b6c0dd29b125ae01c952892bf0584a0c495d8996502a2c1c02d0b05245e303891692b314d490e43db83320f6a077c0ef1d752546195905c9273006c5a349378c064dea48dd34b2a55160e00c8582922f0cb477944678d8e119a2c4c32720a915662ac949285870b0c2c448e98bca516a461c0eb1d7522b607593b683d7016c0f548a9826a04e402e934e829b06bc0a6471184ca53f235ec05907060ee20dcc1b90d7a1c4242fc6050c3a0f5ca0741e183c223a41fa83ed07ce37f20f0c1e110be10041fc8e0690bf3e942038df883c307847d3484f8a7213fc2b8484d8c0e551a16bc78705ad20be11892ab0b0a169a40ec62d213253742e847fb856a1814aaa47f58c360d2231dc607056218ec77947f18856460c21447c7a682527487d47bd89fe130a3d7c68726160b041a7943e8f174d3ca6a921c8287051c0a190b28eef15cca8147758cca4dca3b7c45925311d7e27587fa8dd714c409386eb108d1d5e333925c8eab178c1108f6283c307847e041e5865a07923a5c12d26dd1d262bc860d0b7514de19585370302449a392c4790a091b1e39284e70d8d1c9639284eb09e23062392c9c709c62722391d5570c691c660a482da8e2f052418b4713a8de4982385c6832a390f361e682fc8e1313fc80247038ce243c2127c759049d1be610186ca8dc70c9caa246dd900e540a36bc045073e52c405346cb8f8e1aac3fe87830d951b5630182070ff21dec365d5530b3518fe032806302d518ee10982170c0e445a310c4eb11f9186632e82c505860ea49bc4617824a04ac52446158d0a155431086cc8be3176433690d68bdb17b457145ef871a40922f6cfa115b9175e454812d024a27aa114c2710451172e22684cb07961726aa884f481731ea437983cb017201fa2e1c2490b2a020c9b083a28a9b040438b447b853a08ec2f841ab80b6015c0d5444b8f3618fc2cc4087865a021a1f9c10903110f6e08483d98376062218bc12502ce541496942f18406179c2eb42eb95b6179c61e42e988be4caa156c203055a0b4216ad46124c60d0c08792b306010abe30382b10c690966797866f0cda24dc656893904b2474465542598cde09647a285ff195d0ab696b859c85334ed418e425b8c0e18d212cc66f15f508de018801f02690896095812514e1088e050845d252907de35a837083eb3b6c74b815f1bd107c66f581f11cb605946ba41f182c605846ad41ef8cae197c17d41e585620dc20f0c8e907fa38220e6d13305f5067615d915c8297196c9bc4145891207da08cc719025d045e80d92da822b182c9a640c38aea4eaa05ecbf5299902ee15d8f2310663f82043c607235101f6195866705d501de32e865505f1003622181b90f65001e22180e10a1a05cc39d87370f7a1c0c2178007014d002e286914e8013079c955821329e24f02002c0591e19000e002800301ee38c41498e35051e38bc14a8e45052238b406180bb1c4e021c69f80091c72002c378823702321c92005c00301ee38c40048e39000a0a4c71a82911c5a34146944009800a0a4c71a828f1c5e0a5472282911c5a337c7f54005800603240028d1f24fd00160028e2d0012) (ReplayFast.packedGroup 6 0x35608d80270a6a123c03086a70d4a035480c85510c9646042ac946722662f0c26f83091a3a349468384d31fde30b206ac0270aa22562038c0010aa24b140aa806c80df2e2c52b9383183101b62a886cc80c31a8435180610aa230ca035c3450f11018601280278d421a8c6194025a922193432b83450da60c9c9be94730a6633b42904023837606640ec401786ce340a005cc7b02ad0006012800b000201bc036806b026e0c0c00b8875296e219c487886b0046009c2678ebd1ade092476940278002002c09b8303002e52dc487886b10ce009c012806f00d6370c78482491ecd008e012807100de01ac7838dbd04923d8a00bc0270002002c09b83030046005c82b868101aa04ec470806111c604ac67840d58016009c00090570cae008c00b8ce71f9501860138001001604dc181802500de01b40358023002e126c272813b01aa0754051886111563972013c13700c20004005830300de01b401180170a0613fc43688fb17f64ec446f813b0256052472f4025804a005c0058211042e2d5c013806100de01ac437853926be21841b1890310fa230428180d505d90d8e00580270a72009400b8217042221bc430935f06c601c403783690a063ab474085b51d690da603088f6826f0da400584ff026d0da6005869d00c211ec43643638002002c26f86630046005c01280610422085c013832d10de14e409a8363084e21b21b1c00b16ae000426f907526c622dc27288e2826f401400540d5800201b4035836f03e1034e31b8641256d002e459800b1212034c00580d50a7204dc037806b0616009c45c4215865a1dd209bc0d300160354037806d026e0bdc29c8001004e008c00b8215111e04d4092836f084908560ea8000826f0d0c00040d5a7e613c4030800111fa3dcc41987cb101e075444740d3801652da013c017004a3414108400b800211e41578479002e00941b486b30b46157400588ed0422000406a806f00d63c84a6688b90caa407c1b186d08017008c1b484790a72168c2ae853b0a66034c7098017004e009410a8023026e035421d807100da21844698e571cda39bc730800b1ce91096037806b19f610946ab82391ab1109611d82451cf10da623c800100e201bc0358027002e009410888ed0a3e22e4212836924925502682c001065a005c01291ed26e933f6092908099f701bc0358e651aaa08fc7334cf79cf2356411d8e6699e7049c72c4cef877e02c2495c1490576421223dd3f300c223f4038806d00d6008c00b813b03e204ac2b2847a91c322dc4958cef11c133c603793631d0133be000806f00da008c00b81491da24d8c673c1d5026923b6035807108f2109428f8027002e492caa048c59daa3a2a064cd6f047235b2000c025002e2314000806f00d6032415b821101452326a8e84ff0cae3f2a462c8c501a6029470548c58c0e0004037806b002e009405191ed0c6a034c06481d906623ff2457c32b275d188630495468003018445780010c42140c462462199ce0184310934b19dd18866738cf11192339c030851f121252dc481862100de01c42e8860b00c223b466c8bf32672237a678c06122da33be28f890299cf339c98488c901a6339c98490570d060d5403088ed00e201bc036851f296e237c47e833902923b2477185b51dcd339e00088c492470aec64c4001a20a0002486c573055921be198860916c1217605b807e8b4701c40358428884f01c40358027002e10a42138ffd0b460ef2094c0e3221500064378ce700da01ac01180170252126c09d81f10ade000223dce5b1d26134c74d400180da01ac00b8023093604ec0f8856500de04ac0008e7a8253339c1f188ed00e201bc036806b0046005c4868923027621740f884df0ade07d44958fe1106620f43bd879706b60ccc17b88e125a64e140a4833702523b646ba8ec7088211ea491cce709fa339c28fc07100d6147a486c90d1245339e486890900c223b4a5b8cef11be18847ee883d0f2e4e141ae81f90546339a677c06d00de0bdc199806121ea23f2486d2591219339e037806b1b2d243634e80d325de0d5447692ef00e201bc03088df121a0ce467386990d0254cc4814ceb8a724dda674c5390ae1339e037806d2a9533361228dc28387043c8f381c3261d2c4e5898ce7199a17a46204ce78bc6177461d4b1395b22c3c2ed8b129147228c70e93811f89174e32e86590cbe4c942e948a39f7a228c7064ca9a5664d724a1c60b15a5224e35493f6849b177412648478a7a1322280c6550cae1404824480f8a62049c423478b8d5a18b23a7c09d27fd126629985390931125e3578570892b0fa4449444f9f723f241f28fd088471d2c09682ce838b01141f28375038a55941d043a3889e0f42172c32906390a7e337878a853310fc23590f701510a5e3038286852314e42644273895201241d142638cc2125c24a80348453297c5358a611faa48320f9c1c10ae105d623c842282ab1b4407c857081cf05d46f040ad85320c92042c09f2021000674b8e9b07c632a400084111d3a3a4404280e101ce000c74380ad03e63a1c01080731bda16544078e9f08c605520f9ce9b19523a5c00084171d32396c2668e9d010a038400180e71d0e02b42088e91234e39a42ca94c915f902b611e91a71cd102160008e9d00e60214120823d1bd90216000844307c611ac3e187a10e9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee60f787630dd5086600585f90c0e11e431990b10f16382a0f7ccb90bce2c0a07dc4e709e62632005cc310d1607bc18780fb0582186c17584df0c162fcc199868905f20bec2e08667037a002a07dc0fb019a11dc76040fb986214e433386890c9e48547778c3301f6517a0f7cc31043212440f7861b05d507be61882190772124430e860b0d1607bc29f853900421aec9c688550ef6161c32f82b928a6130a2c3c6670d12171c247915f0ab61c140e543b98d1250141dc907c89231a242e68c37077312441c0925a843314e432d8587185a0ee492d41ef8a721a240108c250ae211dc10c80f9101e458c18782fb03de0b1461681350985086629c857108ee3094344802101b2458c0df830f05f607bc10c94dd24b50c46160935d039b073418845cf8ba2173c230922a918f308461c85e7118d30e656884e3159d30de8cb8c372049193e2e88cbf0b9e193c2c385ef232e30de0668ec098631a2c2338505186103ee35a80fa85d70bac2f585e5162130ce01080d908fe382c31945698d6615a43164c31876a1a2c1878f870bda179c2f58c0e985b54f42614c29a9ee202a612c0f708fe3384a924c218bd617942768af0898f07ac2634c1b89c613ac4f84c198a62533a549c47919d6042c87946eb940a327c3758a9297a72fe42f28bd2982f11542f746418c82240a098c1310215301e2758c068c2b18544074c07890604ac3378f7310661f2c258859528b1164e33792010b264d22180c2c1069e519c18085572266055c192802f267d2f0e27584e313d10b0e298940c826714c42968a86821714cc33384fd247a22a40848391021504c627e8131074e4d3a098c4fd0cce123c5e182c3026604c25ead13306012f0e333848f058654d41d783a7127200d25c9c69f0d42334a167c483025a0b3c2574b5796ae294a1b1c36318112d1e15d938a918f231c60d40d581aa308a59dc17b182d2cae65694d283970b040e581c706220c02212d43d060105ee212817b0b1319fca8e417b82f610945958539004a1624aa481d5166b3f7c0c483f3168d2cae212817b14bb0c9c4e8c6070ead0da61b48c0e82f705ec4e249cf8bc230da0bdc17b084a273c29789d114b230d24e8c4250cce14e490a817b139e14bc52c8c31166a09644e88207251529662a88b1a939f109429c817b0cce273c90a8c1514b22f4c59584eb0cde081c09282d10f0620f434685e7157d296609d8a588fc31f842884a59804e202c864883306663f8418987891851273e212853902f6199c0138bd518762b5c613866f1fc2480488588330ef60494168921504d62cda0bdc17b139e29746038a58939f10943338c0f0a3e296c60a46c38aea1b0a0bdc17b14a610943338c0f0a3e199c1df802705762e4c2758b3b291a1de43c290690666273c3c489d1178631025c9c027232a2cca0bdca53084a199c607832b0a3e137c5c98171261605ec60c4b93972613ac5c54c19866e1c344814c07aada28425fdc393023651125e1c4892ac12e46a9b88a896af14bc6064b558aae1b4256bcc3b139a13ac6134a9f87264e4c9d54a5b89d6302a4e8cc35139613ac61249cf891e192a4e4c207153d24ae33e892a82ab19fc0aa828492e3075c45b45f7825a505a15ac2b50bed2546012868728c24bfc16a8557031124263038ffd055d17de37688b70bed241e0eb80d8804b154401249038a76109a3aec66f21e110962128c08849b08049a082a710021d7412640858bba51e2000c00101091d3e000874e84c700041314155800205520f5c00103d5083e000820e83ef00040fb40f9800203e2391c0010e45186600086188447000411147d980021f62002c001000923f6000929891f7000465848f7800255aa476c0012441238e00091d091c3000483248df800252ca469c0012025230600090dc916f00048a148b380023c2a455c00112a104c600081308beb00042fa488f8002301a43ec00129590ea600083a890eb000497e486f800244ea436c001252d21ae000929a90cf000489c4861800247da407c00124251cbe00092168e1b00048a847058002468a376c001209d036600080d88c8300047f44035800200d22d1c0011fb51096212812d0a62303c4e28c0b08f615761018acc884b303c212855d06c6295c4b8812b08f6080c508455d8cc6303ca47851f877e0a92212c42506c6147c4e88971025a42244e4451f8a3e109629d832b25ce15644e28c15084a533a2acc0010aa247fc7bb451f982a294c3758c0a89b31544a33447ba7ea4b32213c0010e0910962968c0c86d317fc60943638a62294a19bc0010d0e3dda19ac2030ae605ae15d9481284d04ee3018b30826f179c2ec8ad682533eec7d7850d1df9009e34f86a1004e311a091d2350a4103562718c2e804f009c3508c1f0d4e190c6158c99139d01866108b551875009e01380d50d4204ec0308c450cfe04da030c13b0d42273c0308bd9120e009c06a923d09be1a9c32186410c6e1a9490586910e5e1bb441881370faa1a1c34291ff172230ac61f8a5b029241a419b816709b20b6c26d816b066a048c226822102521c3209dc02701aa48f427f813a842f14fc58d413b8d4230e462280270a6a035491e84df0cce1a9c35292152a5a2ce209bc001091e14d426388730cce3fe41d9947b294a00d433081870721035601380d500e319fc29a84ff00e1) (ReplayFast.packedGroup 6 0x2fcc29f833312b20c940dd80ac85fb14e498342eb8a5e319214fc5270a9e2caa09dc0210d0a43a430d8789260a0d2c376870d0c6501be03780090042238ca6681f905fa04ec21182eb17a2308c5c48acf07520aec14f8baa85d717ac17544238012164c26392250bd620cc3bd83a8827701bc17e94cd03f24f0401088e30c0a002409d84ed09c620742c78b8b128630ba14fc2410ef21e14823413b80de04eca6681f927820e4c01088e31c9a1994004829f0d2220cc3e592150a5614cc21145a3a70a2af22c9d385175d131e9c28ab285fb0bf409d43a9a9162e221a3c30b105d0bae2738aec82773ce4037c06f02f6030e2f285eb15c501be46382eb027601bc06183a9068d030e157934d00420744460406f8bce179456782eb0276131c00485e50bce2abc303829f0d2220cc3bd806f0186336430583bf014a18ba061c5e5004e2f4c5ec8483018501be2f28009004e01bc1b18592898f04ec17ec82f0012441a09dc00902760bf45c68b3715aa0f360ff93848753241462442fd8276002414f85eb05fa263a09dc5e50bce04ec1528009053e009c56786eb142214c4906434780122ae42f58b8c85fb17ac2f28c2105fa2bc415d92e285fb002455785e515710be632d855115b601b2005c581268e0e04a02400980120d4c010868721d2036423f800b0c0a03dc31a41c99fde175c4cb8a7682270b0493540778caa197432d8665079a041c0ab81c918050026005860500ee044c23c901f001601dc004866508f20abc1df8a7a8227002c3028077050e00241598479055e008410786190d16217c18788fd02a50026005860500ee0a1c82c8009207a498a004c00b00ee181400485a70752195416a40098ff618142fc8287004218643328689299a217c3b1834700124d1caa682f90226471203bc00b0c0a1a2c0108e4d00ee14e41d584c7111e16b410685a30c560abc31a82b3061e29143ab926f04620bf2315c00b00ee16b430285390d1618ac332847720520834118830f0eae30dc17ec6050042219c13c82fd0b4d18ae3028539098e008410685a30756223c93744c780360ecc2638b028bc314bc63345ad801601dc2d68c2b0b4b178456644c78756199401085a50cb6195426345ad8c0a0eac34493c1299a1604a4344b587ee0fbc6b140778016393430284b51742281ca5f862b0cd630cc31a85ad03f209e403b83930eea14cc5e14423884612b203bc4b5001618146198635056616b4387862d05461a2c5d08a0718620834118862308c60c3c57f800b0b4a1a2c03b83330a0a2f5a2d6c00b0c0a30cc316860b096a1a2c5d08a071862083411885ad2086407c06b8aff13862fca619c00b1742181423b8c33186f188c3174bc395fe2f0a619c4b500161994619827923652f5e5f99225192a20f49d48bd6986711dc01084b510ce1a2c0058ba11862181410682310b4e0c3c17ec07703920bf2618c00b0cca242619689089743002c30292350cca1604a358ba0896b002c3028c31096930ae2f585df15c912d600586051e7230cc0058e4d1e7218ac5038c2b07262bfc25a462b86c617ac2ef8859143912d634f888b240218ac25a94c5090604b45168601150530ae005868b1c9a3ce41ee8a07299207e48018aff0a0a30aa57fcaff187217862f08c1095ff17ac2ef84e715fd30ae64a836327d230ac2fb94c498673b149254c318066007c1088e50896b12d44198691244a18f494e906a985719aca2c44b58f96202c25a94c4980f118c49e43a98c0a00842d6906d0751300e2c2823100ed2f0e5e184238c921214241842314f92f0e84384ac8c5748949f488330c5653125d0c60526f2467c2d34b15a9a602ca17ec65d05f92c0e01085ad0b4e0ecc47642fd8caa0bf2417c021269a0abc07c81e485fb20bc17e4a07940e310a568cc850a5a32aa1a9c68706a62d52549d4f718de49ac6384a279786556464249cf939e321c27589ea939f13c427189f4932f1a84a4a498d8c164c9a483c5330d71234e60185e1158d1c1e38388d28017002c3c5c78b11eb17642f38ae491d3263c2f08a0091a72c442f08cce8f1731bc2f08ae28e0f17642f38b14826f23a409b88e9139e2b52375cb3318562b447f68c268017002c3758706845b00841168cea8e0f5184931834305821a2415787068ec7008406c47079dde2f52375c47f08ee0084357c1d101b1193e0108633093307443764219893207bc10c8c0718e90616a309263030e3bbc0c2463b927a0f5c87945cd804214cc2b881f30a9e241a0c2d461030a4c3a2c3c32d0c750bee30e85cc845b075c1b387050c65054e34482fb02a6453210cc9970bce2812098c667091e1982005c22d0432186c0058587004218740e086890262156a21ac01f0869161e0108689001608b410c861d0b0d1706010886704b5161e982880f1525126657c85e7193d0f561a680d8870b1ab431a411387aa16fc0898498845b002c10c85870e0e08b42b284790042234c2148421144e0e14a35449188f2309449e422d8042086430e800b101e161c2e0822d0d160c3c30d860b0d120b040e68491069a1acc35b86af0a660364143866105663f7c8624491866611e42488570839b0b040e6458785821a2c18782190c3a186c305868900420be417e9133039247240ab80310226161c47a85331741161e1998021184a203c248c4df17e6)) (q (ReplayFast.packedGroup 6 0x19c40ce44b982ca1532003c1b3000d0c8619088f68923180ca89447da956237a23ac2bb0f0a16bc0a49069023a0b64199878912b5047602387850576167c350811c872f0e5c2bb859888a31a4c419877b0ff21a842ba8a9f2509109e27984e713ed0ee665b814519850ec600590ef01a652f218cc65f063246021d4c39b13a90d465cd8c5b0292276a1a5c5751202127c372429d82be3bc206ac0d509ce13b4646422794de14bc64141dd89fa0a5c3af411d823a1e140a4906905b6077414e82270e9a1b642bf848b0dc90d1e4ea84eb18950bae3068cd8852f056487584931f9509c61758a6483073f540c182198a5e31320f7c85914cd0726534853118a5060e353822882770424454406f85760cf2035c3ad2991002e035832913a201ac005813b014a0efc037413b84b601aa005c479001501be035800b00de032c066847d0b8101be005806b00de035c23a82af03b101be035800b004204ec10c806f041e0d440c1406f80d6181c010813b1236002c10881c900d6181c010891b03de002c14b82a3001201bc885421185620a5a09dc06b0c0e002c0108211041e0b2414b813b04e25332108c06b0c0e002c004868b04220ee414b85f90546182c1a384bb279a26aa1a3cbf3170a0ce41a3427190ce09c445a4211801208440354183865200c400d887d030603621a3c347165a154a17dc0b30a490866303802110ce22dc31741f78ca6174a09dc479203d045e2ec89f280d704ec08b806b0016008423c8ceb09fa08643f8855701e2036209dc00b0276181414390590016045c09d860529a207da09dc11700d6008409d855905f60d2c1b8ccc5189d0d2e035813b022e0bec0108559001201bca838a2727110bee2ec89cf054908b62848c4e827753dc035813b039308b4513413b827607220fbc0090d160c2c0fb421988f2155430f85a50da507de23c8021043207dc313864e843311e401084990c6901be336806e822f01ac0058117043218142fc828703aa3c9210cc06b0f15045e005806b022e11e492586050bf2407c23184650cca3c94248856b23ad045e03581170e0d04ee34585a2822f045c035800b08f204ec675853f03de1d84263413b822e01ac34f81ef098e0ce41ad87930f2a1e4461487871fc60ec409d8218845b17642f38af309e2264208bc00b00d653dc34f80090d16084c116830b11ea131c2c988e9022e1aac774878325a908b623c8ceb00421c8c35a81d70a7213f40f9822d00121a2c49e830b08c21bb41b8421990b229d20f7c8d30bb2179c564413b867251242d994ba80d7002c010806b027614f40f7847909fa109a0f7c00b00d604ec29e847919d613f417d81f303a6066427e893d21da0f5ca34842b0ab612e419f413b80d6002c010834b0a5607bc47186850c361e241998479027601b43198be105460d64213879509be0a9441a8f7315a107be035800b00420ea41a5852b00d6002c10c84df08f215c40ea853f00121a2c4d584bb0ec207ba10cc2190012002c03581d508f24894419877b054a2e6c228861995824b6c597434b801611e41a5861b0b4a1e221a5c06b001600841a583a990be203a1a5c06b07520754a7b80090d160d2c4d584bb075607be60d81ee87530d2ca7b83a88b9b29b42988c568b5b2f742988a468b4b473c31945a3879a179c2c9d0310a1314c453244519fba20f43cb8cd923ba14220dcc4510371163e7958a348aa7002450685e7147d0bee91e847919d614e40f987b921e6423432b865b05f50ec63388531119a2994a9c8a68860f54845a88601193501ae005802100d6199430283b111c64f04a66839303f20c1c00484ab0bf2182c14385530a56315c56986b906da2f722a9c5312a462982255cb950a6228e21e6cadd0a62284a183c8cd060e0f3415d92db270a1e0c828858f09c6154c2558a828b1f531458f86aa8aa704b42718ccb0c02317a1e6c00914722e5409682d128da18045ce430780122ac4a45878320a20f341838a1f09571a84300879a879b531457a86a10d550c1e096946d0c022b9a035c06b060e2a842f38b42860f14ac00583070bce12ac1e692db08f215c43bd879321f62f8c2e6813b03ae18ea1e6c4df079912ae0048b9a860f0c1c5718ae70ce214ac35382070d8612ac56e430780122ac2035d4f7119a1a2c004806b060e084c263855325b607fc3c18d0d0d55154e263855314362c3415d86a120d604944c74553801201ac3458307098e084c8ca82071a190ea600493e9240219c41d48abc822f21c409c8e6880d7131c2a9806b022d154e035879b232a414450d92d5131d01ae035834a898f002455885e717350ea6004855f29410d2e34f86a1162e2e4a1a3c0092a4e2e9a037c66f0ce22ed2005c06f0016169217cc53305f10cf6298812d25910be632a82f880df30ac005c00b075201bc061c60901850846345834683cf181c061c3290ead002e061806f0752108ca6693c1076618140108e4d069614e410881e70016195c19e8b571636154c3868722867b009c19e44239662180460943ab867243221d4c0c3181e179c566434b80122e1a18cc55106321b42061c06f0cce030c07dc5392429037e06f8eeb1bf20fec70340c380de002406186052782533440e861d291240f430283ab00124f04a66881d0c160ecc01088e30bd6375407d81f90bd6002477c85a317da) (q (ReplayFast.packedGroup 6 0x4b4c0fc801510e21824081938313a9040e4ba9399093a50c44be40158ce21a3c419877b25a61dc402388310f0a0aec2cf88130d4217fc2ba923b120207f4081951f0e0620a408f852f06f21b7c00a848d0f4a139c1cf429b8ce2002c34788330ff214e426f82bb2102046c2648393250a276c3dd828193ae139c4e2427b8bfe276a05ec0bb0096002c13d84eb09e219c405e8a6e84f7012c27984eb017619c426f800b0d1e20cc3bd827b05020a6696a8a56850318243f7427b801614e4338868f10661dec2a989010726418c26440bd857633f205dc00b009602f4338868f10661dec969818b0576522c41887850b3e040c05d89da8207011c347883310261a842ba923b120207f4414810306f21c6c8c240bd8016012c05e884d09e213ac338868f107a1e5c418878510661dec15d948b25a6058416d835d04722bb212ed0630f7502f6025868b109a12ea03ec68f10661a842ba890110520e4c03e404b80962e74025800b0ce21a34419877b04f6264c05e92db134902f6025827b1382264c05e897f001619c434688330ef609749c189ec84bb0ca4333804b04f627044c980bd001619c434688330ef604741a6860924b902f600586710d1a20c43c288330ef602f4198800b0ce21a34419877b023a16943328609134102f61988883001614f4a4592d3017a04740fc811b0666280c9808ff9076622ac12e847c84f709ec025857684f7393413d800b0ce21a34419877b00960a9458692db16dd09ee05d800b0ce21a34419877b289e012c4268c9b023a2bd20bcc77b023b080ca45404b809626a4005827b009605e408e8ab10d2620f43cb883b0e5a20cc3bd8257144a0d74105c12504160b4213dc11d02f2012c0058a37155a2c6409281ff1d8504760bc804b0239095e34981dd907a1e5c87d411d8016393408e8693106620f43fc879703ba157c9cd90fb1649077655c954315350476556811d170105e60f3800b03ba1a4c41e879710761cb40bc804b04f61aa4a678a3b15660d74092825684f7002c0bc804b0d4212ac87742579d86082e122816c83bb05e4025800b146e2df4556811d01862e020bcc0bb0096002c5588b9b023b15d42ff8203274102f6338948b0dd208e4a5d407d89024b72025c11d0096002c03e80bd02f219c43468839101220cc3bd8831291607e4a66820b25b626640ee92d51335077651981dd1459082e3bd948b03f253344c486a125aa095c50e857929020bac50b84891446296450c41dd8af2082a0bcc6050ce21a34418878510722024419877b0d420aeca4592d303f2011ca66827b03f607742eb85790442520416d85bd02060df4268817925aa513c537427b8ef6077412b89692706262a12bd2d5289e28520eec665024f14e490d40bd8ce21a344188839101220cc3bd8127017a0772107d41f0c2e26da0eec78525a615fc4c181dd0b1e26fc322820b84420f1c2de41dd85764b540a48a5082f321dc1404127930e4b54507407d823a012c302868b061a002c3f7828702723a74432905908f23e6c302828707c6098403e827904f6083c924928f1ca600c429980e1053210e47cb411d9c9a012a05dc665077d01f6a66826100fa0834119407d8b1a0f8c7ce94c91e3e3d5480484191bde082c7cd404b8ce2002c34688330ef6012c03e947d0ce21a34419877b2916079c77492d513464b6c4c7407d801601f4025868b061a02ec00586710d1a20cc3bd92d302361a845f892010a760dc41a8855902b23b74195853703024f242b2939c81771a2c1868d27077d01f6025807d001619c434688310f0a20cc3bd82bb109a02eca148b5d134653ec83482d905b60ccc5b982210f122db205dc07d0096002c42686710d1a20cc3bd92d3291620c4345830d117a263c57e811d08ea077426d83c702f1012e005804b0176002c338868d10661dec3fc939b0406095c4c592d51429012e03e800b024e19c434688330ff24e6c94288130aea17fc41887850ef61a849008203291a4eac12b804b120a12042448af90c962bba03ec00b0ce21a34419877b00fa0a6c2e089bc8537002c338868d10661dec03e87f92736049c10192d30c2e261a093c00b017702ec29584508177002c2ff86a121dd01f600586710d1a20cc3fc877b00fa1864251939a80fb181c3388127137a01f405d412780161a3441987f92736080c56040bb81762fe2069c1270a62034ca8f42578bfe3f7441886a10ce20aec1a592008097012c91d85750d4219c415d92d303fa4eac2cf837902061b8436f8765091a142c2a291fd0536095a2e0d2d5149d169664d944f1405168e1cd84b08b332d3496a954314de403c64245938a6225ca2c7c6a10b1e26fa05dc0bb17dd163e2bc94808aff26e496a8a4a8aa729fc96a89f2879315e430783c90b71136e4188785054a136c15d8553139a0ce483441798af21a8429e88330ef620c419592d3290215fc08d848929be05e40c0814913f9136e62d853d0016114208ec11d270905e629e88310faa20cc3bd84db09024e4c8498ed902b2056c08881788aff20cc3bd88312726520208ec11d274915de4ef819d14d10d3654792d51405072e1a681ca826f04dc589455b81ba1c4218cc6590631156601889388aa705ec61e414380ca050a2a6c0632139019e03387528a9300f42e143d381ca0f4a284c1b30a91131e2c7888c833b) (ReplayFast.packedGroup 6 0x4ba20a2c4d90295034e332832f01a6051483682310d0e0b04194834f2616519c90a8515084905160698609065e002c33281f311161a3c1608329242a241c295814483e707cc27194c901a61824194821d05663aec14582a320da08c43328907065e222c0e1800b0d161a3c41e879717be0d64199933f287a2e620f9c0d306525324005832f11161a34419866501a61824483868b02961f2c1c981f3058205166268c57028a312a10ec28d0b663aea0f9c4bf208a18ec53e40d389e20cbc005868b08b2034c353852b039207bc0a5869309b220cc41c88310b9a204c4048fe3058218343a4881b0fda209c10e842d0a7e0ccc0f985250cae2f52069c00b08b20cbc9fd90ef07621a4c35084d910662a6465380d31411116635494c521c218ec4b943b1876243bc35186a1284252f219fc65b1775070e0e1836703860cbca668f2120da197432a823121f1070e22c81c285ab0cfc9ab85228387533416a41039dde070caa640778b5201dc08142fd8cca1ae216ac60505aa199417e42d58c0a186419786650b56195416a84aa8c33410c19786050cca12ae255930685030a042798a5a89e30d1c27884e313ad12b609289e289574f54a30432f895612b4197801489db0c2c78f44ad8c0a19944d044ab8c3212ac5ca84ed095a137c315801489db12b430c86c6895b1864255906d002a12b448b80e90c3a533400a84ed1429187600594cd0c3212ac5d4868d10661dec96a89d489db0ac4119868b0c4d12b6005861909562b7430e8b3c895712ac27184ed09be191400a862b171512ae30c8645095653348368233002a002c34584ad0562245c074863b0c4e283231dc12d0c7512b630c86450956533400594cb095918ee96594390d1912b625688330d1a18f4336833d148112b63bd87cb0e9612b450694e1144918aea66860508f20a1c79087fb0c5a195431d8623068a37343154645a99a41b41198015001619c434788330ef60aec840812d14264b6c51482b1122e03a4051463b88f2301a315cb550569189e1858b7a8c3b19c483f92da8c3314e400a86050cca4c1a30bc1d112e1183e0ff87708bf318dc9074425884a4cea2f9d2b329b507ce97d88311fc619ac9fd81f3039207bca6085208bcf120c50b45e18c062c722c5c8b920723dc2015c02b005a162a22cc605050d0a263a891570511115e22c84570da506ae0d591268bb3521463e45d394d614bc635430d861a14bc2988aee8b3308840a48cf2892b0f1c24a40618b32018226ac45f0d9911d61e3847483e748247ea81f2807b00f426a45c391ae31d21bcc68b06f22b5a2e0c66f0cda32d22dac73102ed16ce5ed90ca8b633ac46b4459fa5224be4316459b8a5a14c453e44958ae616e4401859a85af19dc36082d710ad113e22786e70b3e3ed41f68faa889f113c24a8fb107de3e9a2cfc3f907ce3f122ccc5990b3e32722d2c92111a1167e1cd8c728b330e6c62a458f9a02489a278c4f1068d15fe35192b481cf039c76b457787d63cc2273c9a90442277224ec4e709390a7675a829d1c41154e2868e168a8b208c8c784d18a8a134420583ff080a37f223ecc951d5e4eec23e42399aaa08e46ab454589a2151420083f91c39151670184071f690eee01883ba89a313442a283fb07fa38822a2ce1908063f42225c99508962aea26dc4db1b6d14f67a881631d8d14de6de83e71b75142e28585b30b6a3e4a285cf4b0b623d5a133c2671b7a16c46e444e789ce37042008f5a89cf101c1fc8dba89b73d2c1f88f4e89a33ee47d884091bfd12ee25d936d1b5a08fc78944bb9e86333478444b3896608fc46244b39d02057c76842678b66099a24ecdc31eba0ff47b2448d9b863d741f58f608903369c6d583e51b49000e01d80390005037e06f88a288fb3abc9d944759f9a3efc2f98f6c88a3466c948828488970524580416980f605a21e9cab302922bb21a5c75904a108665ab834b07a60c6410c94130a5e29b218cc31918b10f4e2f08a66843331b4606941318cd07ce10c8a5e82eb14e4264847928ea05d40f9908c86fb32e42758a0486f313cc27389f286a3316c27589da869b28a42978b40869719bc12c83198a5e2982186ca190a5a2852175cc850a6229fa025c48f00960e0c29342dba4e21f6447d42d98cde3fd2163c44307a50a6e5938b94853317fc5cd42978d1e20cc41a87f90895097632284b28307181c96f414b8d52060a081c6b70d6a4b3a05ec489290102ee18c86608097123c81f40158096005405d89b109d62eda05dc01513be012c27884eb002a19c426f800b0d16322414b868f10661dec18492d302c23b8200ac0bb002a26a205dc04b002a13ac5cb407da47a4d3c08d839328110056338800b0d1e20cc3bd801501761a84025868b058e1804381807d094e4b4a03ec0150096002c05d868b058e01f4338868f10661dec96d898a80fb01f433280bb002a012c00584f109d619c434788330ef6166203ec04b0ce202ec00a84eb09e22d34513923915d9005600a807d0ce2012c005868f10661dec12e8280802b01f4025800b002a276a03ec04b09d613cc03e800b0ce21a3c419877b017a393414c40bd809601f426f83ad0296496a03ec539009613cc27580bb0d4201f459986c3184d01f6005804b09d6316c33882bb00f902ee05d804b001602f414d86710d1e20cc3bd82bb0ee2)))) (q (q (ReplayFast.packedGroup 6 0x491400e85710d66533431a94c9113645dc4118c14803b15c43598287084615c4674853b0cb6092421084630272020415180f7056210ac039900b003a007c957883f13020c3c6f68e9d0c3239ea211c5710492118c3598287085603dc15b81d10846402a231c4630841092612480cd180d09262b886b3050e15c429d88c319d204e432d8081092e03dc49e8381082220fc4c082491c1603644379135042200847b588dc849307440de830f03e239a474e8d5b0492265232dc5710d6e125c32d80f70cee017c8ab84290702118c3a7801710f919de32d91570855196e2b886b3050d194e27490768ca321240b9464f803a471a325c097236919165548b0f03fe2dc231dc6ab1fae43c231cd0690f0e1e541ad462b8ef61f2c16686491515034e16085f301a512de00484b68c4f002c9fc461d869e1b3a2e3c3050d060c3a001c00300fd092ea7685228483171c1258e0d048236f2125c24b047e3d8a2e3cf7b1bae090c7a041f7aa12171c16f81f68c3308f457444a3894622c40ff8b2e8c1f033407a85f9a0ae19fc60045e1a80e2d422e1c00b109a1634a7b95431e8a2a822d5c2b3002916a610189c88b431d9c9434599840e46da270c59721063d7a06ac0d509c1165e21f884a8b271c743d384d3089a22fc2a041ab84fe06aa2c8c16524d2058c72c45498c52238229aca7b07bd1406176829d0a0205840b28d73048235ba280c4b31b8609046ed429d853a05840b28d848777006c1dd44ab89562b1a262d353098913b65c38acd14a6302460885991815135611081491cb1130e1ef83dd019a545a25fc6830d350b16162904c892b195c24a44759e9611347a9409f9d2e3a441f28e92805b034401683e10042028404f896312c2251c23a890a895b28842ee8a9482972de40a544ab95860e6c55f4439a63a10e224ac65b0cbe325a22cc5db09290d361da80de86473c9c79483f109010c4606b862282fb05f4191422384461352161c03328350ace0ea80ba852f084c0c241e583ca245a10eccb3055105d627e8174842f19c45a380808177002c04081f9055217fc3b88b9c81030204035821d045a09c425580bb010201ac10e822d04e212ac00481850d1619ac87388311fc6085c638421d80d602045328297001208741598456843b01ac040800914ca08746278a270c750a5e0358081045329945cd8c5b08b2276a10ec6670a72087210bc21728fe41bc63783330d120c3c18840bb98ea1a1c05d41fd8a6648520a2c7930f2a17e44054081828a14e433384ab0012061403581fd043a550c04086870176538c14b9215069902067a280092a860b045f58a6d1696318c4f1866f1fc213ac1148833107620f415f87f90e7e1cb43cb8080852f43bc14b8bfb08ad08a6256908083fb051429c866709560024035821d2a86079c1144081855207f41049543024a4c5c31f835d02da0ccc071933b02de063c049882b0e021bd436d8397010108a600493fb2ada2a8210ed21529ed0516255868b043a08a40a285cc8453087425580090d160b0c5368a6909b21a842ff822885870b0c7a28457025a2b72161c5ff18a60b0c62f421d8956002425f86a9043912fe87388330f961dec9fd85ff18a629a409682d10b2e48ca17cc259120102ee333848f05f202ea255c18500290a5e14b86390c6e4af224cc59313a911ee1d489c488b313ac0ce4457a74e18dc32190808847006406c43c9898630b4a7a84c0876704ac23d43b18bba1dda1acc67907910cfe280869682a70b140a9432f8a5e1f820dcc2a103710b3e29882ce863f062c5fa42b58806152210cc535172248f20c2c1d5030907961a2954910c2187c22b8f0e830b1a2c0c283450f1237344a881e5056a035c10c41e586161b8a0c2c00b03aa061452e831f03ca2bac5368c5718fe04b42ba85ff05e10c7e0f2806b18e907960ea818503ca245a10ecf45079a4fea0f2c2b10c0e1a2c0f2830b28c222b40dd81d710c2006c8f59415031248542a786510a4107960f281d110c20ccc23b946310810616035821d030a0c7c2e180092a863d14555431f830a08740358009096e2a84a7b8f44830b01ac63a821d00d60c7c0ea8689001219ac34f94f721e20614138431f80d608745a1800921ce20c47f1883310261dec571942905720c9c54942b3824a276a10ec00b043a01ac18f81d505650a2e96b85a0843b1a2c10e820309d9087610e806b1792183c5b9421d83aa087403584b70515087687388330ef601ac10e8b42863f2aacaa18b108567439c419877b05161b544c28a0b25aa2a6a10ec21d1e8905d69a781748517439c419877b1736276c118d2d525c9087608e85e08433373424c41cd90e2081c23841c390e6123c47d406ba99a01aa069c2c117aa0c7a035ce4d065e070c035868b00ed030e23f924a80ef1a1c1a78301061e0732035c07701a601ac140407781a614e4061800b11161a3441c880900d618140e1832f0cca1a2c90a8757253a01dc10e859118fe0864900421d81a60ecc29c8873009623b47904077861e01da0f9c5350095030e06980c3065e070c00580d300d63c8432a86650d1614e410e8391226607ca10ec88b0d1a20c43ea88391012087414593fa843b108c118821c8517086410e8b568097061c02542318c022cfca098b44843b31dc6348bc118bd07ce187833e82971a1c194834f1952) (ReplayFast.packedGroup 6 0x393a075d2191b6d033e829818e8197110c47c40bf8996133c7a9911b1d8d02de7f38db6816b40647a640b1818e3f9a04dd55d06ee4d543794065a2323d4a01ed55109ed008e8a2896c8033045c4fc4007804636dc00c8007005315bc7a74023800e3d3c20f80071e9e005e2b38f531ea221447a48423082a3d547a5895d0f521e7c876915b1cf64954782400d827204d408684c0800f001c00687511b6d00360068017000e031c2b58f51236219da006c017000e01940748db70052031c00b806503b2008c05b80bf06ae343c00380e9001a3d2c130888704fe09f479f8b7b055600f2032c0070ea200347a581bd1d8e07047a984d3002e11a46db84db0a7a057c73d813909fa302a011c017000e07440748db7004600a684d80b51cf6006c0af81571d8d008e68780c7000e005c0e880e91b6e03941ab800d1e961104034827f110e3c1413b827d1e7e2dec84f8f3c802f001c0d08e7b005236dc0b28f5101ca066c77a81a7035200347a5844100d2031c68785651ea61ae40d980171e9201648169267016200f479f82770dea0a3c79e4017800e066c77a81a11cf600a46db81651ea215947a9803b001a11a426d8f4b00ca005c0118f4c802f001c0d48d0f034e1ae40148db701ca068473d819b1dea04040c5800d1e961104034920503563cf45bd90b5002e3d1a032c0e508824cba014c751000d00360038751000e003417f8e7a801b36dc0068f4907fa03940af8ec7222a44cc0188ef50052467499a88d91ea63d347ab850d1ebe420c81340299b6e057c76381bd02b600347a480eb222a00a46878495000e026c23480c707ae054c2df886b0c6500a68998ef520320bcc7a684611ea6008e28684e0801b001c687838105fe39ec0af81651d8e3d440de840f26fe056c899849520323f0c7a98ef50a523d342868f550012102434c8c34800f00347a48029000e035c0678db70a7a3b94727800703823d4c06780291d8e00347a48db70a7a057c73d84bd037e3d1c065806501c2024c6878f55004604e40d181a523c1033e0068f49018e0a0a003c0291d8e032c0068f491c9e11a406380fd000e3d4429e81611b6e39ec86a8f5507c610440828f4706ce0d5406781d8820b3d2c26780210d4e01940708093036a04147a988b31eae142c17090d3074504167a580e10126008c10d95631e99008e7ab850b0371001e0068f49019600a47638e4f018e343c8048db702be39ec02e8017027e0764011818b0346159477a8f53020a001c7a6838310f904fe0068f4900523b1c8048db702be39ec25e805d03aa04fa07ecd0f002e0bda067c90300423d52014c0cb01fa033c23484db222639ec72791331dea063401440fd837a055c00d8678805306f40ab80290d4e010400940cfa22639ec72791331dea06340de815701fa00347a481c5081e10440678f50838b466480c8f53000e3d32067c1651b6d032e7aa80c7001a3d241418db71e7e393c4d380cb08121a3437d87c5019e15947a984432a61033e802800b15b1032e1f18f3f001a3d247278db7134e00e467c80cb0df6159420787c508ea54c2065cdb700333d4429e8165222639ea009c0e104c90036063800d07c60ff40468db6801b393c68780130032003406780171b9a382a006c6a701c20034130884323c9003635380e1001a062c065400d9a1e005c7a386a71b6e018c070905908da1efc0e8836d0d4e038404984691a1e1bb40e28f5705421ecc00681b503623d4c7638ef50a9e50f20e2c8b323c215ac00e4019802636dc79f8e4f00321c04215882a80333cfc34d8db68027393c02286790032006c028804f1e0a39ec7aa85950846071479f8f711f52010c3808013279d071602286a7038a0b9c7a587a1082e0e942548f5085cf038449941c5808a0f041ba81c50742142c3ce88b30f4e3d4c17384d3222a3b1a361c72902d91a9e22284431eae22cc7a94679818e402a32dc7511c9d108e063808c84cb210c05340eb82224452065c8431e35031e33c80c7019a03ac4368f3f01e236dc32d80cb08462f2a065c0f11b6e09947a8853d02ca39ec06588528843525c7a642658aca03ae7a980eb1c9e03c46db803901ee3cfc23f8f4f0886196c06d846b27c21f045bd86ff1056098413284208d371bd43464697a2263b1a01ecdb716f600f4782468d949225aa33cc0eb1c9d19de0b28e7a8847098413484228cb711fc7a780cd07c6196c7a883f907da3d248c88f4a8cb711fc7a780cd0cb63d541fd8ee51e91196e23f86199e9e3d2c1f78f548bef36dc2a2cf4b07ee3d5224bcd371de9118e5e5842b9f520984211c2651e0a108681e8f3c858f3bd48998ec685631a042824287942a04944c5425d890a04b4a20419f8fa20972030c19f2869017e09588932499007602f82870ae214ec0308ce9003a04e4158401d80c21a2c00e8ce908cd0ac60058eb480bf15c400e853b00c202047bc8ce90562017c2a242b1803a15c429d806101023de4268428799d215c429d801d049317dc52a8125138d01861438ce90ae214ec4c08ce918aa007460a85710a6631ac03082490fa6225c27789e0849307e49d6406184920a1c6398ce9003a09241438061076a0ac45748203061e3c5a158c5710a7633a40eb8139130202347358ea71d463a946ae820304120b1a143c5710d6618d482b90050d064562124c5710d66)) (q (ReplayFast.packedGroup 6 0x13406390ba807b014c7278039009a031c85d808b1ea63d447a584cb08ea006473d80551dea0404003818b008a3d2428485071eaa0ba428585d113e900e60458f5300a6393c7a8842d1a1e36dc01c806501c63d3c79f9469234a3d2c1fa91d90996006473d800701de02047a484a9007a2572045c08b003e534a045d3571e920e3c22e80191cf6015477a810100a6393c7a88007018e343c85d818b230a1c5439881a921b215641c8850702e606bc0d88ec71e8e0bbc0ac405580a6393c06380b11ea601540c591e91a6d015602a8f4f1ea202c47a9845d0a3a4cac7a480191cf6001c05b8ec701fe461438a87a727de022a05bc0b11ea6071c22e80a1018e043c8dc83d5295d02c60298e4f0336014c727842d00aa3d3c07480659b6e039401c405580a6393c063845300aa062c058405580aa145c00c923d018e014c7278f511cf6019481780ef22f63d2404084a914f202d6194956e80cb014c0cd8e4e80ab055c7a984531ea2006473d8007265640cc21d8f491e960dcc25483e70b95014e7a880a1003239ec00380651b6e037405b8f4b07ea25b40298ef5031a12e405a801100aa3d22029c065085a014c7a98567085a01940298f531b6e3d4405b8f4b07ea03747a7801103164f9406540b7885a01940298f531b6e0e240a780ea80cb01941c48ff700ca116c00c8e7b0022063405b8ef4814f031c66e406588463d2c7a880191cf6001c1f180a700ca3d247aa84a901823b1c2b38f53099625743d487ad21521f749e584f71dea00248f340c19e960dd400c8e7b095201a40208093000e031c07f84cf01fa3d4c0e08107266e0f3c060850b1dee464c000871f0e4e0af479e879f0fbe077c13985f109ed041e25485c881fb257c811895c814f3d2c00c8e7b1e9e0044070818b031a3bd405380cb9d8e001c0658f530a3a34dc0189016819711042c9907a814f06ec9f2810f1c2615c2029cdb701ba00e67a88f4d003239ec6db803b000e00e40658f4e8073114c6db94891ea2006473d803b000e3d24200807f0de21e9c4ae81531e95004e1c193d7206500467a780e1003239ec020800700723d440098f4907f212a478d86d70e02004408c401380723d447a780191cf601040298f4d087e004c2028f5480a7029c1c080391ea23d3c00c8e7b0082001c07e8f53088623e46db903300a610449eb40fd814e053c1c080c702be03ae050800712da40cc1158507016a3bd2053c039003239ec0208f4f1e9611047a88007018e23e41418db6807300e47a780e1003239ec02080eb1e96105c80c8f4d087e11bc05340eb9e9e006473d8041088203ac7a483e5002503ae01c80c7083a023a05fc40f203102de063874e816b006473d818d02021bc437987310dfe02d40b9400f803239ec77a818d1b6e037408080071e92470c25c8f4f1ea21e3c7a592f706ea25b47aa86f10de61e9c39886ff001e02d47ab81730c4a18a428391ac816b006473d818d018e06cc0d88f531e8e117443a886b026902c621a90ba811740cc7a540658706014c20d8d3480ab141c219404592ba53ac8c2403f882e0232014d55d2252165a00cc69700323d240148f51008a001c04581091dea02d40588db7007e01547a781170de21c74672813e80ab02c46db808b00ca3d2c00c8f491a1e015422285c51ead02d600c8f4900523d441ff8f54811700647a480291ea2031c04583e3080203aa045c045018e022c7a985671e9e43b46db80b501f9022e0458ef500523d4400380c7099a339439390210fbe1bdc27a849b016e0114003896d12aa393a045c019005201141ed934f0271019600c8f4900523d44022800707ce022c24d8539098204340328ec7099e53943ed87a70e3a164c9f3814d1ea6125c7a64065811614e400c80290982043424d8f4906ea3d441f380070b960192045c0c7008a46c4727808b1e9e0f048898ec7017e159c23a40bf808a00a47a880191e920f9c00384cf23421eb481087dd029a13e477a808102123fc2045c0291ea200647a483e7018e1104070805508d636dc3e1882121a64fbc763401980323d3c0458f4b00523d444288db707ea00a400c8f4f10a236dc02280ef1c9e022c7a5805d1ea2001c4b686f10dee1c743ee80bf093604f408381091d8e3bd4267814c817f00a47a8800729ca1a5a00cc08b003202fc0148469016210a48b240bf808a322a00cc49b1e9600a47a883ed0882001c05f8c0b09ea1a741d687db1eaa1e9c00c83d08117017406381a11b6e104404541a1834253747a741a1834a393c05ac00700523d44203896d0df61f1437986ff01ba11ac21f8f4d0142118c3538f3e8053068c0d0802922463d22014c0290342068c0638fe71b6e015421f80b4834b031c02291b08347031c7f38db71e9615bc7a784db088201547a480e5008a001c0638ebb1c9e46f44b641a1808a13f409c4055800e5574894884a808b343c0228e4f018e0154677415f99ba36da09acf3d0ab63cfa022d0ed008a3d240c581991dea1a5c00381af0072159c2b78f531ea2339438f87331d66141c28684331e9900e66db8f4f1eaa00e400384090269011602280dd21da36da022c0450d2d055e28e8436808b066477a80450316029c37e873124f5054e23c9018827f159c7a9413592da03748e041179b6e001c041896d0c2622e48688e4e820b119406c40fda362) (q (ReplayFast.packedGroup 6 0x171a026c60516a60134a16872300390136302856b0c6a03dc01686652886475c01dc279056d00b60168f210c0a49142b586550ade18d433291d72452181401692450ade18d407b86650ad6475c5a994cd0076491c15b40418ce64d6201fd203024500ee53d81d906a6188a016c03b007e03dca66860508f211dc314806b0b4e19742c2802d10d61d3c17a403b96a600fc01d80410cca012690a9058808300fc302836d008a18b401d82fc807f00fc020860506d60114318803b2491011633286051ff9010601f86050cca0104318856d260d010601f81d1299a1b8c02088c10cca181401d930680830344311403f8c0a18bc30286651c92030ca66803f0c0a07642ab81bf24861b4201fc6051c9a16cc18881d8807b15b42b0801d0c6100ee2b58561003900e62af8a9b040e2ae2014d499162207fc5b94023952e2a44521950b144100663228d0a802f002c4804013869e0b0405640118d0248a2007c00b0eb9001e8f394c70495001629d80808007001c00b8db700260f8c00c8e7b007600440028f49081a3d3c072807f0df61f140018420800b00147a8801307c6006473d80171b6e00ec0018f4d000e343c1bb84a901363d3c7aa82b51e0a008c379896d0106045c727861300ae003a011c0191cf600147a884a9002e36dc0018f4d06ee004c01d83e326a9001600983e3002e36dc00880031e9a001c209840f1e9e00147a4401380523d3c0098039027d004e0148f4f00463d2400b8db70802004a01cc0291e9e004401c9025003e006473d80171b6e00ec0038d0f007a25b47279277212a045a01ecc0b00063d3422480231e920ddc00c8e7b002e36dc01d80070de21bcc3cc879f074210bc2c6854302f6274a014c0031e9a008c7a480171b6e001c014403980463d2400b8db70022000c7a6800708aa00a47a7402380220e0481284611ea653747a793ed2126005c6db80031e9a001c6878023226645ac24a8ef50a5214347aa84091395008e00884611ea6005c6db94dd1e9e03947ab843d003239ec01d80031e9a02640038ec7036e008c79f82950c261532011cf57002211847a980171b6e03942d7806300063d3404c802303723d1a011c367260a5174a2b40178022029c0118f51002e3d3c0018f4d003239ec0038f4900920ddc1fc84a9073e1e8c3ee8f55001613ea011c011018e00fa00bc41f002d004600c8e7b000e00e40208011004621447a4841f1ea2211c25489e4804736dc2a280191cf600ec00880410072000c7a68f4b06f601a404c80071a1e008c9f380b91c9e1ec40cd86fb1dea020c652810101c61b6479f81fb212a3c1402b91d480231864020818b0022393c7a7803d009a0394022404d80063d3401c8f4b27ce1ec437d804103160044727803d003239ec0038ca5008b452c6db40398072010601e81bd018e07640ad913328c100e601e80031e9a006473d8007031601046db803b008a00e48998ef50aca15bc7a98f4f09b606cc28680e5214901167a8803d037a0064687804502b6125425f8aa308cd01167a58f5109963d4c0208567085101068e9803d9e963b1c022803d003239ec76380ff00063d347a5837b088e01a404c805327ce013438f87b50dfe2674218850700aa3d4c2868ef500b2062c0cd8e4f008202ac36c826103b6095412f8f3c80b306ec1f1880d031101567a580031e9a3b1c02993e70ace15947a783ed1ea101360018f4d1e963b1c02993e707c60dec223803d003239ec07f80690132001c0638541029a557c7a98ef51e8e1c3c7828047009a10c43db86db03be0c6c79e404d818e027438280030099014e00c8e7b01fe000c7a6837b088e001c06387a90f5a1ed481084310a820534aaf8f531dea3d1c04e8705009b0c6c97a403d9d8e3d2c0018f4d003239ec0038db7007601342fb803d27cd01367638f4b008b134c2678f530aca3d42002d55d01ca001201ec7ad0f62408437d885d1ded004e2b78f50801f475484a40058df61f14a4b4003802615bc0018f490142001c0638f4f001e36dcaae86f10e6200e40028f4b08b60e2406c874f035a23cc77a4005800e000c7a4800f1b6e557437a80e500c600147278013008a3b1c88a9133037a006c77a8095009a06cc01e404d8882028406387ab01b2117c7ab864b052a3cf494f8f3e808b004c01c800700063d240078db72aba1bc438e8541007900e600c80451cf5003e32d80058032004c0018e7b000a3bd40c68011083e0284007400580063d2400980191cf6001c8998ec701fe15947a9800500723d2c23a854109a61c9c3d891a107d23d5201cc78f0025001600991331d8e15947a980191cf603fc0018f49000e031c7a780051e96116c3a7400587ca11042a084d30e4e1ec48d040038026006473d8007000a393c05f8f4b00723d3c00880e1031a3bd48048db709b6000c37891331d8e164c01ec5651ea500e62b78012800b0e0c00980191cf6001c06380592176062c01c8db7007600f41f184191e9e039403f86f3215200141de849b025e011607f8101058d001606391e3041a0014a448059018e42ec22e817f203900f602c80c72176478c1c183b70c421af201cc059018e401c009c01900a6393c01c804d007a01147a4841100250116022818b007a0e2422d80551dea022c7a981b3003239ec0808f51000e461438a87310ca101160298e4f0072) (ReplayFast.packedGroup 6 0x5c56f406ba5ae4e5a00bd16d01ee41d480281d5003a03ac5cb822100d64c340ac91f5106e03e400b80e906de022a00bc0f9003a03ac10981d5106e033400b8977025a161c4f283af098903e607b907503aa007407581f9172e0884035930d02b2084c8fa883728a2355c7408e590efe058c40489f3022a0ec2035c06b042503de00e80eb042601ac80281d5003a03ac41b89f51502049483a91f506de0bb2077c5dd0e2503ae07780eb1fce40dc30740eba00a41d40ea80ef0c9e08cc07540ef83aa00744eb8c5d18b629842ee8203024a39da066d075046a075407790d122f6433406640c786de031a066c0cd0bf103be802875101d70dbc05140e58406038e0ff8b42819708d4065408b82ca12ca03ec773024a04ac51d4017a0ea302c62e8017135a088411a807d0986424c045407da0ea005c4d68c5d0442039411a8c0b01d601f486a814101c503ae00b9075135a0394969877f0ffa31741c989b5003a27ca072c1d5002e25dc08d812d1192279200bcc0b18ba178c0ea907500f6005c072822127be046c83a80e9046600bc0ac829c81d3370c0b0916b1add03960928a3c81c739fc74083f91cf9005e60580171e6e130c0a0844e802f302c03d8c5d03aa41d400b81391aca13bc5d18221046a355a00bcc0b18ba178c83a801701c62c840ff82d1003a1dfc3e68bb281c714e483a8bb701ca0b443bf87fd2736038a072c53920ea080c071c2151765005e29c8c5d01060aec60585e300f608849cf801d002d038679b90d50991031e06384ba802f080c00b40dd9046424c26840d58ea245cc14640d188f224f2060c01d0769022e97c849c81070cb4ab7407d891a14dc20083f51eb100ce1ee8033046501b6331890880d71d440288586806b00741b4401783fe2d72007c01d001e00d4035801700160df403693fa801f01ac045806b006a007403686a1002e002c00780590c7501b613d84eb18b5003e036801d006a1a8403584f1002e137c0ea9547002a17f41a9800f12761902036c01d006a1a84035801700162fc4036808121e219bc2e0893b0c2900d6035801d006901ae035807d09d6277a03ecc5f00d717fc278801709be002c4ff839301820a4201accb709d6280a00bc4f1002e137c01a848f269e0604041401780d601f426f80350d520344275891318be15d406a83930dde005c62e866b0c2a318a06ac84702360bc456f40d18016277c4eb85750cde24041c9884702360bc44c4406b850201f426f80350a56002c1a8806b246e07e408d82d10f0620f4873868f0cde19b44898c630c2a317203ec07d003a0dc203ec07d16d632bc2718c9280fb002c1a384a50a5a0be201ac03500fa0c62064c59b044d01f601a84eb12e614bc4ec4035806a01f42138c1280fb00d435480c90aea01f402c862680fb009426f800b0d1601f406a40c9806a022e00e8378806b009429584df001600d433780c90cce21cc91e848f269e046c02e8393074e0eb4040804b03d6195404580d1002e02040fc87711736508c03240d1810207e40058c710d520aa2045c6a918ea02ec00b808b0dde3352064c0c9003a08b2064c025019100d601284df006a007417580c98d5202040e485cd03f215d431340358cce21cc91e848f269e01741c983a7075a02040f9803503d607b43348c5b0d5202ec00b808b0dde32ea063c0cb0b22031c0b080c8819733dc11c8245047e3992063c59126c9017e1cd805e81871aac89787832aa5030608d8456817f002c34740b98ae6047410185dd25b102ce059899a816f163410182131e6900f62b5803c8167198c07d8663077e26242c689c501660ed41d486070cc6080c2f480b711223cb47c482c304f2171c8c490570ad225149f680de816f27142f4858d01660ed41d486070c6a3e242e3835e816727144c485e90cc6181c19689071f8e0ea44ea8973016304b4056c20305a20ab40cf8780815704ac14340a7824a297a050c01d0792195ca8e409da8de180c2cc409b8d0e0c02045c6670385020e29982d480ff0b7c2f94071803a084a036c1f90c75019600490e680b74c340c44003846a000a02cc1f90101015e10182a70daa0d2a02ad25309fe04ea012cca1258a1544299802500aa074c0cc91810a4a195c111880e80ab009452c813880a74fd4258402589b24b142a88533003a00940aa80711d6e140c9f884510ade23f40bd80f10699009602a8057037e009400a92c50aa214cc30f872f116e21ac078830914b20bec11a8003130244cc02940558aa214cc02a806c80af154429986d100ab195c059852080a73a1c6ad8e5b047e112a026d3130b8e1a72024c329022500361d685390f7613f402d800c808b19f412e403f8492175c1e3954e80773c642d3402d85821092010c563261100763028665003a15bc2b586350092181400e856f0c6a15ac33291d6803b00b43028665003a159c2b087230c6a18b48eb91e104f23da200ec6050cca007423c856d007e0114029803b01f23924332860506c20ccc0268825242a00842d2892711e205141ad403b8c0a00742b68665008a014c1b0802d184a00ec317401d803a18b2029c6050d6e1994983802d0d6e15c423c8c250e1e014c23b804d0c0a1994724921503b240f43a781bd064a2f9c81a801503e22782029c04d27a100fe3b7803e809b1814332804d0ade15b48029057212e))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c5ad40cd818e033404880210b1a2ffc5b2820704262c1c1538f14819b1aec000806d018f19fc82b93050c36158c31940bf8c06081c96c948a816b3cec44883f11b6102be9cd8cc716ce4d045844091802e1594048406d8bd2176c583402180421aec03692ef00020f8c2c68305015e1e24171802a815f181c1f1867f08a20f8c31a951d11220d32015c67f260a186c2e7402180421aec2c680010b124fc497780af060a0d4c16e82e307c619fc331802b182e186c2e8402b8cfe198c23f90e901b21b1401540af8d7602bc157856727e102be1a28c6c8143005c940409b89de017a04cc4ff002d025e16886a90efe1ff4042400198da000400e817b274631aa048c34527e1000604881d5010207e400e800b00020acc3b88bbc8127007463240918122007400a8009069e05c4993878929ee187c0499507198219b4878880f04e1024e004821c81230054345830f0295016e02d9460810f54742e3870880cb08842f181790406093a030c12b0c5501566e38e0d0b6e3892000c35306924bfc93181d7000100fe00e85d88077247c01d803f0016015491d403b807600744ab403b807e002c01d8055902a20d404d403b80c2019448e8919007e01541ab80150d12002c04c8093012e1994a6682c1007610e47b791111ca900ee302858100764f04a668665007e01541ab80150d12002c0488099012e0b041c38263162a07a47b740658132025ca08892880c30074030891d016a20cc409803f00aa0d5c00a8099012e255c2bc834f131a17ea030c03f00aa0d5c5bc801480ab00fc030801d00160154043944711cd015601f800b015e018447782b300aa01940508964815f007401f88ef015e0acc473867100c202fa057c0af010d02863fa80a0810f00fc030806500120074477808712b502be0fc8203040e00fc030806511de232c0f288a681430c4c48e40958012026a043c7f5001e4c0c48e406191de20cc00e80610ed2024c04b8095010e028446a94f7015e09ba050c8130ed2024c04b923b01990256409873f123248ec01f82b3012a024cab488a1150a24d2030c8330fc600fc04a8099018e033c03082b30142252a030c0990126498ca30827504264c341618b15037633d40308188819f20cc01f8919056600fc00580c7102648ec36a946111b64c3442683d8819b24dc46d40c7830a00fa05ac03f0016026e007869280ab4e6c927923a807f00fc04d8869007e026c00e88d500aa02540498125031e1d04828935b05a100fe00e803f040e02be0ff88bc807f015404a8093003a00fc09280ce80ab015404d801d098d026e492809b0a5602d204dc9250cc6233c0938095013203443a0873d20a2416c0668925018e19fc057866300aa2274497812d25a60ca447287af26160d3ca3382c10136146c30e80a30b7e07da068c0af00aa025404980d1113a2a1449740d180aa02540498193112a218c09587e509ca2262066d1fb0a22122449640c7818e015445280af12a6025404c80931292122419740c7819a02bc04c8097018e20643f480d3003a034429793eb123103460578914818f249405780d101a6007406340d3812a02644a785131281031e04a8099012e48eca08894b123a47ec34080c681a302bc4928055012a026404980970fd61d1400e891f247650444a5891d0a5e1a040ca951d10e1033602a80cd0fce205c450923b003a227a066c0af00aa227404a80990a262262065d30b0a2a519a063d51d126102be492866303f9015602a892481471a0c06940a1a3f624c202ac32b119e2d8201fc88110f6024c04b923b0ece24da015c02b0cc100f6191848107fa15da019c1c10209005e0ea80170a7200f4050401783aa41d48b5916d007a015400b9075007e2214019909325f2028c4e284e70939028e09c84ed0146417c03e403f827200f402a801720ea00fc2eb81ef13ba02bc9ef80a2815f30744918b8e814701ec2748d64807f00f402a801720ea028c01f89c5015e0f1ca6189a904661d5201fd005007a028c0a0813900aa41d41b780c723ea00fa063d005027200f4051814100aa41d406340af807a050423e89c48147401409c803d00aa41d40518751019a0784124836f015e032a066c7510272530c75d823301da00fa051c139007a41d40518f37298608cc06680dd138903368028f3700aa0dbc28040a3a00a04e401e805520ea034405193df018f08d406340a3a00a04e402a801720ea3de48fa81e1014613541b78b8909ca0332068c03d138a4f7c0f040a380fa175c11081491da23b347658e4712223b3a01ed00501461acc1b7803c817b08f4a1240a3803a028c0eb80d0814740141b7890f00aa41d411a80bd003e0b0c80680a2817b243c05e83e108e615c201fc24105da140401f40cd938a09242598d64817b118441f4055802e03344c4805509d22b348b7833f03aa03ac07480bd002e262402a84e904222b3205ec98904621de45728ae30ae62b8435180bc81d303340ea80e9247901564c4801720ea015438b8ab081d741d455840e9915207cc9a7405583aa033429c80e91432086402a848f053d03a6066853901d2046c0ea888920ea28344c48017091224ac29f854302aa288a074c8c9019b005c83a81d5019a03a44c483cd259a1f4c3c180ab25a62ac2074c989142a0f4c18b8ab2819b262400b84e515b9022e145948c802f) (ReplayFast.packedGroup 6 0x20ac0c781af02ed033600c92148193007460c8c8e814b00b4546825909e61a4441987cb0192089453892e10c92029425840c99432006429c802d151a016c52684f30bd6095c90a8a2e814b0e6c028402d814a014401680a514fa13a402d83e3019214d454483c70bb6286403d8203019a3832064c02d22d90296052805b010d029609c8125005a0f8c064807b014a13bc62640c9803a04e4092802d07c62bbc58284ef07360ed475240a5a7be359204fc05f00c700745fe402d89fe089426f802d19060324030872902da01ec57d402d89fe137c016806300f601d403c822500b62b1450c830d15de4b3464c80612596120c3e487d30c8e0af415f87290f261f5c3a281670322051c0bb87350e761cdc01e87f307860e541bf84d70892152c057833b06b500b600c805b09fe04e4112809f0d2a137c1f1816d0e521dec16682b9014a29ec2b785ef005902961f193de813f0f8c53d856f014a356c80480890e8e027a052c3e300e64a4c8c88e8881072d9c25b8cc280b7020ca3080a518d602040dd801d00b5029683c8083803a020c048c0bb177a002c10b408398d6005c27f8049004e137c0418bb114fa320c15d801d067a0e6c6554083802e012426f8083012225e44d782bb003a0b3c4fe82070165024604180170092009c26f8091003a2ef455b805f8406017a048c01d0121020e00b84ff0092009c26f8a71174a279c18f814925aa1e040418aee812304ac241944f12461e0409987d10b45020e396816880a3007454340498a06005a01ac5ff009100ae1698014803300d433286b10d5a0064028821323da07a414440198032024405286630cce26043318df2803300d487686ad00321ac4041828d01221994331802a8123029401a80f10032199435886630d5a035414b830e81071d4401ac0f9012203cc3328667076a009c0418034812311e404840a5812202944b3809081f3024433186670e4903ce04886630cce02943928ce2814b198c333847908cd024600c83848107102c2008d30806b34bc2018d3c8033198c88680190016349a00cc6630cca0064052864480330294332821300320dbc49f40198cca198c10980188057191467f40278056009c00b80830cc615ac9834027804e024401586812a3a00d44e28c0b159a03f41d983630056020c07c4035810600ac07c8a54804f2b3404880fd004e03ec1684027804e02443c087d100561a04a8e8bdd18164bcc4e240278122009c4e28acd024a03f416880f3006a51da07ec08303f2080c9cc8c0e81e71dec3c990fb01e503e629d941c8123304400e8c0f159a1774048802706d21be207bc6a9010a080c9b54091812203ce295802b0cc648545984091959a0074607934110021e5c295808300560c5487d8bce81071ad4359802b01e6163459d8083179e03dc0158b31040e304c2fe8663004e03e43068c1122da137c28f8a53012251dc07dc125138903e635a8c1301ee2cc41038ad3170e0b0456682a701f218f49ac8333063a094c2d0849081f30a9c35a85fd11d60b2c199877f0ed60c72041c02b002e137c3598663003a020c60785a90a3e02444e2802b09fe302c12482d10f021f449668c0881ef1ad401586b32add03cea218c0e812300ac27f83628057305400e8c0f005616aa038c00f054900ae01589c4805b16c425a8d5e804700b40768095106601c401190e9003a0cc40c1880e80e301c400487f9003a0094a7b809129c6202a048cb29198a02449cd407180120074012830700e252f4405407186e21b5459e406d8afa15ec42d806c805b020403880ed02e2181c076802321d20d4c012886701b2432c30d808125560d3c016409186e214b4659402381f219fc34380ed003a008c5e380f704062aea011c64d077e19fc34380ed004a1a1463c801d012233243a180f329021de49c18a91095a008a07cc67f0d0e03b43428c79003a02440128cc90e8619140b580f78cfe1a1c07680251c9603cc5dc83b313c103ce00e80250cfe1a1c34280f318f21d0c5d68c9d00662bda079c68701db03ac00a40918ae615e46684033866a1a9405c402f868a37340eb802f292200cc367402f83aa02440758025007e2784aa483270cae196466d903b005e26040758cc90ba6315463084e50b1d00be0128189005e0fcc3ab85390f722cd4304825e81d7007414b934d065a060c30b40e985322f1202ac26700a9037600b882c81a748fc18240b7801202da068c52b231226ca010c2070041033e32f94d6819b3de479940c78cde1372062c68928c20d0c0819262817f084c04040b78c7618dc32190d6807700ec0a140678076019a05ac03b0db102be01d80c480db00ec370403d80761b6a015c55d001200ac419809480571fe49cd86d50baa2ce4095832913a2307a010c6030d95004e2c686bb00020f8c0108091042600ac659801280571e24976802b05c6546a009c0b5160e008405a8aa50c06024405786bb1ed215248588f1d000201b415183e30cfe16343318573017e498455b88010eda03cc136825308a2004c01e83bb09260b1205ac0af0d7602440108f69000201b4063854907c602d405b40c78d7600041f18450815f19fc82b84df0d76000406685db018e02440108cb3015e20043c180cf054a0b4452681251375033e0108cb30d76000406685db018e16341098f1507c6114479a83c715f6)) (q (ReplayFast.packedGroup 6 0x148c00040758a4e0002027c54f0001012e0c08000807b14cc000403b8cf6419a01bc00f02e9009619580e080470d340134009a1f6008a003c6a90a56031c01280c90a0e21cc2478043000e1a24160800924de0e4400280d90216012c0c39133004e137c03a8037007a00ec038804f066643f201dc025000e14ac066803a809f04941ad87930f2a1fe439f877b0e565444920811f2a7e1654054403d804a031c00380c9091e010c06c812501020b0493780051fe6080c01140078046010c05a82bb010603ac064852b01b2001c18592d5225a04940a4877900e2396c3c28327046e193c834803d066654ec1908ebf009e08ec6ba4025803a00140648025018e123c07680d501e205d43dc83930236024c04a40f181aa001407580f10c1a0202078c02701aa03ac33980ed0d52025404184590402008a076c52b019903ae0648025007d01de19c8ab4808b00745f1402f9aaa090c732400f804a000405280830912003c04a801d000a02042ba86a3005e45d403b80b4801f029400e8005010215d401280010d46018c021808303ce02dc022800f01690386164817c81bf06fc06f80db00a1037e06d806304b611fc8d740dba57e0abc23b847f0d5d01e603c8000800b001463940d1800a034206cc00513c103560028c788197001432240c9800a174a063c005136503160028b74817f00144c040bb800a335a05bc00518a902d60028b9e812b00145a44083800a3182040c00518f901c60028be880870014535403f800a3202011c00515d10066002803e8027176c013400f8d0e0d3ca3281cb0f120b04194933b003a033428d80cb00320622005c48f000100261608042800b00740028023017d00160078005001231d2002c607004600240028a8f0016439c0f38c9b0a620ca400982c101060ee2002c00b21ce20cc3bd8023065203344e8852b000a07e400980b705a2520c09688788047002c01190e70a7603340388009052e2f8c0ee8b428047002463a800f81d600740118081109a002c038800f00122f8c12b8b4281030074076868706a643a404082132572181c06c8867229101c600e8ae3001300240f38070801316ac05a8009012a20cc3fc80bb03f24e6c62940b5816a02ee0388063010101e61988078816b07e4004809510661fe49cd85d50256277a057c521000102ae7c6800080e301c42c680be80f3181c03c404b891e04c49a78c2d00961f62052d3090aca029433f86d125de0d9491440a5850a19fc36880a52612140c01380ab015e4f7c06f40afa612140c27f80c0815719fc9f692ef05ba0132052c56f261102866c8850d1bf5027e05588fe813b009c00e834c813702d43d44093840e0272048c8af0001006600c82c481070064483407980324d4203ac01905b5019600c851e80c700641df405f803217ba02dc0191c91016600c921a80a30064705404d80320e32021c0190cc100f633e871880770b040624015953a1782009c01503aa0acc114400d803a04da000c01d0086004c5fe801300862b140098043137600ec013807b001a2dfc000830500ca4bb45ff400d800241e40098ac50076009c4dd807b007a2ffc000800d0a76013427f80e117ee13a41e38e0923364be4427404d80262b1401d802713762f74277809e807b004c031803b0026009c000916d158a137c4dd805f010e2f7201dc0010a0640140008503002e034a015c69f0755004e049801900020034009916d09be147a009c03d000200ac103860300262764026803b0a06009c04d9501192100ee4ec80130056180c1038001007a013434f803b00a21e0c35580590136009c91f829a80b332449a08aee80a30004168812b223e2e92026c00d0fee20047f188110f060b2c16882b902563244195926b192500f6000802b040e180c009803b0e16000427f916d001a02845df86570ae61ef4998811b072653fc168403b807a5232015c05116b6004c028802b16460ce415d863913b100ae00e805113b200043418b632626084c0138aa500f632cc000899f27be017c6d684ff169d004e0008c6d0026024a000c00d18d60134636800100460074426802b00b219b42ef805b129a2ef45b18095106620e4418877b10121f54661857906a6003c19b855513fa32ac29f80d9078e0b6432983590916036c2de938f018e18440f182cb040a00ea02dc059009a000463585df001a31b4011884d2a862d0202cc00d009a31b463580230b8600ac0268c6d003a2ef45bc8cc0805731ac021802a809b010c635801518d6013425b8c6b009a0024021801d17fa003c12b8b04809b0134028c019077e0032026cc6b003a2d8c04a88330ff200242c68cb32736020a021c1d5001900f619c877c805b0e6c013400d93b200b4013803d0086013404081f9001a024454393450129013602180510086032401e404394c600f405d809510661dec092805905a100f6016802718d6016c026402d805a31ac052812504b213cc06a80f128b227bc8858691033a45741498833106220ec15e82bf0e7e1dec3ea872d041618fc0b68167008601d403c81b5031e05dc39a87390e6e1c8401e878d015e05441e183410a8e4e3a078c05b00c5035627980a5024a02ec2f28095106620ec3fc873f0ef61b542ea872d023e54fc10480a98c7e05b40b3807901aa00f41cb86a9032e064405481af0b6a1bf206ac7010e6a) (q (ReplayFast.packedGroup 6 0x3c047884500fa0ce408040018072037c9ef8000804b030c6f04001807215bc0008025007200f406f810b0105009601d8039007a037c040810b07be08d406b80510c250006022803b0002003c01c803d01be044c01294e928aa22ac02e8081006e0f72012c001007226240078aeb0a76039c2b28edf004a150c025402580ee01ba000c00f15d61a7c01c8989007a159408180f900b617f4022803b000221d401280a31dbe150c55a8aed0a5a4ff2051c039007a037ca2a8b77204a0202022c56f0071005600a8044800b028c002410d802a46ba059c0b30009041e00a85c6820b00542554103802a515a080c015041d03fe00a8a7a81fb005425140fb802a3c7207cc0150d9103d60028015245103ce00a8b8281d74c4c00240e5921e0012070c0150b59014600a805081bf140c00240dd8d06001206dc6810009036600a8ac681ab00545ee40d3802a291a067c0151581032e00a8be4818f00545f140c5802a283a060c015149d02fe00a89bc817b00544b740bb802a270205cc015159502d600a89be815f00545c040a9802a2cba053c0151809029691f80048143005406980048117001498980ec8113004453940878022285203ac4df00e7415c0024071800a137c88f406f802a2f7a025c32b009603d2000c0150a761594195804b0002073c067403b800a1a7401d4059801e2baa01dc03b1f3201bc02c8f8a80df01bc03884c31bd101c6037803b1f3203cc8498f8480df001401d916c80b303fc0638de91e6e3e1201dc01d00b23e1401e803b01c10166060803d89fe001201dc005007a37a492c803a807b00f4024d259000900f600290ed211e4f7c74b8edb02c2140c7cc403b80e600ec8b581f48077001401d84ff0a0643546f4807b003a028201dc0051f3212fc01d8e9721d63b6c0b190ed1bd100ee0b281611bd2423c76d4039a00a0012019c015010e001200bc0150609004600280a5002e2be400280150042029400b8baf18962f7400e8011189e328c05c8033049a17f42448b59007a0162015c01d189d005e01c8017003a00545ee912d13d1005e01c8021002e00540028bdd225a004401d4017802a2f7401c8017079a00aa01dc01517ba0ce408e87790f0a00ec4f5403980422e5200fd1912032409400f838b011201c4057402195ba00746278015000a48fc024802100f62f7462580ed00ae049401c4021800a007405289e913e202cc07680208073001410180390165012624c8005003a312c09283cd045a48fc1018039815201ec83082d0805f007457840178bfe2bd200ac0050092036c00e80bb01ca001400a821300ea075409c80bb002e00bc04c80eb01aa355420f8e70805f084c03a81d50272029c73b4015800a02d4109807503aa04e41818017002a00e4804887f005e39dc03e8871011611c2017c005016a01d40ea813901760c0c04c822f005d00e603a81d5027202ec73580991e59005600281d5016a0c0c00b84df007200540378ee88177075400280b513120c0c03a8add15620f344918ade802b01d400a40b5800a00dc02480b4815b00b405640b7816e3aac07e8ea0816f04040818ea2816b075403a80a70272023a050c3b50bda3e12017c0bd005d02660768095803a21c2041d093003101c680c902500e200c405b407581320012038c0710106025405080d500ea3652050cfad0a1a3bea04ac0fb01d60282041c08301f603ac70040839c3603547d94071822a04a407e8082803302d46f280b500323e4201fc12b00c21b0a01bd2ed0009006607d8f8a801703740024009a2da001600e8004800f01ec12840058016001404a8037000e031434f80190d561e5c00480708033036c0078019003a029c065800b007e1a7c0874067857e019a002c00f000902d605a80f9020a37a205ac10d1bdd02060408de302023e0a040c10701fa3792002c005008700f40664005816a05bc00e8005010217fc05d8063000e0ca4355874513a2010c00380bf032102d604080df003a00140318007267a02d2061cf7d02063dfa05bc1bb29f1020e7808fd30a1a3f3a03ace110a1a386a027c00f1f29002e0058037801e00fa005c53b000a018c19582a509be00dc025800b009e197c000807529a6007ca2a9126809f14ec1958f9f039e203c2fa804f0ae100de08b8063000a0a940ea80710d3e180c10380830a8600dc05b852d015751dc25480c2806f19d408b820700c60a9404080d9015202ac1c9803681574a243fb88011fc61e5c35f835d0c160a8c9e3400b801602ac03a925b009e522208bc0630129044e0ea858281eb48bc00040b58aea17fc350879b016a546404140e188f6276a047ce9d01c23a448498e9301f204146ad8e9701ea023a070c0eb01c23a5c97c8e92814f0754089811701b60754089809f003a21c407681cd042621c41da8f2d005a029c23d4117809202fa089c1d50225045671185531b35044e04c80d9024a0264021410f800e51da006c479001a0264043410d82023e6a085c50505621a62010c69f004104261f183ca804f0f14013410787ca009a082c3ef004d040e1f5802682030fc401340ff87ea009a07ec3fd004d03ee204802681f30fdc01340f38802009a03dc07b004d03c62f1802681db17a401340eb87f6009a070c3e9004d03562018026819313bc01340c787ce009a054c4e9004d024e1e380268003) (ReplayFast.packedGroup 5 0x120c92f4049857e121c3724027802600e4011800f00ea009a01cc203012d009e01385dd040617542b98039136a0e641ce92cb05a21e043e892cd095e121c631804590aa201400586bf0b7216ec2268069043e026c08440398ffe20043e887832805009e2ee8573005a0ab2009c989004600340958075004e1aa40528013005a4e5c3ff87d10072192425840279312008c0078aeb000a03ac095800b0ce615cc009802d01924dc43e787c90ffa20247f1859d0b7216ec10480272592019c360403d8016207c2874039805a12c401c92c88077002c110833928920b5c42b86470db900061948000806314c401f40198066000c00c402581da02b2005c60d15ce003430680a5001601ec4ef400b8c161834005800d0b5e029401d80f1003a00f470680550126009401892b3196e015c1728b5e807702344488141009d002e005860d0171002e30680bb007601bc04980f10b5e182c03d800b007a383420f88910c6500f697c83df0b3e18cc30380fa8077029400285af01e500e635484a1093e01ac166400585a60032000c005000100de03f800080630b8c000402585be0002011c0dd001900660088a2a802f00242b780090ad6033406d801701d603d4160804d00be4fb407d8632802f036c01980eb27be0272006c0170001000e000800f0032003400182610272041c00e80eb042600940438aeb01921a7c01b85310062008c13582692459008e00e8e7327be15bc07f85650ad6007c011403794363ba401685e700a500c6298835d00c21e4a012c00104c20074109810701d60064006800302720a9c03d802104021784064943721f5008673388911aa900660008017014a000400b80211312000c083801d003100860108974803307fc168877f0ffa00644bd808b005a4bc200cc531004a276a006c0010006041c06a800d131202f4298801b0032009604580ac803702840004019803a02fa006c001000603541308017001a031429880a50192007407e810527ed00360008003002e07fc05282d10f021f4406a80c900de120c9798053005a007406040038202027c001800d012a039404c81ff14ee180435084990d9500360018a77013e0a9c130801d01ca21c40e6807b01324ccc28c40038bae027c00e87c710e10006024803901be00740008159261a044400d8037046a433c875908f0032479c001800f011e162c4c48aeb001a4efc0928a0d06720312006c037003a3e04012800d07750066000803700060004847801880070f741ef803101ae0572000c037007200f4000803b00fa175c0018221013d00ee01c803d000204e401d8e8f001e03e4086403b807200f4000813901be)))) (q (q (ReplayFast.packedGroup 4 0x1c002801d001e02240098b73146202a400a80f100762c9406e89a300ea00a603d8030802b04b400e80a9001e2dcca1980a51649004e0198003000f00cc002801300b2003406e800f003a2dcc5028c4f014e00a409582a705a21dfc3ad80eb01e2001a009c005002600745714013803a0034009802b02560052015c00513b5005600a8005002600bc19980dd00ea00d416887810fa200aa01ac00501c500be005867300821b04153885510ae268c3bd880702560b341688647048e50aa00ac013001619cc00280150666007407e80bf025632f200ac01d000a03f40098015015e02fc09582d10f021f4406e80750057225c04840158016001415d822116d2005200cc033000a00ba009c005006600aa002c0330b1a0014009869f0072177401a8307010a1be43fb80f71fc6204415c8019065649ac62940358066001401a85ff18a500d60198005002600e404287f71fc62044006803518a500e6019800515b9004e0028012804f03ac03d40138066003c62b4005800a003c09589e30026001409693d880271a7c00280130406016c03285fd094e02aa002c013000a009c007820301de00e42ee82030baa15cc35285ff121a00941688399073a1de43c087d1008a27ec24184af09be01cc06e8bcc808b2154402867300161afc2dc8049008a) (ReplayFast.packedGroup 3 0x19407080cf01a603b40584001806600740118001000e0014031887100ea00cc30380890652010c068857f29062a3a005c0c9005100060198001001e00740c58011002600140118a0500ea0052000c033031600440968531000a1a7c000877b0f96547c9c182cd0c9212bc038801d01d10006005867310aa1b0400385af001a0ccc0004015804e00c2009c007000a16bc00c8059003a03640098ab901ba262403a812b00c6286c2988329058200dc03087290f26059c9b4835a8027007445d80d900160984a248ad310aa1dec9c192d31436011c090807900da121401e4007806600140038013003a000c55340138066)) (q (ReplayFast.packedGroup 2 0x4e400180110a6204b40168025131200cc008812d0a62032401f8ea50ade15ac2b280ff003e02da001c033000e0ed40198a5f0066000c09c80b3005a04ac75480ed1425001e53289db00660224000800b002e2c2a002c00500020394065400580660354000800509be032400480b4800b00cc06380d5005a) (q (ReplayFast.packedGroup 1 0x140328002800b000c0318001140204ac585807b000a084c5b681ff054e008486a80091b4a00cc66f400980664102003c03318a1000e0198007076a) (ReplayFast.packedGroup 0 0x1b003a005c0008007000600044ee40038192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32793 : (runProg 6 (evenMask 217) (s32793,get4 s32793 0) p32793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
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
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h80 h84 h87 h90 h93 h102 h107 h112 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32793 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,(R Z4889 u76 76),Z877,Z877⟩,⟨Z1833,Z5630,Z1833,Z1833⟩,⟨(R u62 Z2781 62),Z6860,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z164,(R (R Z4035 u76 76) u117 117),Z164,Z164⟩,⟨Z1121,(R Z5024 u107 107),Z1121,Z1121⟩,⟨Z2083,(R (R Z5752 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7103,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4490,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R (R Z5163 u84 84) u107 107),Z1393,Z1393⟩,⟨Z2282,Z6115,Z2282,Z2282⟩,⟨Z3375,(R Z7390 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z635 93),(R Z4749 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1689 65),Z5437,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6760,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,(R (R Z7739 u28 28) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R Z4919 u84 84),Z926,Z926⟩,⟨(R Z1865 u116 116),Z5670,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2868,(R Z6879 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4107 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2143,(R Z5779 u117 117),Z2143,Z2143⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7145,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4540 u38 38) u102 102) u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5213 u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2342 u125 125),(R Z6554 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,(R Z7530 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z689 80),(R Z4776 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1735 u38 38),(R (R Z5463 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2586 u58 58),Z6795,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3635,Z7777,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z977,Z4961,Z977,Z977⟩,⟨(R u7 Z1984 7),Z5700,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),Z6898,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4170 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2183,Z5823,Z2183,Z2183⟩,⟨(R Z3233 u64 64),Z7206,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4607 u107 107) u117 117),Z493,Z493⟩,⟨(R Z1579 u29 29),(R (R Z5260 u38 38) u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2412,Z6714,Z2412,Z2412⟩,⟨Z3454,Z7581,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4834 u76 76) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1765,(R Z5484 u117 117),Z1765,Z1765⟩,⟨Z2652,Z6813,Z2652,Z2652⟩,⟨Z3690,Z7823,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,(R Z3974 u76 76),Z88,Z88⟩,⟨Z1076,(R (R (R Z5003 u38 38) u102 102) u107 107),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7054,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4330,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1370,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1370,Z1370⟩,⟨Z2244,Z6010,Z2244,Z2244⟩,⟨Z3325,(R (R Z7255 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z550,Z4704,Z550,Z550⟩,⟨(R u80 Z1635 80),(R Z5283 u107 107),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u112 (R u80 Z2484 80) 112),Z6742,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3519,Z7614,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4857 u38 38) u76 76) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R (R Z5600 u38 38) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2675,(R Z6839 u28 28),Z2675,Z2675⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z884 26),(R (R Z4900 u76 76) u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1837,(R (R Z5653 u38 38) u102 102),Z1837,Z1837⟩,⟨(R u126 Z2816 126),Z6865,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4052 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1126,Z5031,Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R (R Z5757 u107 107) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z7121,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4506,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5168 u84 84) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2296,(R Z6254 u28 28),Z2296,Z2296⟩,⟨Z3382,Z7497,Z3382,Z3382⟩⟩,⟨⟨Z647,(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),Z647,Z647⟩,⟨(R u65 Z1698 65),Z5444,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6766,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R (R Z7746 u28 28) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,(R (R Z4926 u38 38) u102 102),Z942,Z942⟩,⟨(R Z1869 u116 116),(R Z5675 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u120 Z2914 120),Z6885,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4124 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1196,(R Z5071 u84 84),Z1196,Z1196⟩,⟨Z2151,Z5788,Z2151,Z2151⟩,⟨(R u62 Z3191 62),(R Z7150 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4551 u38 38) u102 102),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5220,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2347 u125 125),(R Z6566 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3433,Z7541,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z4802 u38 38) u76 76) u102 102),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1741,Z5468,Z1741,Z1741⟩,⟨(R Z2610 u116 116),Z6800,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3644,Z7800,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,Z4981,Z986,Z986⟩,⟨(R u7 Z1992 7),Z5707,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z6949 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4186 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5122 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2188,(R Z5833 u117 117),Z2188,Z2188⟩,⟨Z3256,Z7218,Z3256,Z3256⟩⟩,⟨⟨Z503,(R Z4619 u107 107),Z503,Z503⟩,⟨Z1586,(R (R Z5266 u38 38) u102 102),Z1586,Z1586⟩,⟨(R Z2423 u48 48),Z6720,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3495,(R Z7589 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4840 u76 76) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1782,Z5498,Z1782,Z1782⟩,⟨Z2658,Z6817,Z2658,Z2658⟩,⟨Z3707,(R Z7828 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3983 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R (R Z5008 u38 38) u102 102) u117 117),Z1088,Z1088⟩,⟨Z2030,(R (R (R Z5728 u38 38) u102 102) u117 117),Z2030,Z2030⟩,⟨Z3018,(R Z7085 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),Z4352,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1376,Z1376⟩,⟨Z2251,Z6031,Z2251,Z2251⟩,⟨Z3333,Z7273,Z3333,Z3333⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4733 u76 76) u84 84),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1643,Z5290,Z1643,Z1643⟩,⟨(R u112 Z2491 112),(R Z6746 u116 116),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3528,(R Z7648 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),(R Z4862 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R (R Z5606 u38 38) u102 102),Z1821,Z1821⟩,⟨Z2682,(R Z6843 u28 28),Z2682,Z2682⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4909 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1848,(R (R Z5658 u38 38) u102 102),Z1848,Z1848⟩,⟨Z2838,Z6869,Z2838,Z2838⟩⟩,⟨⟨Z194,(R (R Z4080 u38 38) u102 102),Z194,Z194⟩,⟨(R u7 Z1135 7),Z5045,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5763,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7129 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1475 93),(R Z5182 u84 84),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2320,Z6422,Z2320,Z2320⟩,⟨Z3388,(R Z7512 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4763 u76 76) u84 84),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u65 Z1704 65),(R Z5450 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z6771,Z2570,Z2570⟩,⟨Z3614,(R (R Z7752 u28 28) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4931,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1894 u38 38),Z5681,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6890,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4144 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u120 Z1223 120),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2160 u58 58),(R Z5794 u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3206 126),(R Z7156 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z473,Z4567,Z473,Z473⟩,⟨(R u126 Z1546 126),(R (R Z5247 u38 38) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2367 62),(R Z6622 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,Z7547,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4809 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,(R Z5473 u107 107),Z1754,Z1754⟩,⟨Z2619,(R Z6804 u116 116),Z2619,Z2619⟩,⟨Z3651,Z7808,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z996 u28 28),Z4986,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1997 7),(R (R Z5712 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),(R Z6997 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4212 u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5129 u84 84) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2204,(R Z5858 u117 117),Z2204,Z2204⟩,⟨(R (R Z3260 u125 125) u128 128),Z7223,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z519,Z4644,Z519,Z519⟩,⟨(R u93 Z1595 93),Z5271,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u112 Z2430 112),Z6728,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3503,(R Z7593 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u112 (R u80 Z794 80) 112),(R Z4847 u76 76),(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨Z1790,Z5588,Z1790,Z1790⟩,⟨(R Z2662 u116 116),Z6823,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3713,(R Z7844 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z5013,Z1103,Z1103⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R (R Z5739 u38 38) u102 102) u117 117),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3022 57),Z7090,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4428 u38 38) u102 102),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1384,(R Z5151 u84 84),Z1384,Z1384⟩,⟨Z2258,Z6066,Z2258,Z2258⟩,⟨Z3351,(R Z7288 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z620 u29 29),(R Z4739 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1654 u128 128),Z5301,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u112 Z2501 112) u128 128),Z6752,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3546,(R (R Z7695 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),(R Z4867 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z5612,Z1825,Z1825⟩,⟨Z2690,(R Z6847 u28 28),Z2690,Z2690⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R Z4913 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1855,(R Z5663 u107 107),Z1855,Z1855⟩,⟨Z2851,Z6874,Z2851,Z2851⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4087 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5053 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),Z5774,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7133 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4531 u38 38) u102 102),Z436,Z436⟩,⟨(R u93 Z1485 93),Z5209,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2332,(R Z6538 u28 28),Z2332,Z2332⟩,⟨Z3415,(R Z7525 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z679 80),(R Z4772 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1720,(R (R Z5456 u38 38) u102 102),Z1720,Z1720⟩,⟨(R Z2581 u58 58),Z6776,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3620,(R Z7759 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R (R Z4955 u38 38) u102 102),Z971,Z971⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5694 u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2939 57),Z6894,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4154 u84 84) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,(R Z5096 u84 84),Z1235,Z1235⟩,⟨Z2171,(R Z5806 u107 107),Z2171,Z2171⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7179,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4592 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1560,(R Z5254 u117 117),Z1560,Z1560⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6650,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3447,Z7557,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4829 u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u102 102),(R Z5479 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2634,Z6809,Z2634,Z2634⟩,⟨Z3666,(R Z7813 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,Z4996,Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z7040,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4236,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1364 u28 28),(R Z5136 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2212,Z5883,Z2212,Z2212⟩,⟨Z3319,(R Z7250 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4688,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5276,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2443,Z6737,Z2443,Z2443⟩,⟨Z3509,Z7605,Z3509,Z3509⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z4851 u38 38) u76 76) u102 102),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R Z1813 u107 107),(R Z5594 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2668,Z6834,Z2668,Z2668⟩,Z3719⟩⟩,⟨⟨⟨Z159,(R Z4018 u76 76),Z159,Z159⟩,⟨Z1113,Z5019,Z1113,Z1113⟩,⟨(R u120 (R u112 Z2073 112) 120),(R (R Z5745 u38 38) u102 102),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u57 Z3032 57),Z7096,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4472 u38 38) u102 102),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1389,(R Z5156 u84 84),Z1389,Z1389⟩,⟨(R Z2267 u48 48),Z6090,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3357,Z7367,Z3357,Z3357⟩⟩,⟨⟨Z626,(R Z4743 u76 76),Z626,Z626⟩,⟨(R u1 Z1668 1),Z5312,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z6756,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z7714,Z3563,Z3563⟩⟩,⟨⟨Z864,(R (R Z4874 u76 76) u107 107),Z864,Z864⟩,⟨Z1829,(R Z5619 u107 107),Z1829,Z1829⟩,⟨Z2744,Z6856,Z2744,Z2744⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z879 26),(R (R Z4890 u76 76) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1834,Z5638,Z1834,Z1834⟩,⟨(R u62 Z2790 62),(R Z6861 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z165,(R (R Z4036 u76 76) u117 117),Z165,Z165⟩,⟨Z1123,(R (R Z5025 u107 107) u117 117),Z1123,Z1123⟩,⟨(R u57 Z2086 57),(R Z5753 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),(R Z7105 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4494,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1427,(R (R Z5164 u84 84) u107 107),Z1427,Z1427⟩,⟨(R u112 Z2285 112),(R Z6130 u28 28),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3376,Z7490,Z3376,Z3376⟩⟩,⟨⟨(R u93 Z637 93),(R Z4750 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1692 65),Z5438,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6761,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,(R Z7741 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z4920 u84 84),Z935,Z935⟩,⟨Z1866,Z5671,Z1866,Z1866⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6881 u116 116),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨Z261,Z4116,Z261,Z261⟩,⟨Z1182,(R Z5063 u84 84),Z1182,Z1182⟩,⟨Z2145,Z5782,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7147,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z451,(R (R Z4546 u38 38) u102 102),Z451,Z451⟩,⟨(R (R u93 Z1498 93) u125 125),Z5214,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2344 u125 125),(R Z6558 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,Z7532,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z690 80),(R Z4778 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1736,(R Z5464 u107 107),Z1736,Z1736⟩,⟨Z2605,(R Z6796 u28 28),Z2605,Z2605⟩,⟨Z3637,(R Z7780 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,Z4964,Z980,Z980⟩,⟨(R u7 Z1986 7),Z5701,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),(R Z6899 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4172 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R Z5117 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2185,(R Z5824 u117 117),Z2185,Z2185⟩,⟨(R Z3234 u64 64),Z7207,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z497,(R (R Z4608 u107 107) u117 117),Z497,Z497⟩,⟨(R u93 Z1580 93),(R (R Z5262 u38 38) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2413,Z6715,Z2413,Z2413⟩,⟨Z3456,Z7584,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z742 71),(R Z4836 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1767,Z5486,Z1767,Z1767⟩,⟨Z2655,Z6814,Z2655,Z2655⟩,⟨Z3691,Z7824,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3975 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z5004 u38 38) u102 102),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7058 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4334 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1372,Z1372⟩,⟨Z2245,Z6014,Z2245,Z2245⟩,⟨Z3326,Z7258,Z3326,Z3326⟩⟩,⟨⟨Z555,(R Z4716 u117 117),Z555,Z555⟩,⟨Z1637,Z5286,Z1637,Z1637⟩,⟨(R u112 Z2485 112),Z6743,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3521,(R Z7616 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4858 u38 38) u76 76) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,(R (R Z5602 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2676,(R Z6840 u28 28),Z2676,Z2676⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3795,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R Z4904 u84 84),Z887,Z887⟩,⟨Z1838,(R (R (R Z5654 u38 38) u102 102) u107 107),Z1838,Z1838⟩,⟨Z2825,Z6866,Z2825,Z2825⟩⟩,⟨⟨(R Z190 u84 84),Z4053,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,(R Z5032 u117 117),Z1127,Z1127⟩,⟨(R u57 Z2097 57),(R Z5759 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z7124,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4508,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5178 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2300,(R Z6362 u28 28),Z2300,Z2300⟩,⟨Z3384,(R Z7499 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R Z4758 u76 76) u84 84),Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z5445 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2556 u117 117),Z6767,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,(R Z7749 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,Z4927,Z943,Z943⟩,⟨(R Z1870 u116 116),(R (R Z5676 u107 107) u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 Z2920 120),Z6887,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4130 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1203,(R Z5072 u84 84),Z1203,Z1203⟩,⟨Z2154,(R Z5790 u107 107),Z2154,Z2154⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7153,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4554 u107 107),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5235,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2348,Z6602,Z2348,Z2348⟩,⟨Z3434,Z7543,Z3434,Z3434⟩⟩,⟨⟨Z703,(R Z4803 u76 76),Z703,Z703⟩,⟨Z1746,(R Z5469 u117 117),Z1746,Z1746⟩,⟨Z2611,Z6801,Z2611,Z2611⟩,⟨Z3645,(R Z7801 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,(R Z4982 u107 107),Z989,Z989⟩,⟨(R u7 Z1993 7),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6951,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4187 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5123 u84 84) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2194,(R Z5834 u117 117),Z2194,Z2194⟩,⟨Z3257,Z7219,Z3257,Z3257⟩⟩,⟨⟨Z514,Z4627,Z514,Z514⟩,⟨Z1589,(R (R Z5267 u38 38) u102 102),Z1589,Z1589⟩,⟨(R Z2425 u48 48),Z6724,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3498,(R Z7590 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R Z4841 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,(R Z5504 u117 117),Z1787,Z1787⟩,⟨Z2659,Z6818,Z2659,Z2659⟩,⟨Z3708,(R Z7830 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3990 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1089,(R (R Z5010 u38 38) u102 102),Z1089,Z1089⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z5730 u38 38) u102 102),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3019 57),Z7087,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4364,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1377,(R (R (R Z5147 u38 38) u84 84) u102 102),Z1377,Z1377⟩,⟨Z2252,Z6038,Z2252,Z2252⟩,⟨Z3337,Z7274,Z3337,Z3337⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4734 u76 76),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u80 Z1644 80),Z5291,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u112 (R u80 Z2493 80) 112),Z6748,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3531,(R (R Z7650 u28 28) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R Z4863 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R (R Z5607 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2686,(R Z6844 u28 28),Z2686,Z2686⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4910 u38 38) u84 84) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1849,(R (R (R Z5659 u38 38) u102 102) u117 117),Z1849,Z1849⟩,⟨Z2839,Z6870,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4082,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5046,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z5764 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7130 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4520 u38 38) u102 102) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1476 93),(R Z5185 u84 84),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2321,Z6446,Z2321,Z2321⟩,⟨Z3390,Z7518,Z3390,Z3390⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R (R Z4764 u76 76) u84 84) u117 117),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨Z2572,Z6773,Z2572,Z2572⟩,⟨Z3615,(R Z7753 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),Z4932,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5683 u117 117),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6891 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4146 u38 38) u84 84) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u120 Z1224 120),(R Z5092 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2161 u58 58),(R Z5795 u107 107),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3207 126),(R Z7165 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z484,Z4570,Z484,Z484⟩,⟨Z1553,(R Z5249 u107 107),Z1553,Z1553⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6634,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3443,Z7548,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R Z4811 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z5475 u107 107),Z1758,Z1758⟩,⟨Z2620,Z6806,Z2620,Z2620⟩,⟨Z3661,Z7809,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z4991 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R (R (R Z5713 u38 38) u102 102) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2953 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4230,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R Z5130 u84 84),Z1341,Z1341⟩,⟨Z2207,(R Z5859 u117 117),Z2207,Z2207⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7225 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z531,Z4647,Z531,Z531⟩,⟨Z1598,Z5272,Z1598,Z1598⟩,⟨(R u112 Z2431 112),Z6731,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3505,(R Z7594 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R Z4848 u76 76),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1791,(R Z5589 u107 107),Z1791,Z1791⟩,⟨(R Z2663 u116 116),Z6826,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3715,(R Z7846 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,(R Z4012 u76 76),Z141,Z141⟩,⟨Z1105,Z5015,Z1105,Z1105⟩,⟨(R u112 Z2061 112),(R (R Z5741 u38 38) u102 102),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3029 57),Z7091,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4436 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,(R Z5152 u84 84),Z1386,Z1386⟩,⟨Z2262,Z6074,Z2262,Z2262⟩,⟨Z3352,Z7316,Z3352,Z3352⟩⟩,⟨⟨Z621,(R (R (R Z4740 u38 38) u76 76) u102 102),Z621,Z621⟩,⟨Z1659,Z5302,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6753,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7705,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4870 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z5615,Z1826,Z1826⟩,⟨Z2735,Z6849,Z2735,Z2735⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4915 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1857,Z5666,Z1857,Z1857⟩,⟨(R u120 Z2856 120),Z6875,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4088 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5058 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z5775 u117 117),Z2136,Z2136⟩,⟨(R Z3120 u128 128),(R Z7134 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z440,(R (R Z4532 u38 38) u102 102),Z440,Z440⟩,⟨(R u93 Z1487 93),Z5210,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2334,(R Z6542 u28 28),Z2334,Z2334⟩,⟨Z3417,(R Z7526 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4773 u38 38) u76 76) u102 102),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1726,(R (R Z5458 u38 38) u102 102),Z1726,Z1726⟩,⟨(R Z2582 u58 58),(R Z6777 u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3621,(R (R Z7761 u28 28) u116 116),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z4956,Z973,Z973⟩,⟨(R Z1923 u117 117),Z5696,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4165 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5100 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2173,(R (R Z5807 u107 107) u117 117),Z2173,Z2173⟩,⟨Z3211,Z7185,Z3211,Z3211⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4600 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1562,Z5256,Z1562,Z1562⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6682 u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3449,(R Z7559 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4830 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1762,(R Z5480 u107 107),Z1762,Z1762⟩,⟨Z2635,Z6810,Z2635,Z2635⟩,⟨Z3668,(R Z7815 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3895 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u29 29),(R Z4998 u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2016 71),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R Z7043 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R Z4239 u117 117),Z334,Z334⟩,⟨(R Z1365 u28 28),(R Z5137 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2213,(R Z5990 u28 28),Z2213,Z2213⟩,⟨Z3321,(R Z7252 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4691,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5277 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),(R Z6738 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3512,Z7607,Z3512,Z3512⟩⟩,⟨⟨Z811,(R (R (R Z4853 u38 38) u76 76) u102 102),Z811,Z811⟩,⟨Z1814,Z5596,Z1814,Z1814⟩,⟨Z2669,Z6835,Z2669,Z2669⟩,Z3725⟩⟩,⟨⟨⟨Z161,(R Z4027 u76 76),Z161,Z161⟩,⟨Z1114,Z5020,Z1114,Z1114⟩,⟨(R u112 Z2074 112),(R (R Z5746 u38 38) u102 102),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3033 57),(R Z7097 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4474,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,(R (R Z5157 u84 84) u107 107),Z1390,Z1390⟩,⟨(R Z2268 u48 48),(R Z6094 u116 116),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3359,Z7372,Z3359,Z3359⟩⟩,⟨⟨(R u93 Z628 93),(R Z4745 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1672 1),(R (R Z5432 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z6757,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,(R Z7716 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z4875 u76 76) u107 107),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1830,(R Z5623 u107 107),Z1830,Z1830⟩,⟨Z2745,Z6857,Z2745,Z2745⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z881 26),(R Z4893 u76 76),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1835,Z5642,Z1835,Z1835⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6863,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z166,(R Z4042 u76 76),Z166,Z166⟩,⟨Z1124,(R Z5027 u107 107),Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R Z5755 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),(R Z7108 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4498 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5166 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6194 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3378,(R Z7491 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4751 u76 76) u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1694 65),(R Z5439 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z6762 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,(R Z7743 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,Z4922,Z938,Z938⟩,⟨(R Z1867 u116 116),(R Z5672 u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2907 120),(R Z6883 u116 116),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z268,Z4119,Z268,Z268⟩,⟨Z1184,(R Z5065 u84 84),Z1184,Z1184⟩,⟨Z2147,(R Z5784 u117 117),Z2147,Z2147⟩,⟨(R u62 Z3181 62),Z7148,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4547 u38 38) u102 102),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5216,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2345 u125 125),(R Z6559 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,Z7536,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4780 u76 76) u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1738 u38 38),Z5465,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2607 u116 116),Z6798,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3641,Z7798,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,Z4979,Z982,Z982⟩,⟨(R u7 Z1987 7),(R Z5703 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6900,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4182 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z5119 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2186,Z5827,Z2186,Z2186⟩,⟨Z3254,Z7211,Z3254,Z3254⟩⟩,⟨⟨Z499,(R Z4614 u107 107),Z499,Z499⟩,⟨(R u93 Z1583 93),(R (R Z5263 u38 38) u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2415,Z6717,Z2415,Z2415⟩,⟨Z3458,(R Z7586 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4838 u38 38) u76 76) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1768,(R Z5495 u117 117),Z1768,Z1768⟩,⟨Z2656,Z6815,Z2656,Z2656⟩,⟨Z3696,(R Z7825 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3976 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z5006 u38 38) u102 102),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R (R Z5726 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7082,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4339,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R (R (R Z5143 u38 38) u84 84) u102 102),Z1373,Z1373⟩,⟨Z2246,(R Z6022 u116 116),Z2246,Z2246⟩,⟨Z3327,Z7262,Z3327,Z3327⟩⟩,⟨⟨Z561,(R Z4719 u117 117),Z561,Z561⟩,⟨(R u80 Z1638 80),Z5287,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6744,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3524,Z7623,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4859 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1819,(R (R Z5603 u38 38) u102 102),Z1819,Z1819⟩,⟨Z2680,(R Z6841 u28 28),Z2680,Z2680⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R Z4906 u84 84),Z897,Z897⟩,⟨Z1845,(R (R Z5655 u38 38) u102 102),Z1845,Z1845⟩,⟨Z2836,(R Z6867 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4055,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1128,Z5034,Z1128,Z1128⟩,⟨Z2105,(R Z5760 u107 107),Z2105,Z2105⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7126 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4510,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5179 u84 84) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2310,(R Z6363 u28 28),Z2310,Z2310⟩,⟨Z3385,(R Z7502 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z657,(R (R (R Z4759 u76 76) u84 84) u107 107),Z657,Z657⟩,⟨(R u65 Z1701 65),Z5448,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6768,Z2560,Z2560⟩,⟨Z3611,(R Z7750 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z4928 u107 107),Z958,Z958⟩,⟨Z1871,(R Z5678 u107 107),Z1871,Z1871⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6888,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z294,(R Z4131 u84 84),Z294,Z294⟩,⟨(R Z1205 u56 56),(R Z5089 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2157 u58 58),(R Z5791 u107 107),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3204 126),Z7154,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4555 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u126 Z1541 126),(R (R Z5236 u38 38) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),Z6610,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,(R Z7544 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z705,(R (R Z4804 u76 76) u107 107),Z705,Z705⟩,⟨Z1752,Z5471,Z1752,Z1752⟩,⟨(R Z2612 u116 116),Z6802,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3647,Z7803,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z992 u28 28),Z4983,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1995 7),(R (R Z5709 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z6955,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4210 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z5127 u38 38) u84 84) u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2196,Z5855,Z2196,Z2196⟩,⟨(R (R Z3258 u125 125) u128 128),Z7220,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z515,Z4628,Z515,Z515⟩,⟨(R u93 Z1591 93),(R Z5268 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2427,Z6725,Z2427,Z2427⟩,⟨Z3500,(R Z7591 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R Z4843 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R Z5505 u117 117),Z1788,Z1788⟩,⟨(R Z2660 u116 116),(R Z6819 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3710,(R Z7832 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4002 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5011 u38 38) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5731 u38 38) u102 102),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3020 57),Z7088,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4426 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,(R (R Z5148 u84 84) u107 107),Z1378,Z1378⟩,⟨Z2256,Z6054,Z2256,Z2256⟩,⟨Z3339,(R Z7276 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4736 u76 76),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u80 Z1646 80),Z5298,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6750,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3534,(R Z7671 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4864 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z5608 u107 107),Z1823,Z1823⟩,⟨(R Z2687 u56 56),(R Z6845 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z4911 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1851,(R (R Z5661 u38 38) u102 102),Z1851,Z1851⟩,⟨(R Z2848 u56 56),Z6871,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4083,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5049,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z5766,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3107,(R Z7131 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4523 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1479 93),(R Z5186 u84 84),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2325,(R Z6454 u28 28),Z2325,Z2325⟩,⟨Z3412,(R Z7520 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4766 u76 76) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1714,(R (R Z5454 u38 38) u102 102),Z1714,Z1714⟩,⟨Z2576,Z6774,Z2576,Z2576⟩,⟨Z3616,(R Z7755 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z4933 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5685,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6892,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4148 u38 38) u84 84) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 Z1228 120),(R (R Z5093 u84 84) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2162 u58 58),(R Z5802 u107 107),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3208 126),(R Z7168 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4575 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1558,Z5250,Z1558,Z1558⟩,⟨(R u126 Z2380 126),Z6638,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,(R Z7550 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R Z4826 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u102 102),(R Z5476 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2623,Z6807,Z2623,Z2623⟩,⟨Z3663,(R Z7810 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,Z4992,Z1030,Z1030⟩,⟨(R u71 Z2010 71),(R (R Z5715 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),(R Z7025 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4231,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R Z5132 u84 84),Z1358,Z1358⟩,⟨Z2209,(R Z5865 u117 117),Z2209,Z2209⟩,⟨(R Z3263 u125 125),Z7244,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z540 u76 76),Z4676,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1604 u87 87),(R Z5273 u117 117),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u112 Z2435 112),Z6734,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3506,(R (R Z7595 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u112 (R u80 Z800 80) 112),(R (R (R Z4849 u38 38) u76 76) u102 102),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨Z1794,Z5592,Z1794,Z1794⟩,⟨(R Z2664 u116 116),(R Z6829 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3716,(R Z7849 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4014 u76 76) u107 107),Z156,Z156⟩,⟨Z1108,Z5016,Z1108,Z1108⟩,⟨(R u120 Z2062 120),(R (R Z5742 u38 38) u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3030 57),Z7092,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4464,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1387,(R (R Z5153 u84 84) u117 117),Z1387,Z1387⟩,⟨(R Z2264 u48 48),Z6078,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3353,(R Z7322 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z623 u29 29),(R Z4741 u76 76),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u1 Z1663 1),(R Z5308 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z6754 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7708,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4871 u76 76) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z5616,Z1827,Z1827⟩,⟨Z2740,Z6850,Z2740,Z2740⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z4916 u84 84),Z917,Z917⟩,⟨Z1859,Z5667,Z1859,Z1859⟩,⟨(R u120 Z2857 120),(R Z6876 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4091,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5060 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,Z5777,Z2140,Z2140⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z7135 u28 28) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4535 u38 38) u102 102),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5211 u38 38) u102 102),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2336,(R Z6543 u28 28),Z2336,Z2336⟩,⟨Z3422,(R Z7527 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z681 80),(R Z4774 u76 76),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1732,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1732,Z1732⟩,⟨(R Z2584 u58 58),Z6793,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3632,(R (R Z7764 u28 28) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,(R Z4957 u107 107),Z974,Z974⟩,⟨Z1977,Z5697,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6896,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4167 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5101 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2177,(R (R Z5812 u107 107) u117 117),Z2177,Z2177⟩,⟨Z3231,Z7202,Z3231,Z3231⟩⟩,⟨⟨(R Z491 u90 90),(R Z4602 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1563,(R (R Z5258 u38 38) u102 102),Z1563,Z1563⟩,⟨(R u126 Z2393 126),(R Z6694 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3451,(R Z7568 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4832 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1763 u102 102),Z5482,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2637,Z6811,Z2637,Z2637⟩,⟨Z3670,Z7819,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3935,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1054 93),Z5000,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2018 71),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z7049,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4248,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1368,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1368,Z1368⟩,⟨Z2214,Z5998,Z2214,Z2214⟩,⟨Z3322,(R Z7253 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z545 u107 107),(R Z4694 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5279 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u112 Z2481 112),Z6740,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3515,Z7608,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),(R (R Z5598 u38 38) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2670,Z6836,Z2670,Z2670⟩,Z3729⟩⟩,⟨⟨⟨Z162,(R Z4030 u76 76),Z162,Z162⟩,⟨Z1118,(R Z5021 u107 107),Z1118,Z1118⟩,⟨(R u120 Z2075 120),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3034 57),Z7099,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,(R Z4478 u107 107),Z387,Z387⟩,⟨Z1391,(R (R Z5159 u84 84) u107 107),Z1391,Z1391⟩,⟨(R u112 Z2279 112),Z6098,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3372,(R Z7375 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z631 93),(R Z4746 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1674 1),Z5433,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2522 57),Z6758,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3566,(R Z7733 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u26 Z873 26),(R Z4877 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1831,Z5626,Z1831,Z1831⟩,⟨Z2772,Z6858,Z2772,Z2772⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z882 26),(R (R Z4899 u76 76) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1836,Z5652,Z1836,Z1836⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6864,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4046 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1125,Z5030,Z1125,Z1125⟩,⟨(R u57 Z2093 57),(R Z5756 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3057 121),(R Z7118 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4499 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5167 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,(R Z6195 u28 28),Z2295,Z2295⟩,⟨Z3380,Z7494,Z3380,Z3380⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4755 u76 76) u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1695 65),(R (R Z5443 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6763,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,(R Z7744 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,Z4925,Z940,Z940⟩,⟨(R Z1868 u116 116),(R Z5674 u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2908 120),Z6884,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4123 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1193,(R Z5067 u84 84),Z1193,Z1193⟩,⟨Z2149,(R Z5785 u117 117),Z2149,Z2149⟩,⟨(R u62 Z3182 62),Z7149,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z453,(R (R Z4548 u38 38) u102 102),Z453,Z453⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5218 u117 117),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2346 u125 125),(R (R Z6562 u28 28) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,Z7539,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z692 80),(R Z4782 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1740,Z5467,Z1740,Z1740⟩,⟨(R Z2608 u116 116),Z6799,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3642,Z7799,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R (R Z4980 u38 38) u102 102),Z983,Z983⟩,⟨(R u7 Z1990 7),(R Z5704 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6904,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4184 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5121 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2187,(R Z5828 u117 117),Z2187,Z2187⟩,⟨Z3255,(R Z7217 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z500,(R Z4616 u107 107),Z500,Z500⟩,⟨Z1585,(R (R (R Z5264 u38 38) u102 102) u117 117),Z1585,Z1585⟩,⟨Z2418,Z6719,Z2418,Z2418⟩,⟨Z3491,(R Z7588 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),(R Z4839 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,Z5497,Z1773,Z1773⟩,⟨Z2657,(R Z6816 u116 116),Z2657,Z2657⟩,⟨Z3703,Z7827,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3978 u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5007 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2024,(R (R Z5727 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7084,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4347,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),Z1375,Z1375⟩,⟨Z2250,Z6030,Z2250,Z2250⟩,⟨Z3331,(R Z7263 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4732,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u80 Z1640 80),(R Z5288 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6745,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3527,(R Z7628 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),(R Z4860 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R (R Z5604 u38 38) u102 102) u117 117),Z1820,Z1820⟩,⟨Z2681,(R Z6842 u28 28),Z2681,Z2681⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R Z4908 u84 84),Z909,Z909⟩,⟨Z1846,(R (R Z5657 u38 38) u102 102),Z1846,Z1846⟩,⟨Z2837,Z6868,Z2837,Z2837⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4074,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5043 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5762,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7128 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4514 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5181 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2318,(R Z6410 u28 28),Z2318,Z2318⟩,⟨Z3386,Z7504,Z3386,Z3386⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4762 u76 76) u84 84),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1703 65),Z5449,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2567,Z6770,Z2567,Z2567⟩,⟨Z3613,(R Z7751 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4929,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1893 u38 38),(R Z5679 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6889,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4142 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1207 u56 56),(R Z5090 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2159 u58 58),(R (R Z5792 u107 107) u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3205 126),Z7155,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z462,Z4559,Z462,Z462⟩,⟨(R u126 Z1542 126),Z5241,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2358 62),Z6614,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3439,Z7545,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z716 7),(R Z4805 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,Z5472,Z1753,Z1753⟩,⟨Z2613,Z6803,Z2613,Z2613⟩,⟨Z3649,(R Z7806 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z994 u28 28),Z4985,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1996 7),(R (R Z5711 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),(R Z6961 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4211 u38 38) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5128 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2198,Z5856,Z2198,Z2198⟩,⟨(R (R Z3259 u125 125) u128 128),Z7222,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z518,(R Z4635 u117 117),Z518,Z518⟩,⟨(R u93 Z1592 93),Z5269,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u112 Z2429 112),Z6726,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3501,(R Z7592 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R (R Z4845 u76 76) u117 117),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1789,(R (R Z5587 u38 38) u102 102),Z1789,Z1789⟩,⟨(R Z2661 u116 116),Z6822,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3712,(R Z7835 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4006 u38 38) u76 76) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5012 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R Z5738 u38 38) u102 102),(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u57 Z3021 57),Z7089,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4427 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,(R Z5149 u84 84),Z1379,Z1379⟩,⟨Z2257,(R Z6062 u28 28),Z2257,Z2257⟩,⟨Z3341,(R Z7285 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z4738 u76 76),Z599,Z599⟩,⟨(R u80 Z1649 80),(R Z5299 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6751,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3545,(R Z7676 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),(R Z4866 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z5611,Z1824,Z1824⟩,⟨(R Z2689 u56 56),(R (R Z6846 u28 28) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4912 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1853,(R (R Z5662 u38 38) u102 102),Z1853,Z1853⟩,⟨(R Z2850 u56 56),(R Z6872 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4084,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5052 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z5767,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7132 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4524 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1484 93),(R (R Z5189 u84 84) u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2330,(R Z6534 u28 28),Z2330,Z2330⟩,⟨Z3413,(R Z7523 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4767 u76 76) u84 84),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1715,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1715,Z1715⟩,⟨Z2579,Z6775,Z2579,Z2579⟩,⟨Z3619,(R (R Z7757 u28 28) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R Z969 u87 87),Z4953,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5693,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2938 57),Z6893,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4150 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5094 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2166,(R (R Z5803 u107 107) u117 117),Z2166,Z2166⟩,⟨(R u126 Z3209 126),(R Z7170 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4590 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1559,Z5252,Z1559,Z1559⟩,⟨(R u126 Z2384 126),(R Z6646 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,Z7553,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),(R Z4828 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u102 102),(R (R Z5477 u107 107) u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2632,(R Z6808 u28 28),Z2632,Z2632⟩,⟨Z3665,Z7812,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1044 u29 29),(R Z4993 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2012 71),(R (R Z5716 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z7039,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4232,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R Z5133 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2210,(R Z5871 u117 117),Z2210,Z2210⟩,⟨Z3318,(R Z7248 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4679 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,Z5275,Z1606,Z1606⟩,⟨(R u112 Z2437 112),Z6735,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3508,(R Z7596 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u112 (R u80 Z804 80) 112),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1797,Z5593,Z1797,Z1797⟩,⟨Z2665,Z6832,Z2665,Z2665⟩,Z3718⟩⟩,⟨⟨⟨Z158,(R (R Z4015 u76 76) u107 107),Z158,Z158⟩,⟨Z1112,(R Z5017 u117 117),Z1112,Z1112⟩,⟨(R u120 (R u112 Z2064 112) 120),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u57 Z3031 57),(R Z7093 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4470 u38 38) u102 102),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1388,(R Z5155 u84 84),Z1388,Z1388⟩,⟨Z2266,Z6082,Z2266,Z2266⟩,⟨Z3355,(R Z7358 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4742 u76 76) u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1666 1),(R Z5309 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),Z6755,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3551,Z7713,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R Z5617 u107 107),Z1828,Z1828⟩,⟨Z2741,Z6853,Z2741,Z2741⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R (R Z4917 u84 84) u117 117),Z921,Z921⟩,⟨Z1862,(R Z5668 u117 117),Z1862,Z1862⟩,⟨(R u120 Z2859 120),Z6878,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4099,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5061 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2141,Z5778,Z2141,Z2141⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7136 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u26 Z446 26),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5212,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2339,(R Z6550 u28 28),Z2339,Z2339⟩,⟨Z3424,(R (R Z7529 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4775 u76 76) u107 107),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1734 u38 38),(R (R Z5462 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2585 u58 58),Z6794,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3633,(R Z7765 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,Z4960,Z976,Z976⟩,⟨(R u7 Z1981 7),(R Z5698 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),Z6897,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4168 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5115 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2180,(R Z5816 u107 107),Z2180,Z2180⟩,⟨(R Z3232 u64 64),(R Z7205 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4604 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1577 u29 29),(R (R (R Z5259 u38 38) u102 102) u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3452,(R Z7578 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4833 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1764 u102 102),Z5483,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2651,Z6812,Z2651,Z2651⟩,⟨Z3689,(R Z7821 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3939 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5002 u38 38) u102 102),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2019 71),(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z7051 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4322,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1369,Z1369⟩,⟨Z2242,Z6002,Z2242,Z2242⟩,⟨Z3323,(R Z7254 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z548,(R Z4696 u117 117),Z548,Z548⟩,⟨Z1634,(R (R Z5281 u107 107) u117 117),Z1634,Z1634⟩,⟨(R u112 Z2482 112),Z6741,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3517,Z7613,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4855 u38 38) u76 76) u102 102) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),(R (R (R Z5599 u38 38) u102 102) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2674,(R Z6837 u116 116),Z2674,Z2674⟩,Z3732⟩⟩,⟨⟨⟨Z163,(R Z4032 u76 76),Z163,Z163⟩,⟨Z1119,(R Z5023 u107 107),Z1119,Z1119⟩,⟨(R u120 (R u112 Z2076 112) 120),(R (R (R Z5749 u38 38) u102 102) u117 117),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z3045 121),Z7102,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4480 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R (R Z5160 u84 84) u107 107),Z1392,Z1392⟩,⟨(R u112 Z2280 112),Z6114,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3373,Z7378,Z3373,Z3373⟩⟩,⟨⟨Z632,(R (R Z4747 u76 76) u117 117),Z632,Z632⟩,⟨Z1680,Z5435,Z1680,Z1680⟩,⟨(R u57 Z2524 57),Z6759,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3568,(R Z7734 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4879 u76 76) u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1832,Z5627,Z1832,Z1832⟩,⟨(R u62 Z2777 62),Z6859,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32793 ok32793)
