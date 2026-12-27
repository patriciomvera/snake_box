import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s14066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 91268592222216) (lf 57349) (lf 57349)) (lf 11363716796102272647188) (lf 16040911023) (lf 981870486714236956)) (node (node (lf 1187979) (lf 15570616358) (lf 1187979) (lf 1187979)) (lf 8486430125394151096454) (lf 3162383) (lf 12214599734)) (node (lf 85232590831888008332066826) (lf 6510223433) (lf 3457381) (lf 109959216431156)) (node (lf 12013887651) (lf 12986944727638820388896) (lf 1026920777309929483) (lf 126450683002944))) (node (node (node (lf 1409392645) (lf 6272631652368769122316) (lf 1409392645) (lf 1409392645)) (lf 11585104749883086422042) (lf 111830139851395718072385586) (lf 13690830888)) (node (node (lf 3288473613) (lf 15570862148) (lf 3288473613) (lf 3288473613)) (lf 128106595147973) (lf 3457321) (lf 15704342592)) (node (lf 10477894764999764770828) (lf 1720468) (lf 3408249) (lf 8053850164)) (node (lf 819750800901554310) (lf 55531981545509) (lf 128651921129578) (lf 112158239801420))) (node (node (node (lf 188423) (lf 96767089967126) (lf 188423) (lf 188423)) (lf 175926223028256) (lf 7986667575) (lf 900819985864507432)) (node (lf 10403094675) (lf 8043708269824413548682) (lf 3547567) (lf 15301640278)) (node (lf 10805829787) (lf 6510288969) (lf 85764591550475) (lf 900819987475267638)) (node (lf 3288719403) (lf 131407277777095) (lf 125354795368476) (lf 1053967664244621398))) (node (node (node (lf 106507) (lf 7674593222366639472676) (lf 106507) (lf 106507)) (lf 13490495683) (lf 1827007) (lf 12482723892)) (node (lf 100066162565254) (lf 5436465227) (lf 3342673) (lf 100059853537332)) (node (lf 88521290514576) (lf 6510321755) (lf 15301927012) (lf 100063611977782)) (node (lf 11879694480) (lf 130857656139978) (lf 837755299040804892) (lf 936836691678330912)))) (node (node (node (node (lf 1204357) (lf 7231916385199915925512) (lf 1204357) (lf 1204357)) (lf 11437512784544503578646) (lf 202317522370640) (lf 8412697168098940895260)) (node (node (lf 1695889) (lf 111062486171696) (lf 1695889) (lf 1695889)) (lf 1646665) (lf 3293455) (lf 109963645616186)) (node (lf 120407060603027) (lf 114912791199944) (lf 3391851) (lf 1026932871938015284)) (node (lf 55528894308389) (lf 6778806339) (lf 1026922976333217803) (lf 125351037239360))) (node (node (node (lf 4630814725) (lf 127552744783884) (lf 4630814725) (lf 4630814725)) (lf 104466155389082) (lf 1859795) (lf 15301640232)) (node (node (lf 9731940489) (lf 15570878534) (lf 9731940489) (lf 9731940489)) (lf 114912455598217) (lf 3424565) (lf 119860189937736)) (node (lf 86322065875085) (lf 52232775720983) (lf 3506553) (lf 7379535399074901999670)) (node (lf 26940786663461) (lf 128108474425541) (lf 837755296490520604) (lf 981896877006602316))) (node (node (node (lf 1237127) (lf 7453205266386399789082) (lf 1237127) (lf 1237127)) (lf 5033746499) (lf 1693419988264583256) (lf 109955995140136)) (node (lf 12013723795) (lf 8634058124478159274122) (lf 3162439) (lf 125358956118106)) (node (lf 10671579287) (lf 52232909840411) (lf 1105972) (lf 8412634131997808754742)) (node (lf 4228243495) (lf 9076870067985174806694) (lf 918820090991247388) (lf 1026940568519573594))) (node (node (node (lf 1155211) (lf 792723700276658212) (lf 1155211) (lf 1155211)) (lf 125907840344261) (lf 3195139) (lf 704564)) (node (lf 5972877333) (lf 6375989323) (lf 3391835) (lf 100062001020980)) (node (lf 10805805200) (lf 6510321693) (lf 1106040) (lf 7527172404258653405242)) (node (lf 3959857203) (lf 893035) (lf 85768349941788) (lf 1007704)))) (node (node (node (node (lf 1335435) (lf 107761266884616) (lf 1335435) (lf 1335435)) (lf 855784546461073558) (lf 1007735) (lf 1026906483659112476)) (node (node (lf 1695879) (lf 7305793455477668479024) (lf 1695879) (lf 1695879)) (lf 48933703852103) (lf 3162395) (lf 125356808634426)) (node (lf 8043492070650799079562) (lf 6107619411) (lf 3441009) (lf 126450683002932)) (node (lf 15302172834) (lf 15772459235) (lf 109960223260744) (lf 109957605933128))) (node (node (node (lf 13221568645) (lf 93468420816916) (lf 13221568645) (lf 13221568645)) (lf 35738356244535) (lf 991349) (lf 102258474123304)) (node (node (lf 10805715081) (lf 14898937944) (lf 10805715081) (lf 10805715081)) (lf 58829979623499) (lf 3359031) (lf 13690912844)) (node (lf 86321998758028) (lf 103367511432038939215151126) (lf 3375485) (lf 8633913996089433210934)) (node (lf 1333091880732491784) (lf 127558718603428) (lf 85768349745180) (lf 112158239883340))) (node (node (node (lf 4899086345) (lf 111061009776666) (lf 4899086345) (lf 4899086345)) (lf 14161600707) (lf 1007723) (lf 112156629106728)) (node (lf 29139004465171) (lf 44535388921869) (lf 3195211) (lf 15301640288)) (node (lf 14966579351) (lf 104576584825607806998102042) (lf 13422362635) (lf 1026920777310191670)) (node (lf 12819226795) (lf 15638233288) (lf 85769960456220) (lf 8634103167064992415834))) (node (node (node (lf 81000833945388945089052676) (lf 792724799788285990) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 13758931077) (lf 3514795) (lf 15435874356)) (node (lf 2214764553) (lf 16040730831) (lf 3408225) (lf 119852807749684)) (node (lf 2886000675) (lf 105784551419033653416149022) (lf 109960223064116) (lf 8412634134196832010298)) (node (lf 12550856883) (lf 893005) (lf 7527172387765978988572) (lf 114357464399952)))) (node (node (node (node (lf 1597603) (lf 15570370568) (lf 1597603) (lf 1597603)) (lf 1107989974220062870) (lf 1007667) (lf 426024)) (node (node (lf 7600842271574581133446) (lf 12751405118) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 44535120437257) (lf 3391773) (lf 13690830912)) (node (lf 18143888236565) (lf 1728659) (lf 3359091) (lf 119854821228596)) (node (lf 56628540153895) (lf 15504007331) (lf 9060483158) (lf 109959216627784))) (node (node (node (lf 11074183301) (lf 7453178242589612261398) (lf 11074183301) (lf 11074183301)) (lf 12819292335) (lf 8121147479) (lf 119852807651368)) (node (lf 14027071633) (lf 120410282221763) (lf 3350935) (lf 128656551526476)) (node (lf 2080595991) (lf 66526426882121) (lf 3473789) (lf 981884780365217846)) (node (lf 129205167022243) (lf 1892455) (lf 109961632350236) (lf 125351037239382))) (node (node (node (lf 900799099506311300) (lf 111061412429856) (lf 900799099506311300) (lf 900799099506311300)) (lf 1613893) (lf 1007709) (lf 8053768232)) (node (lf 85771907383428) (lf 112713566560397) (lf 3490125) (lf 128658162139236)) (node (lf 6509830173) (lf 122060489244874) (lf 14630469643) (lf 981884780768084022)) (node (lf 1450033) (lf 109412288176133265261412394) (lf 8412535038512355262492) (lf 128650914381920))) (node (node (node (lf 702640716170477700) (lf 111061815083046) (lf 702640716170477700) (lf 702640716170477700)) (lf 56630687899719) (lf 3178765) (lf 109963377180726)) (node (lf 1261056276323024916) (lf 16040714439) (lf 3539297) (lf 918844280247222324)) (node (lf 15235063971) (lf 53332690018385) (lf 9060679732) (lf 109956934729792)) (node (lf 12550824083) (lf 16040943847) (lf 918820092333621276) (lf 7453178234893030866952))))) (node (node (node (node (node (lf 548869) (lf 747672310840082440) (lf 548869) (lf 548869)) (lf 1387172460461588500) (lf 1076488969238724782) (lf 1026906483659030556)) (node (node (lf 1187975) (lf 130853024677926) (lf 1187975) (lf 1187975)) (lf 1035937878814244998) (lf 3211535) (lf 125356540198966)) (node (lf 85232590957989897410068490) (lf 101553310987325458780586000) (lf 3359079) (lf 112155958018100)) (node (lf 15235113123) (lf 1859683) (lf 102263641604154) (lf 1026940568519524416))) (node (node (node (lf 2483134469) (lf 91268860657676) (lf 2483134469) (lf 2483134469)) (lf 105015911211163) (lf 2023651) (lf 704552)) (node (node (lf 5435957261) (lf 114362497499206) (lf 5435957261) (lf 5435957261)) (lf 110514274869385) (lf 3195179) (lf 983104)) (node (lf 10478164982626875818004) (lf 14094467220) (lf 3424633) (lf 1053967664244621364)) (node (lf 1035923583015338118) (lf 13134604257418382426180) (lf 128652189565034) (lf 8412697194487219961932))) (node (node (node (lf 319495) (lf 10067050518) (lf 319495) (lf 319495)) (lf 175926222913568) (lf 2023655) (lf 102258876825640)) (node (lf 12013707411) (lf 8634004080183119200394) (lf 3178821) (lf 15704342614)) (node (lf 10805829783) (lf 8120967257) (lf 10469212171) (lf 918834385313693750)) (node (lf 4228259887) (lf 131407277777063) (lf 126454307012636) (lf 125352379449430))) (node (node (node (lf 221195) (lf 747687704002871332) (lf 221195) (lf 221195)) (lf 13758931139) (lf 16577847519) (lf 524340)) (node (lf 819742003734659206) (lf 5436465223) (lf 3359063) (lf 900819985864507444)) (node (lf 88521290514576) (lf 6241869901) (lf 15301640203) (lf 1026920778652483638)) (node (lf 1450128) (lf 130857656139946) (lf 8486340029205837201436) (lf 87969185333280)))) (node (node (node (node (lf 1335429) (lf 7305703361494888349704) (lf 1335429) (lf 1335429)) (lf 11437512780695877238806) (lf 202317522370608) (lf 8486484144393913319452)) (node (node (lf 1302667) (lf 114361021104176) (lf 1302667) (lf 1302667)) (lf 44535120453701) (lf 3326223) (lf 112162668904506)) (node (lf 120409073885339) (lf 114912791167120) (lf 3441003) (lf 112158239719476)) (node (lf 55528894275589) (lf 7181492323) (lf 102263642062906) (lf 128649974775872))) (node (node (node (lf 9463472261) (lf 82473304375316) (lf 9463472261) (lf 9463472261)) (lf 102816283967642) (lf 1859763) (lf 15435874344)) (node (node (lf 10805715085) (lf 13556711498) (lf 10805715085) (lf 10805715085)) (lf 128106595131529) (lf 3473717) (lf 13422559304)) (node (lf 88521223348365) (lf 48934106488855) (lf 3539321) (lf 7527109351664846848054)) (node (lf 22542605918217) (lf 125909316706469) (lf 918820090991149084) (lf 1026932871938179148))) (node (node (node (lf 1368199) (lf 91269800181786) (lf 1368199) (lf 1368199)) (lf 13356277955) (lf 206716307161204) (lf 5771886632)) (node (lf 14161207443) (lf 1679437) (lf 3211591) (lf 126458467762266)) (node (lf 12819095707) (lf 104576584825608357357961290) (lf 425995) (lf 918834387595395126)) (node (lf 11879702699) (lf 128108608659657) (lf 981870486713958428) (lf 1035947767908532314))) (node (node (node (lf 1269899) (lf 15570599972) (lf 1269899) (lf 1269899)) (lf 15369576645) (lf 3227907) (lf 14630469684)) (node (lf 2214780937) (lf 14027448523) (lf 3440987) (lf 100063611633716)) (node (lf 1335331) (lf 6241755165) (lf 983051) (lf 8043681238323460374586)) (node (lf 3557187619) (lf 7315742821) (lf 1026906483658850332) (lf 1900667)))) (node (node (node (node (lf 1597579) (lf 108860778528776) (lf 1597579) (lf 1597579)) (lf 1107989974220161190) (lf 974947) (lf 1035913683048071196)) (node (node (lf 1433759) (lf 7674728336952530599984) (lf 1433759) (lf 1433759)) (lf 44535120453641) (lf 3244315) (lf 128655343566906)) (node (lf 8043618172539944263818) (lf 5839151171) (lf 3457393) (lf 8053768244)) (node (lf 125355399856260) (lf 15369789635) (lf 109960223457352) (lf 1053952271081717832))) (node (node (node (lf 10000375941) (lf 7453250299084138692628) (lf 10000375941) (lf 10000375941)) (lf 11732412989545260630046) (lf 958565) (lf 4295393320)) (node (node (lf 11879456905) (lf 1900632) (lf 11879456905) (lf 11879456905)) (lf 99739700883462732043010058) (lf 3522871) (lf 119860458373196)) (node (lf 87971467526284) (lf 53332287348809) (lf 3391869) (lf 900819985864589366)) (node (lf 1400875) (lf 1044961022799544484) (lf 10469408796) (lf 8634103159368411021388))) (node (node (node (lf 79791760605864921497911300) (lf 91270202834976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15235342531) (lf 1007707) (lf 6443155496)) (node (lf 3557007381) (lf 44535388872717) (lf 3391821) (lf 15435874400)) (node (lf 14966841503) (lf 122610245066955) (lf 13690830859) (lf 1035927976699150390)) (node (lf 16040452267) (lf 1925227) (lf 7527091322972686172188) (lf 1053962167626055770))) (node (node (node (lf 9887797105876965343236) (lf 104464745218086) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 125907840311429) (lf 3547567) (lf 15704342580)) (node (lf 5972959253) (lf 13893198023) (lf 3440993) (lf 6442975284)) (node (lf 11208532131) (lf 14967070927) (lf 112159246352436) (lf 981886979791339578)) (node (lf 12282388643) (lf 7315693645) (lf 900805693824106524) (lf 81372987424776)))) (node (node (node (node (lf 7158066364012550996100) (lf 81373255860236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 9076653868811560468630) (lf 811091) (lf 12214255656)) (node (node (lf 1187857) (lf 108864805060676) (lf 1187857) (lf 1187857)) (lf 48933166948361) (lf 3178785) (lf 704576)) (node (lf 18143888236557) (lf 14698569923) (lf 3391859) (lf 125351037239348)) (node (lf 88859811084653856798556166) (lf 15772442819) (lf 1026940568519524363) (lf 1053952272021405768))) (node (node (node (lf 13221666949) (lf 87970996813846) (lf 13221666949) (lf 13221666949)) (lf 12819292319) (lf 8121147447) (lf 6442876968)) (node (lf 1204243) (lf 129206375243971) (lf 3408193) (lf 13691191372)) (node (lf 6375596059) (lf 5973401673) (lf 3506557) (lf 1053942375476887606)) (node (lf 837765199679471754) (lf 13208400242012121219142) (lf 112160655638556) (lf 126450683084886))) (node (node (node (lf 109960357789828) (lf 10738139168) (lf 109960357789828) (lf 109960357789828)) (lf 55530236715075) (lf 893021) (lf 119853210615848)) (node (lf 5838921751) (lf 114362968260804) (lf 3178833) (lf 15301804132)) (node (lf 53330676293661) (lf 122060489244826) (lf 1106016) (lf 8634058111277509328950)) (node (lf 4362477615) (lf 109412288167125515646877738) (lf 837755296893321244) (lf 1053967665184194660))) (node (node (node (lf 918813498284261508) (lf 114360350015526) (lf 918813498284261508) (lf 918813498284261508)) (lf 98530627489893313900199942) (lf 3195149) (lf 112162400469046)) (node (lf 1261056276323024904) (lf 1712209) (lf 3375461) (lf 109956934729780)) (node (lf 11476983971) (lf 53332287299617) (lf 9329115188) (lf 981896874993221696)) (node (lf 29140480991253) (lf 131407411994831) (lf 8412634117704157593628) (lf 87970057289736))))) (node (node (node (node (node (lf 548899) (lf 93467615510536) (lf 548899) (lf 548899)) (lf 34638307581975) (lf 7449747505) (lf 1035913683047989276)) (node (node (lf 1302673) (lf 107763951239216) (lf 1302673) (lf 1302673)) (lf 1035941177416278150) (lf 3244303) (lf 128655075131446)) (node (lf 102815008792731) (lf 114912858317001) (lf 3457383) (lf 981896874993221684)) (node (lf 8338730055520019054755) (lf 6913040483) (lf 900822189115768890) (lf 1035947767908483136))) (node (node (node (lf 4630618117) (lf 93467883945996) (lf 4630618117) (lf 4630618117)) (lf 104466155454634) (lf 2023635) (lf 14630469672)) (node (node (lf 5435957257) (lf 13288276038) (lf 5435957257) (lf 5435957257)) (lf 128107132035271) (lf 3309867) (lf 112163608428616)) (node (lf 10478164982626875768844) (lf 14094467220) (lf 3449251) (lf 125352379449396)) (node (lf 1035927981061849222) (lf 13134604257418382426148) (lf 10469310492) (lf 8486484170782192386124))) (node (node (node (lf 581639) (lf 122055857782806) (lf 581639) (lf 581639)) (lf 4765294659) (lf 2023607) (lf 918836583665713192)) (node (lf 14161191059) (lf 8634058124478226456714) (lf 3195205) (lf 983126)) (node (lf 12819112095) (lf 8120901705) (lf 1053928081825431563) (lf 8043699250522946633782)) (node (lf 7449485359) (lf 135805324288199) (lf 128653330300956) (lf 126451891093590))) (node (node (node (lf 352267) (lf 7453250307880231714852) (lf 352267) (lf 352267)) (lf 15369543875) (lf 16577716415) (lf 13422362676)) (node (lf 2214780949) (lf 6376005711) (lf 3424599) (lf 918834384642424884)) (node (lf 10805821596) (lf 6241869853) (lf 15435874315) (lf 1035927977907241014)) (node (lf 1466419) (lf 130857655943338) (lf 900805692213428252) (lf 936838890701586468)))) (node (node (node (node (lf 1597573) (lf 7674638242969750470664) (lf 1597573) (lf 1597573)) (lf 105015642841239) (lf 202317387923504) (lf 8634058096983858167836)) (node (node (lf 1695883) (lf 11811881008) (lf 1695883) (lf 1695883)) (lf 48933166964805) (lf 3408153) (lf 119859250413626)) (node (lf 120409073868947) (lf 114912656949392) (lf 3457387) (lf 6443155508)) (node (lf 10773348921001831055364) (lf 7181459523) (lf 9060679744) (lf 8043699260418551283784))) (node (node (node (lf 10000343173) (lf 87970862596116) (lf 10000343173) (lf 10000343173)) (lf 855786745484361882) (lf 1728691) (lf 15704342568)) (node (node (lf 11879456909) (lf 13959364688) (lf 11879456909) (lf 11879456909)) (lf 128107132035209) (lf 3506485) (lf 128656283091016)) (node (lf 87971467575444) (lf 52232641372183) (lf 3187075) (lf 837769592691966006)) (node (lf 26940786663433) (lf 128108474179749) (lf 85767678656540) (lf 1035940071327137868))) (node (node (node (lf 1630343) (lf 93468823470106) (lf 1630343) (lf 1630343)) (lf 13624713411) (lf 1693419988264583256) (lf 112155958018088)) (node (lf 1220629) (lf 44535388921925) (lf 3227975) (lf 128657491050586)) (node (lf 14966579355) (lf 104576584825608357357961242) (lf 12482723851) (lf 981884780365398070)) (node (lf 16040468655) (lf 15638249700) (lf 85768349843484) (lf 1053962166686449754))) (node (node (node (lf 1400971) (lf 93469628776486) (lf 1400971) (lf 1400971)) (lf 13490495621) (lf 3449251) (lf 786484)) (node (lf 5972959255) (lf 14027448519) (lf 3318163) (lf 981886979388424244)) (node (lf 2617548835) (lf 1826911) (lf 1138808) (lf 900822186498523194)) (node (lf 3557187603) (lf 7315742797) (lf 1035913683047809052) (lf 936857581996605510)))) (node (node (node (node (lf 1335443) (lf 114358336749576) (lf 1335443) (lf 1335443)) (lf 1107989974220161174) (lf 974899) (lf 1053928081825988636)) (node (node (lf 1695903) (lf 7674737344151785357360) (lf 1695903) (lf 1695903)) (lf 48933166964745) (lf 3277083) (lf 12483231802)) (node (lf 8043618172539877081226) (lf 1794259) (lf 3482023) (lf 119853210615860)) (node (lf 15302172804) (lf 15369789603) (lf 1026932871938015243) (lf 109959216545864))) (node (node (node (lf 11074117765) (lf 96766955749396) (lf 11074117765) (lf 11074117765)) (lf 12819325111) (lf 958517) (lf 112155286732840)) (node (node (lf 14026940553) (lf 15972810840) (lf 14026940553) (lf 14026940553)) (lf 99740291179273090748661770) (lf 3391803) (lf 13690994764)) (node (lf 2214846491) (lf 66526963769431) (lf 3416479) (lf 918834384642506806)) (node (lf 10994736874783047434250) (lf 125909249589412) (lf 100066027552796) (lf 1053962166686400598))) (node (node (node (lf 79174032212100) (lf 93469226123296) (lf 79174032212100) (lf 79174032212100)) (lf 14161633475) (lf 1007675) (lf 125351037157416)) (node (lf 10537312403) (lf 100344827939109294114947140) (lf 3440973) (lf 15704342624)) (node (lf 1318945) (lf 122610245066907) (lf 1106006) (lf 1053942375477067830)) (node (lf 12819226791) (lf 109412288176133265261609034) (lf 8043600157037493141532) (lf 125352379449440))) (node (node (node (lf 112710479126669) (lf 107763280150566) (lf 112710479126669) (lf 112710479126669)) (lf 15369543813) (lf 3178761) (lf 983092)) (node (lf 5972860937) (lf 14966972619) (lf 3490145) (lf 125351036977204)) (node (lf 11476967587) (lf 14967070879) (lf 125353386082356) (lf 8634058113476532584506)) (node (lf 12282388627) (lf 1957999) (lf 918820091662532636) (lf 82472499068936)))) (node (node (node (node (lf 872488965) (lf 6272586616372495335436) (lf 872488965) (lf 872488965)) (lf 11585104751532957909034) (lf 811059) (lf 12482723880)) (node (node (lf 1140957193) (lf 114362363281476) (lf 1140957193) (lf 1140957193)) (lf 48933703852041) (lf 3227941) (lf 14630469696)) (node (lf 51129505521691) (lf 14698569875) (lf 3252619) (lf 126450683084852)) (node (lf 127005875298467) (lf 15772442787) (lf 128649974775819) (lf 981896874993303628))) (node (node (node (lf 13221798021) (lf 720658409657204758) (lf 13221798021) (lf 13221798021)) (lf 35738356162593) (lf 7986798679) (lf 125351036878888)) (node (lf 1812127763) (lf 129207314784459) (lf 3440961) (lf 14630469718)) (node (lf 4228112407) (lf 8120901719) (lf 3539325) (lf 7527172402059630149686)) (node (lf 1053937981793255562) (lf 13208400242012121219110) (lf 119857237147676) (lf 128649974775894))) (node (node (node (lf 109960827576454) (lf 15570567200) (lf 109960827576454) (lf 109960827576454)) (lf 11953832472922519257092) (lf 1711434936395595868) (lf 8053850152)) (node (lf 86871553228934) (lf 112713499443340) (lf 3211601) (lf 15436021862)) (node (lf 6510092321) (lf 122060489179290) (lf 786443) (lf 981884782378696758)) (node (lf 4362477609) (lf 131407411765419) (lf 7527109337371195686940) (lf 936831193717538838))) (node (node (node (lf 918820095354028164) (lf 11140792358) (lf 918820095354028164) (lf 918820095354028164)) (lf 98531217785703672605851654) (lf 3244301) (lf 12214517814)) (node (lf 1261056276323008520) (lf 5436448841) (lf 3391845) (lf 981894675969933364)) (node (lf 12013854883) (lf 12986944728738600517712) (lf 100064618348598) (lf 112156629106752)) (node (lf 1387172460461703204) (lf 131407411994799) (lf 8486421093999130017820) (lf 720650713075810312))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 96766150443016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11437512784544503578662) (lf 7315529777) (lf 981870487116922908)) (node (node (lf 1433745) (lf 108863462883376) (lf 1433745) (lf 1433745)) (lf 1035941177349128326) (lf 3260687) (lf 12214796342)) (node (lf 102814874558611) (lf 114912724066449) (lf 3359083) (lf 112156629106740)) (node (lf 1351717) (lf 7181475939) (lf 918836587625283642) (lf 1053962166686400576))) (node (node (node (lf 2483200005) (lf 96766418878476) (lf 2483200005) (lf 2483200005)) (lf 104466155454618) (lf 2023603) (lf 786472)) (node (node (lf 5436088337) (lf 122059079008326) (lf 5436088337) (lf 5436088337)) (lf 128106595147913) (lf 3391797) (lf 13422477384)) (node (lf 88521223397517) (lf 1605780) (lf 3473785) (lf 128650914381876)) (node (lf 1035927981531652230) (lf 13134604253569890156580) (lf 85765396955164) (lf 8634058123372137234508))) (node (node (node (lf 1122439) (lf 15570485270) (lf 1122439) (lf 1122439)) (lf 5033730115) (lf 16577781943) (lf 102260353220648)) (node (lf 10403111059) (lf 8634058123378647646346) (lf 3227973) (lf 14630518874)) (node (lf 14966595743) (lf 1794139) (lf 4295294987) (lf 918834385984782390)) (node (lf 3154468903) (lf 9076870068535266394278) (lf 10469965852) (lf 128650914381910))) (node (node (node (lf 614411) (lf 96768029491236) (lf 614411) (lf 614411)) (lf 13758963909) (lf 135255903944894) (lf 13690830900)) (node (lf 1543675913) (lf 5302214727) (lf 3359067) (lf 100061329932340)) (node (lf 10805821584) (lf 6510321741) (lf 15704342539) (lf 1053942376416755766)) (node (lf 3691421747) (lf 129207784521898) (lf 918820090991345692) (lf 13959651408)))) (node (node (node (node (lf 1597575) (lf 792708307113869320) (lf 1597575) (lf 1597575)) (lf 135802505322647) (lf 974965) (lf 981870488727535644)) (node (node (lf 1302663) (lf 15570698288) (lf 1302663) (lf 1302663)) (lf 40136939708425) (lf 3490073) (lf 12483035194)) (node (lf 6862900449933387776138) (lf 1728595) (lf 3285391) (lf 125351037157428)) (node (lf 11074289796) (lf 15504023779) (lf 109960223178824) (lf 918844281589432392))) (node (node (node (lf 11074084997) (lf 91269397528596) (lf 11074084997) (lf 11074084997)) (lf 1564735) (lf 135255098540210) (lf 983080)) (node (node (lf 14026940557) (lf 15570960464) (lf 14026940557) (lf 14026940557)) (lf 1663051) (lf 3522869) (lf 13422755912)) (node (lf 87971467575436) (lf 103367511432038939215151174) (lf 3219847) (lf 8412553067204515938358)) (node (lf 26940786647049) (lf 127558718603460) (lf 981870486713860124) (lf 1053954470105055308))) (node (node (node (lf 1122313) (lf 7453250302382673575962) (lf 1122313) (lf 1122313)) (lf 13624729795) (lf 206716307144792) (lf 981896874993221672)) (node (lf 3556941843) (lf 51132727140427) (lf 3457353) (lf 14630715482)) (node (lf 12819095703) (lf 104576584816600607743361050) (lf 524299) (lf 100062001283126)) (node (lf 11745452199) (lf 15638249672) (lf 1026906483658752028) (lf 119854821277786))) (node (node (node (lf 1663115) (lf 96768163708966) (lf 1663115) (lf 1663115)) (lf 15369609413) (lf 3482023) (lf 15301640244)) (node (lf 5972877321) (lf 14966989007) (lf 3342687) (lf 102261024309300)) (node (lf 2885984291) (lf 53332690034775) (lf 102263641554996) (lf 8043699252721969889338)) (node (lf 3959873587) (lf 893029) (lf 1053928081825726492) (lf 114357061746768)))) (node (node (node (node (lf 1597587) (lf 9127526408) (lf 1597587) (lf 1597587)) (lf 1107986125593821334) (lf 1007715) (lf 1026906485001322524)) (node (node (lf 1695919) (lf 111063425695806) (lf 1695919) (lf 1695919)) (lf 48933703852101) (lf 3293467) (lf 13422362688)) (node (lf 1286173) (lf 1728707) (lf 3539313) (lf 1053962166686400564)) (node (lf 1368103) (lf 15772475619) (lf 112159246712908) (lf 1053952271081799752))) (node (node (node (lf 13221601413) (lf 9932832788) (lf 13221601413) (lf 13221601413)) (lf 12819325087) (lf 8121147495) (lf 5771788328)) (node (lf 11879587985) (lf 129206509478091) (lf 3309887) (lf 125358016593996)) (node (lf 6375612447) (lf 6510288983) (lf 3441021) (lf 100061330014262)) (node (lf 129205167055019) (lf 127558718357668) (lf 10469507100) (lf 119854821228630))) (node (node (node (lf 900799099506311300) (lf 96767761055776) (lf 900799099506311300) (lf 900799099506311300)) (lf 15235375299) (lf 1007725) (lf 126450683002920)) (node (lf 10537312389) (lf 100344827939107644646129676) (lf 3457357) (lf 983136)) (node (lf 4362346525) (lf 122610245001371) (lf 704523) (lf 100063611895862)) (node (lf 16040452263) (lf 109412288176133265261609002) (lf 819740900531290140) (lf 126451891093600))) (node (node (node (lf 112710479093893) (lf 108862791794726) (lf 112710479093893) (lf 112710479093893)) (lf 8412634141899923931268) (lf 3227913) (lf 12214337590)) (node (lf 5972959241) (lf 16040714443) (lf 3514795) (lf 8053588020)) (node (lf 12013838499) (lf 122610177917086) (lf 125351036878859) (lf 1026922976333529146)) (node (lf 12550824099) (lf 7449960551) (lf 8043699236229295472668) (lf 675614716802023432)))) (node (node (node (node (lf 4630585349) (lf 84671790792716) (lf 4630585349) (lf 4630585349)) (lf 11585104751532957909018) (lf 679987) (lf 524328)) (node (node (lf 2214731789) (lf 13154058308) (lf 2214731789) (lf 2214731789)) (lf 12101460473106039078920) (lf 3211559) (lf 15301640256)) (node (lf 18143888187405) (lf 1720516) (lf 3375481) (lf 128649974775860)) (node (lf 127005875364007) (lf 1876069) (lf 1053967664244621323) (lf 1026932871938097228))) (node (node (node (lf 73735) (lf 91269531746326) (lf 73735) (lf 73735)) (lf 175926223028272) (lf 7986798647) (lf 8053489704)) (node (lf 10134659219) (lf 129207314768067) (lf 3522881) (lf 786518)) (node (lf 6375596055) (lf 66526963769417) (lf 3383707) (lf 900819986804178998)) (node (lf 8633913991695749628042) (lf 135805726957799) (lf 10469769244) (lf 8053850198))) (node (node (node (lf 1138699) (lf 91270471270436) (lf 1138699) (lf 1138699)) (lf 97926681079912863791333380) (lf 1958079) (lf 12214255668)) (node (lf 100065692762246) (lf 114362968211596) (lf 3244369) (lf 15704457322)) (node (lf 87046201075363972919820304) (lf 120410617757850) (lf 1138784) (lf 1026920777310273590)) (node (lf 1450158) (lf 129207851638955) (lf 8043618171436002656284) (lf 82471627194390))) (node (node (node (lf 81605370723245044590002182) (lf 122056931524646) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 927851487757353094) (lf 3326221) (lf 119858981978166)) (node (lf 1269787) (lf 6510223437) (lf 3424613) (lf 109957605818420)) (node (lf 15235080355) (lf 12986944728738600517664) (lf 1026920779659116598) (lf 1026932871938015296)) (node (lf 1387172460461703188) (lf 16040943823) (lf 8633995046589074866204) (lf 738665111585325064))))))
set_option maxRecDepth 524288 in
private def p14066 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x68a0a3c1470131258e17c828492c3231c225495f92520f5a4aec40b12b711bc293495986920aca29bc4f50a6d078e223842e82df07040b781b481c7052406380e283bf078c04381de821f0304087495784ce0c9a4aac3ef0a61254e18a831e92a3074c46b494f886a14624a6c51908de10324a5c36106fd24ae1f5892a92930c541924947862a09bc192494584d60c9a4a1c39107c1250615e8358927f13c41be493d84b20c7a49dc10b06b5131626284dc926f24dc0ff493981ae0c921c9c3950726006a49bc415089124d618a83589267042c498c31506b50f66033806507d20f62497c90b048108860f48220925b05d40de492b80ce019449249298a46142a493c907089113ae1a684eb0a461122492c38707b5248e03480ab01312486004818e923f0e5c1f0491b829e0372276c39d09d924661a38376922b0c541af425384a60944217490385ca120245dc391075d1fe61b0846a8a7f012448d416181260582107c37b06050836107820d085d14f61c883e68a7703ac3fc453985a601c229ac2ed04fd14ce125827e8a5f1314165825e82ef05dc0c7427d848a09f2296c13b09011496058851d805a05a228ac53709ea0df226cc0bf1206037224bc4d90a6d086605f80dc842308442138218846708cc24b450d814a24620e3c061122905c60e3817080a700fc02943d988a20f621edc45107b50f5e22883d687ab11441ea435188a60d421d3c433074d01ce0308072836b01940da410180c60402081c063020509f6022827c856b019c15a427b808a09ea0cdc04303350ace03382b280e3018403844f785fe22ea100c435040107fe21a81fe840710d410141fd886a07f2225c43108950d3e229834e84431154110421f88aa087a227c431089d0e8e21983a2874b10cc1d2405580920152272c52509c9134e29a8532898314d426944998a6a1262003c51d000d127628e849c890314b424044bf898212fa257c4c1095d13d627b84f489b313dc26c45078a2a1432282c5150a09135e28a84d6899f145426745018a2a1402210c53f0841140e29f850689df14fc28144b9897213ba234c52f08d1131629784c488bb14f422e45378a761172299c53308b9146629c845c88d714dc22e44218a321082003c46b000d11a6234800691fb10d447e434d88a60d32470c06d11c1235e03688d6858301bc160407d80d201f203dc06900f5068602581a0858701bc16142c780de0b1a0d2c04b0349068e02581a2834f012c0d341bf80da06fa0ddc06d037506f603681bc919701b44654281809a0a02071c04901c50176023805c81bb012406e4059808e0162088c06b0221043e035810e850701341414285809a0a12467c24f119d13b61cd801a81c30124070407980d201e225bc02b015205a2119c4b704650a1e0268286896f13b425b44918a5a124248ec1891191246e0a18098890f011c017805880ff121c03f45178a2e130425f824291ab23541e444d18a5e1342162c06f05890b2603782c892330a6418149178882233248ac01d00e5122e245807e8903120403f44c9899214b4261825c8a3714d428d8420922700e406c44a589da129247cc06d11f1037e02480de82a301240a880dc9223012405f8910898f1474263491182860372487c035121b05d40c74483890601fa270c90b04850d361b0831106de0d3225ac535096911fe27084b908fd242e29184bc9213112c483c45d0a4214d4299490584de0ed2250c5150941240e042808f00a9240602480bf01bd0c36186837e89d314d427445238a4a148a244c48900fd23fe21a81e903fd23f60f481fc8a1f02ac28748fb815223ea23bc51d08ed23de21a81fd11da112a23dc52f08f52336210845d119a14620b8c065008605c447b81b5093e128e29784a291f701a40158078890b121403f44cd8a3a133247bc1710335015601680548a1f01a409588f6892b143c24a48f982ea06fa284c52d0991044e0358112832b14d428441918322002c0ca411580d6031c08a48f7806601e202dc04700b5144e02581d502e6068a237c46f0a2523d6026824b050523ce0068019031d015e01880568a6314c422e48f184d60c7a259c2fb05b511ce035811482ff11cc259417d82fa05fc21748ef80ea0b7a476c521094f14d425348eb862a23a6133831e88db148c23684bd047d239e18a8320896314fc25848d383fe12a622e88d30951123e06d820888e311c424744e78a7e139a271c53f09c52396113822903ee06f2471c52509510cc6220833701b60cc2470c1cf0379237e13782da91bb0af416d48db88920df4186c5230a4a13ca184c30901120c320bbc17702ea08aa46cc227045601b40ba81d10379235e0ba81ba8553093c15448d580de0bcc12782c882c7022404a816284ff013413f408d811a024400d44ff88ba13fc469c5250a6d23460bb8179085d233e02682f304fd05a6023805482cb05a40428164855301bc17982c080af011c05a82a900ad113621d834308990d2e1b1845305620fb41a5845d09ce233629f8530919705ec0dd48c98862112c1d288c78a4213f629a84fc918b114c1b182b1069d230e2188439067a1132460c4310876113245fc3170632006a10ec45503de08c410e48bd86c2114c1b78311069522ee1f8836705a922e645c873f067e1d3a45cc33506721d02224c431089122de17e83010f61) (q (ReplayFast.packedGroup 6 0x1a0451fc1e7087623b251ec42d13ce08d451ac22503a628d24ecc42d085208d44ec8224946b10b450782248f7b1ebc3e687970f7a0d8c2298a3491b30c7c175c429085a241446c82eb147a0b72175c42d0852241446c831705920bac16f8a3d82520c9a28ac2ff06ce145251dc26f049a0b0a49fc36f127e22f24eac0cd13a914de1a0853694730fa43664a3787d21b7a3c6c3010f191ae61f486b893d30c3c20f89e8946b10e419c8a00946703fc11341538126054c47249e993d20c923acc75906c61d1a468c8d1031d28c60f88235044d28be0f88235044928b621d8a009423238450847cf86d21f3a515c36906ce17fa35cc3f10d711b661f786d893db10d44f686d8945310e450049d593aa104420c8980944f2324290841d1349140620a850093b7276c2274a2592f61a123e7c15902451ec60c486268f531ea41b183610f611ea63e783670f51288e2238399085d28860c4862e943f1c1c1b18714943b23841124a1b8852109450d41d18456089c0e881bc93ab10c44ea477b86c20d9c3bd4a1b833a0f2250cc431124d242e0ad890a92c309644b048c7918e112250bc315063e239c126803b04ed184e1b3861293ab2804235841513a9272612c89c88efb285c1b383690bf517a606688e68bcf179c3be836b0bd1179e1b383690bcd16c61b585b0942f1eac1b586108b9b285c383836b0b99285e1b383690b91285618a8a13807a00e41924a0f941e06f2508c0dd043523361b088cc88db11b4225496187d625844c5461f8312187a4ffc9ff0891283e1ca89d8941b12bc50649b583ce26d2506c41503f913be277851e9417079c21f84208a6f057429b49a7934e2302504c437089501f601a807c940f079c0fe499784aa265a502c3eb07da1ada501c1e7030e07f2500c435124d23360f38311119913fe27f83a4934f079c4d349ff8a4213a445e472f91fe07fc0f3872e8f6b0cd43da49fd93b611224fdc06f117e0c7c190824d01aa006a0bfc0db02fd27e616482eb05bd27c60ac85ea8f8f1f1c4f883430f2d1f1e3cd87d906661f1a4fbc3ef093924e6138893893eb10c4219872493e7056c180838093e30cfc19c87bc93df08c44eb4593853a164a4d8c9b1076d273e21c89ce927f13a449f49ed87de241a4f5c01508e527a606681fe89c31384224492587d624924f3c235088a119a4f2c443071e0f224b5c455086a25aa4f1c443079124a621b892907a92786134898493bf269c22749b989a611ac29088e31372112a4eec38507de25b24edc9ad0a41242e121890b08950eee13c83ba93b305d41da49b7936e23024ebc92f1181275647181fe8ae30a742b849d382f6073c0df49d1854a0f241e64907920e113a4e7c335124d26461a1899093830fbc4e0498d804601ca29cc0a30a711316170898c813f02b426240218042027a4cec0c713390f561f483d4838f02740e3444d88621132465c1cf119527364e689cf00f50b1616282c3062a093419249cf801600340de8097058508860318065044127360438089037a006416149cb85fe0df24e4c0cd0649146621a84550a311356224852309a9271e0668202938b148c22549c383e2084a4e0c189074924a64948448937f0e441d849bd881a256c227440385ee074c1ee840293770fa41f883ef0f6526560a6810e931b091c16682b285030f0414048e182f623820c9c03d0325226e1cd82bb07c113262d285b303121702262c03700f1097614b82d3004a0b8c122825d0992265212ec29705a60094051833704ba1314181449d886e0e144c6844a831b11f424e818c8a6f14dc1c0481386ae044208fc0cd064d027e08f809f00e10a6e12c8948852b10a4192428d851a204c14d889a851b0a541468810933f10e422448ed889623b40ff429d933e01344dd829d052a0a4c456429d914a0a7445149bb809a011c409881705222052104c20912f1012e222804a92ff25fc47f49b9882a07fa4dbc521094e25e24cfc289133d26d622484210a3d26ce1c383eb074926c61e883cf071e0ed24d7c385074526b62538202913b0a3c44e49ab857a0f824d4c2490565269e29089a5894e07f2407c8130b330a4c14c889a8b23077412141ab835206ac40745018a0207f22c7c24504b90cee19d85990682163a19dc337067616424d1c81701da1fd24d0c0e50fe920b641680eb01e220aa416c82d01ce20ea025c04b009208d40f8821a933f0244041830a933b052406e4995848a0a3413d43238c060cd4308401380562652007c00d001e004c00c82f9917e0c8a140c2f90501266e12682c08913010409f8488933302ac0938078932f095c2174995815201624c9c27500720ed24c8c15d131f24bc227498d8a4213f41d1402d805a016a4c5c3870745262620a844a92a325441f04987857a0b724c2c38f1309125e1b3849709ed0f561fb838b07a912a621a84a884030334100498587960eba4c1c385086623324c0c1ff12ff12bc295844892fb0fa448445018a0212aa4bdc1e701a607fa4bcc1e703fd25de0f388f6895312a447e4975887624262188908891f1104247497380de01ac48a497180d201ac097496f8a3211bc204496d8a3214041d1496988aa134a0bfc43b02fd0826257896882ff0824224817f0a5525ae0f488d292d314ac2254183839e05ec0d141818302060c2174967885e060c115496582e6) (ReplayFast.packedGroup 6 0x1a0436388ab0d7d0bae0e8817f011608a40f881e50dd210ec38a838708a210cc22485210a360c44386408b845205fc0e881f103ca10b4085893b06be0dcc50882c5019a26040e881f1021610b449d835f011625cc0bf81e50a921b8411782ea84531b5c0bfc1d103f207dc216817f04520c8418f80d70686168c2d0801b068209843cd422982fe0744114833108c212ac1b086cc895707440bf8229066211840f8814d0db21dec44c446183e20794216810b12760d7c17a82c5019a260421c843b0ea90cc60bf86de845319cc0bfc17f0a020fac0e881f104521d341b083430cf908a60bf850103a207c43358669066a0cc20bfc1d103ca10b4085893b06be0dcc15782c5019a05fc0ff84ab0a0e24940d98461045105fe0e881f1085a042c49d835f06ea25cc28081e50dce1cdc2b483670a920bac117817e8a9325cc2138549057115a628083eb08a22862280c675070e0fac22881d103e210cc34386c50882140446686ce8a0315b42b4842703ca10b4499810b06be0dcc15c82c50d76033439d42c5864a04c416c82c483a307443ae86d4874b14041d2475d8fb21d740e883eb070e1afc21c891d0c4d22ae1888451067a1ef23ecc1d10dad1d760e8866c89c7098c19241d183a20d0c27144eb819a1c9a271c4eb09c61f640e8814d0eb9226651686848ebb0d8422989ec89d7138c3ec81d107d60d8433e8361086628c407f84eb0c4606244ef467d88a628a4516867c89c707441a1867304361f643ae81d0866319a432f836f0622230428f84e306611d7637383eb06c2114c3ae47d984361f640e887e914721d3644c84590e9a10cc366867f0d7a0e1c0f383350f7a260418780cd12c20c9244cc74d0ef61af419a8a008fb31fa433541d184360742393c259064d07460e8867506c2114c3ec84330dbe0e1c34387270d8907460e8810b0d9d07460e886ce8fd3042c0e8c227062a24cc23281d089d70cd4275474d887210ec3a647d987d61b7a3e3c36d07ea119a3dec43b13691ede19a8a2c8ebb10cc49342b982160c543ae835f12720ae232dc65106c6196a3d4c07702651e460c4862487af0e1c1eb41d192ce074236cc3e90db10ae615c87a08f1b27a428d477b88a6114436645178a2e10323b3c45308a21f42246c4a709191d760e8822b062a06023a1c2f7132e0b2239cc10b12290b5615882d48e4f079c188891689d710e427547218196037a259c2af09651c7e4ad840c8e2f114c22887a68e1707743124701825a00de01b81308df70bd41614537871e0eca26ac15d04850d2e33d83ed0d0904b60968131015601ea112c45308a21f320f1c38f03c508464af844a82a7003403b827313b1022e0458152840b1e8411241bd81ba08420a6c1bd04de09ac1a586b904b2053426a821b0df6081429b87270e021c2c38c8713116e28d226ac7150e1a1c1c38f8a1f0e421bfc158843906720bf426a82d48e070bfc18086f88df71bec19f83330e251bee38086e5866a1bea371c0d5064906f64a981bc82ff1c0c0bf86e48dc31c34390817f0dd114de10287170d72286421d84310dca1b8437182ff0a6d06f646c81bd029a1d7439c82050e8606f40a686e7040a1c5c35c8a188e731c5c35c87388ebb1cdc39083370e251d0e39387190e1623143894739943e1c845088a188e2f114c22887168dcf10ec21c86e68e6f0d0c19e870c828b1cdc1138145025914c62188906840b0d9c1b08704829b0534102834b862a24cc085837314760d7a19dc227045201b43d042c7866e1b12035c06b00da08a2102c14d04ea09ac132826f0ef61f4c35c84350436081419d87c70f4211441a187a908ba14c425784e7058e0d2c190830f0e7228cc3ae42c7866e1eda102c21b0fa60b1c18486b9086a22ac45687e90f1a117429884af09ce1d0c2c987a10f7a005406f8205069703340ff841f03ce0d2a102c84304360c84187834b040a226439cc767046e1ce2102c22f040a0894470887c8e871d0c500478d86ce0d843c64743887610e43aa874305621d323bdc14d04ca09bc163826b06121ae43bd821b08a21b5c3c88a11115622b450082cf0d691f4e040808b02ce25c23dec7a10036041c0e8421b9462041c10d4791867a0d143c8421b9462086c08280dc8f4307dc0fc801a8ef71ef43ec414d92a605323a5c36713951cee1b3873485d723941148087139a059c097414d85d611840a6831e8e6b10d446942eb863e0bac18781bd141e10d439a834b0f5210d435c874b08d6238c0f3811f03fd1cd60de82eb141e1cec1a187348e771f4c11783430f411ce607f8737825a04c405581668e6b1ae421a877b0e6a10ec51e89268e6b1dec39c87350e6e1cec462c2ff14691e863d0815d13ad1f4e216842514391e8635c87450eb627e23b3c6df0d9e1d76462834d0f411d2e22984510fa50d2e3ae87570e961d9c1b7834a947b114c2288786946b0ac449f49f9940210e433e475b88a611443ad49df889e148c4ef841908d51d161b383610e8927664fc82dc837b07c411a8445146208940828a35037a27640c04a35846a07c4112809703a60ddc4f34a1d946a119a507ca0f0dad284621c843b0e9d283e507831e843707c411a8445143a086a507ca3d142229020a6c42d044a089c0a68377012e283a508c319085a109411a8a31044a05345084a3d863e28f4520c327019a))) (q (q (ReplayFast.packedGroup 6 0x17940ae85f285cf109c21681be85630ac433e4009802a00220d0c2e71351032e16680ca83270e5c230417982f2064a04ec01d0139052603081a0822b052408a483b93a20f42046c43513bd0026004808c905b07cc511425184960942415c0d90076254a2bfc223010a021c2bf480f901e228a2f7c15902ba17ba2c5c3670b1507be11881ee861b0c344cf47e987e21fa20c2c19d030907be0f7848e903b2574225480d871e24120e8c33d03a10dd624e8259141214843e8851e86bb0dd41ae835902961094233448d821604b210bc0db091907560dc818482fb085410b81d502f903ae429883f01d620023fec1dd111d145e0ad85168ebb1d7421481d681f7010401f80fa8ff7062431147f7866a267a1e1c315057a155419241a78786069a3fac25304fd0586043816085d30ba44ac47f3807200d4098441788d6105c1d1411181820442246c0d301f212344bc402f805e016a3f4c2ff08111f5e20b88c88d7b10e435e47bd802e003406c41478dae0bfc35d406f80de0bd40a340e781ce1ef441580f50fe91ef607780e90fe5140628083e28b27267410a43a5874a164a3d8c1e70e751dd61fb84088ee706bc14f475d857a0f9a39fc07704e20b722f0c0a7120501a603480770da9068e15b891e814b007c14c80a482fb05f40d14169806205a2140c2a70502003402d42ad855a178213ec2e3051609f238ac39107690a8612582a08a6b022413f422d91c208b2152c2a50a691bee0f98a1b144519861e0824e8bc302d402e41bf830206fa29fc39707ba0f1a128c25106490ad605b853e81970b8412382b4819303240654597818e0372052c0a500a505c60d4817085430a84140458d88a216322c9c85b0ff603bc41d458d88a611543ba458b85fe0e022c3c26f0e45084e1c78212852b09bc14a89048b0b11441f6836b09a5160e46387b68afb15f43b983690bbd15f61b283610bc101b6036806f0a7915e622883e9143103460f680d103fd15d615b82da8ae713f44d2841d074d15c621d89768adf1ec4368456d883a07f2284c3ef06fd130e28484c28ab710ec3ae421187160fdc1084549872e0fe41f1421382f60f220a7c213042e053c2a480dc8aab0d7c4ca8358875f09bc1d744ad84de0c7a230c44307f20f1a1ddc1eb03fd0eae21c836f11b500ae015871485db1a4433081890c390a162128460813b0274029418d85da0a12011c023031a1e6a1d2c9a301ee03ac42141bb830206ea179c2f51335087e21d84390e7d073e0f7821e83430194031881c83270eac0c9417b82f6073c0d0405981c2037c042800900b1093e179824f050d083e148820e80870104021820a83af0af41af41a783ae069a1bfc37f08260e921bfca2708950d6e1b7894a853b10d43de425788520d6c1af82570df5024617a82c0811f22fc18f4083807a0eea026c1b70115012e173824904f501261c883e2808f1554023855b00920cdc0e840478ab602440478083009a0db41bb81670092011c19b856d12a60c542be804b053a15c42bc856f11d209ac22a85730fae15d214ec337053a16342c5859302ba23fc47484ad0b2e13d41b3837e853b0cdc14e88c30fee14a427a85830b0a0574474858706fd15f62be815d10b50136026855b066e1fa23fbc43912fd125e1f88496809b0134024884511620cac45347e9809a0124452832d10851f6e1b384d28fb30f74161458786ce161a3ebc36707e608a23e8c4a708aa07a44f48420840f07bc11882068f8309ac4c243d787d60f5a3dbc3eb13151e6e050898c8ef310d44fa476786c611aa38fc71f08951d76497844a8e9b07a439dc0d31301039e41b881701ce210a399c3e311960f22391c06900de0b7238ac0a900f505163d081448dcf0d9c11446e1862a0c642394145828a006a36cc14108e51b5600d810706750b1e16386d68d8320b43fd89a10fe51a0e13782de8cfb0d8449f400f84ca003a2bfc9eb03750eee037857e839b04241dd41cb839607341f1451b87220ec428d85a3807a0eba29cc0250a71168600a89208aff093400d456d8ada1fdc078883c8adb039407387fc84ab09541604569842e246c1094561901a224c1478894811b0c74084808d0df60d7a046c35906b60b0c084808c828b035408381448abf111c283842e8a93085c065c0cb085d146e1c883e7121a0ec2283c1f303ea006a280c1d7034512be0d68880895722fc00d80d50641118621682128187030c062842e889b19740cc87d687770c741ad433187e22532175c6f703ba18fa162c33d068a1a9a15cc77901b61cca131c10b06bd086e44688ad080a22d20fcc31704c60c7a0e8c0db108505fe1fb83ba829b0cf43dc408b81160534368808b029a05fc3ed821b03f20d840e887d084370cd43e041f9829a022c0bf87c1029a022c0bf87db08721c8c0e887670db228020e8c14d011605fc3ed872308c21fa20bfc21b029a1b640a6808b03a207e40bf84510d921a0c36083610f6d08a621889ce83f305fc228808b029a0c5408587e9127625cc518835f03ca109c1b982c5019a07440ff84af0a5607e439a836704520ae42268748845311342bf41f992e6022c0a68a050ac20ae20e8c08b029a19ba0bfc14d0db6022e0bf86d502fe07440fc81f7085a08a40458321063e035c2ad855f00360d1413086aa81170bac0458229070e05fc0e881f10866) (ReplayFast.packedGroup 6 0x10ec2258521094e13f439b87b912f203341c64027804e1a14013843b0892010c29084a7084219ca021c0270085036e069815d0405009e01386770c36113c29584bf01b61a020d8c20301e206c20aec1af01f9036e0ae859080b3061c0668294804f016406d81df004e077444640278876112429084a7004e25ec30c40278876112421888c10b4e15041fb80270b5906a60ef888c80b3036c21d84490a5612fc02c81dd047e090c118815d01161a3a02cc0db00b2022c10b405983a206a402c8622835310ec224852108a210c413583b308c20f2c1c5862a81b70744331843b0892147c29084a70a4e14140f783e9096211bc0f38979140e03340c38945052a1a5c34d869901b60bf410581a9081907be21d85470c6625e406689450c92192c067846883a307440b2843b08a207bc1c3885d07a20c8c4be41ef8876112429084fd08a20fac25489b283a30f5421d84490a3e12c429084fd0116074414e89b303de0bb21eac43b0892148427e83d48993035c06a8392842f18c410b863a83a3022c0e8869089531324261849f86d214c2230c4a703ce1e321eac69f13660b3e30f866283a308c44c886d082c30f54167877482870a3c40c40e182c2118202cc0e100b20742070c1d101c224040a186d8853b0a743344469886211a44d340278a42129c28f8a07004e25e2234c027136d0eae2e785f6870f0e1c0ab89f10f1108462088468840b0cd41d5414b87d20842053c0a70409044e0a58112802f0fbc4d74009802e002218bc31709c5123e21a87d0882f10cc20b446988ae1f5a1d1c43b0f610e2609b85e0841f10d4505420585c6083a0bfc455095101ae0358204819f10f40bf4043889e147c25883890d41009e01384b103ce010c22880ce8713022c34286c303de1a4a12dc25b07120e8a1c3c5eb02ba184214ec44f0a42129c27e8451070e0a743db4421944a17121c6c7270f6d0bd61b28704821f233c16d40958aaa0b0c04a810f05e90c4e2da83690d0107260e4860d06c617fa0e4c36506d61e9a0cdca2b0c2a0dac3d7416d88aa114439840cf819e05b20a6c343029905b625880db091e082c0b681c90336127c234838d062610821e3c443078d0ece4db89a7019a061c19284290765037e06f890106320c821e3c401078d0c8e191877c8b9f0d842fc43238646173c1b4871a864717644ab88eb019a26dc3a983228bb31d7c1b485d88ea70da41b287c88ea310e421d87508e8f09b401c83268dc710dc3a945d788521b8c1c945d38b62269c2e645b18ba60da41b587468b5716c432883690b55174e2e983670bad185651586148c270dac3094753887210ec3a9476986c60d9c3e547398aaa239a356c3e90d591c4622a84510d2514f621c84370e210ffe024853d07fe0b021e4c265071e09d41e4450186ca0dac3d2418383061402399c27507251b6640b883701e2216a130c2610955157e1f987da85eb24c417a8555862a1552217c315085d0f261e4855e845b07c42c9822c84c70d8413145f387e21d9a2dcc45306c208a22adc4ed085d140e3b683670ed1047608e855a87fb0fec1fe8098845708ac48f4263866a098a1bac385086e10c41ba421782ba27ba0acc159066e085a27dc5f30b710f5e27d850307ad087e10f89088be70da435545f18be20dac1b4878e8be317cc1b385f08dab110c1fc8466826704cc0984689857a1ce214ec25913d20a721d5c361075517be37f83670df10be63ca83d11165011e02382f880df011c0374069808e01a2041c0470105157e023855e8727011c1c9408f808e023a102c0470409141e02386d4828b011c0a244ab808e12aa276c0470a0d119602387a088c3011c4914099808e026200dc04700350f2602388be861b056c2c842b983ba2252131c36f061908ae46783c883030e5c399403b8db200ec473410d82b6162a01dc047021a1b644b983150d120c7c01d824d0f4208ac0858933030227ea115c0470db225cc18a831f00761a24086824d0f421e5422881650fc6118411582bd142e0e44217844512021f7c0ab82b8821b1b6418a868904c60d7c086882a8677011c276422b8bde1e5a0c0c047067608ac23281808f2b1e643ca468988aa1a2236cc4530d5104ce36c81328227088c08940c9819203720bfc38b02fd234e0f388cd819a23b2464c3f30ecd231e1f48530918b114c484483988761c7a40ec06700c620e21fbc43707ed15b627e84a70ada27021fbc3e907ee20723b3c4530ecd230e19a830c8eeb0fa43ba4803935610a44a0456f835e200a29ac1b9045500de01d803683a710cc4ee41bb87c20f9c0e981ba872b0e540b983b0898715bc336424b84960a8c29a435385a60094145824504fa130c12f425586a60bd412a447f85c20b44181847f00e523060ee85a4916b22d444648b78872242245ac8870656210244ac3f1112922c6229836313b9084621b82108b630d9c2d847d985ee1f62296c0630a591efe04280950615121603281c109091e6616283370f311e56162879506821efa456c18711f922ae15e891e914f12b4214890484d326fc13483ce91470fbc4c1489988a61154376489585fe1032449c431137121161fc891e908709a438a483d85ee0b023c5c3fd123d090612084bb097a129c2918936839f08c40e7417d885605f237ac71b0b9e056c37a45e58bde1e2c0ab861488c3)) (q (ReplayFast.packedGroup 6 0x53a0b0c1ab137e01b438a83f907920a9437d410d92e60c544a9882d0791025615b810d04d61c5435c80950116113c291895301cd043616281ee8013099413a897309da0022073c58d01cd00260048393085d039e218821f0a61028e051847e812b0254162826b12a613fc04a810d03e6039c2f3819b05360b1c2d5410d88a611443da822481cf10c422e8909097e10e421b820f0c0a1eec1868656812b07cc27f844f021a0254073410d889e07cc27f805b021a039e07381a6821b07c4222816d085d039e293846f0a420654218816501ce05841358673033627544a440e78a5213d429180e70ece1f343c3810d0c1907ce27f86b883df0f3c459416582c215040b283090336179429882fd0fc1069e38b8431089e14c40d3852082c311440b0853082db095c4ce816c834f08fc1d5418587c20954233417d88521324192416d885205f204ac73911ce254c1268094826707cc0c2405b834e04cc02d834b011605b410481ef0a621cdc44980cd128a22e2104c1a70266016c104826b12a50826045816d069622e4298868106ce19ea099c05b034e1c54099826b04b20784104865f053222e4227429988aa10c429084a709a623fc2f481ee84170d9c4a642098e5a1ca4104833f089d082639582090e5904ce38a806d02660a7a0d3c1a700b6082c14c843b0d72022c2c684e31211087e10f836706c21aca14cc1a708760a6430c429f84ea09942554133872204ca0d3c1a704160a7c198843b0d720d044698944868310ec218844b0a46087c19a833f0d4d0cc614f805b041610ec224852308621ae40458711043e0cc4359836112110cc61b38908853f069c21d829991a6239a10fc6c70ece1ad2105c71504d626fc0d6c17b079d06ae13581ac834f009c21d844b0e2a09ac18489bf034e15bc2a3866d0a4e133c38a8259041206ac37c42098a4e11bc29084c109ed07861f8867a80b7016c135871503c206b44a9875b0b621ae4371890883c3016c13589530e2a10ec35c82430ef624220ecc20b0ce506b61e5853683570c0414f89bd035e06b4430405b843e016c0ec843103560cfc01d85f103c21cf414c833083c30cfc2f8803b03c225d20d5c21f00b607640d58599041106ae2b083b30dd206ac41c421f8a2e127c2c2834080b70d0402d85a7093e0826104833f007617c410f42098b7e1a0435a836b087608244ba80cd08a6239c363449f861216b42a083010fe2127c29845ad8b7e1a0435586b506d628b417e87f08b4f151c2c241ab85fa1c0c37f405b83c20d0435c89bf0e2a09d40d3805b0355127e2d8843b093d16963f385308a2f1ae44df83cf0a2e1ae22ccc3f10d691616227856f0b9a149c26783090a8214c433684510ce61c5412c84110e061c7c3b987e48adf0fc433343b387e21c1a1a0c4a90b560ecc1a0803b12ea19021d9c4a9061216ac298854107661f9a2b0c707067e1be2073c5230ece1484228858501ce134a11fc717047e134a0b0c1610c2507861f881e10d49151e2a3833f0dc9155622a85de8a8f1c3419c86fe8a8300ec2f8853082f7069c0bd413383ee04ca29fc411138913fe4df84ff0e2913de27b87e907ab0abc1fa8942858f07741fb4133937e069c0ea412d87e21a2a01ac12d026600d41ea422b845618ba15bc343058d08ae0ee86a281330adc04c417b8722110c1fc817b04550f5e1eb89b2836f06dc04c412d8fe604b2271c4e30cb5145e1fc8517034e27920bdc04912860f2c0bd853e8a2f0a941e8450187960a92220c5a506d2189a21ec1dd0a2d09a61348714872b0e543ab843d0ec90e5621f84410f89003e4a3800e834b06940d3839489ff09ac1e7449f893e28641b385ba86870d0c19e86be89df0d0c19e865289c70d841b3864e89670fc435d44a987e21882149c1dd09c1064e20b819285171584149828a88e7171c1b486d6876b09cc1da446992a20f9a136c26d12910f1620983c488c31dd425989288843124408144179196152207fc1cf01fe08721e1c45508a61a320d9c259078503fe0d980ff0eb9078619f86b48397072c0f043eb872e1e2c46b83e687ab04cc03d808508e50c6e085831b057e0d7a1e2c43309fd0f0615d83e687170fc41f786b685330e2c39e429385320a4c44843b386020bf43284341868a0d0432e438d919e258c4a141a782f6069c024438b85fe1d02147c87d01de20fa146c28d051d0a9646783c1128506ae15281ab0ffe06b443442a590e215bc4314253831a0a941e2825285172024145880a8647203c191889d10290e1e40c88af052622a2147c28f113d0c8e2cc828b10210a3e40b828f11490bd613a80d712910bb62c3826f0bad0b26277844a853b1e741b285f4801f003c14a429b8ed21e941b087ac80f314042fe400f84de003c4ec803500f2022405782c911bd037e06f836b05e9090e121836b06c616f2121c5bb047f0d943594217842e0dac1b185de842f1dbc1b285dc841f10dc21c87808417114446341ef8e8a1d620e8c44b02bb148429184fd082d03a6066829a81cf0d9c30340df8b920d8c2e540438622083a013c0270086037c19e875481bf009c1a2833d008610ec3c980df08961484253867312f20334074832701ce0aac4234043804e010c19e83430e9d010e013833d068a1a9c013833d008610ec2258521094e251406689790cd1010e0138343067a) (ReplayFast.packedGroup 6 0x7c43c801d007f21bc05b80b3044d007e05a887b05ca021401f84df09ba11dc26384d108f6007c43780ad016e02cc411885305a20084112401f846202d443d81c3038a0704439888310da007c411805310ea0a84020824b1001014e2628539068e0d2408b811310950106257809c803f02a44008881110608c405a887b054221d400f82cd014a091c065825f035e0f5a01fc231016a21ec04d830305a20b344118875015a21bc0e28052800302d443d887f0002208c05480ad01562004437803f080a0074441888110f20a840e88874807f200401f80b510f60b9404d84db0a5a02e4075401d816a21ec20288830cc22202000c0b510f621fc172823101360184000883f008204fc240848b09b612e418182cb05a221e4154834706e20ca443e4001816a21ec43f82e50136022404380810002214c05882b5100221bc01f801d0a5a02e64ce884a80a7220c1508880803b007411880b510f6026c23a84db00a60c0c20284af05a6220c15088748147200400e80b510f608c4051400180c202d443d887f05ca08c405c8389000208dc0518878846f00fc40088cf054e220205cc231016a21ec04d84db06060b4c168887510f2233c43e82a3017108c605a887b01120a2443e8297052221d42998876845b20bc1168878845f09343ec82c304ee21b41e983ad02de217a116c1170236212c06088128433086441f4227810a20041138852817303dc40040b5816a200405c885304530214113c0f1044b03ac10fc219105d0876219895484371a240454215886a25a2048c3570121084636d8a210ce908262188208841f09cc38a8152841311745068908836f06dc34f4207859e1a7a0f9c74311a907be19a89fe83af061c0bf40a1814212120eac90500b5074617082cd0a19073e0ee85b6821304241414095812a06ee13783b6836f0774314410f821e0a2a0c6c24f031a23d416d41b388a60dbc0cd41938892149c237846083070c5450a88d083031ccc0be4173875205f20b8c173030505960f88593044d05861f4862c82bb10cc2af412f87f2060208ec673031218b208cc7910cd503762b4851312ca085404980dc82131ef4128403781ae00dc192408f81ae09b2037c1f9095609c406b8326809b1114026406982320d32009c013090e02d416f404d846a270a021c261011d005e0138017008625cc084404386860fbc1cf819100860f4408e4043804e005c133872301fe0d0c1cf804302ba0f341cb804d108a0fe42a484430126041411b82bb0372119c0378069025d05761f7839f032204763f5886b0a62130c1b0811c8087113c1f7839f004e010c1cb81df082e0fe422181931076086a08ec1df0f221a743fe863882130c5434482bd1272075c4a08109067626ac23181ba8087147c2908165008619ac1b0866c8087116402183610d960dd434640ff860e23ba04cc89b07c606e400d404d87fa0f8c1f0804d0131039e0f78506802f039c01381f3023a03fc0ae843b0896148429384fd08de0fbc00b85bd08a605844844017857a02bc4228259002e170a07fc0ff023a07cc0aec0d3147d03fe08e81f30876009c1e980e7089615c4290851f096a12c41f780ff03aa24242db857d0462081c10e837502e211b207fc43b0896148425a82bd108a057407f85e3036627da0aec5db06ea17b208ec1f30876112c0738027023a16cc0ae83ef036e0d9433541b78876112c290843309a6114c335415d8a4e11bc29084fd057a21141f780af04b2005c0ae83690e3902be15e88dd130e1c8c17d80af08120fd4401835d07ca0dcc0db411d83e6009c07385b30876112c29084b507de074444c890906ca1bb43788231023a073a0e8c43b0896148425a81d106d21bbc07f86f283a30fbc0d981d083e7197c2da83ef03e619fc1b2820e83e70c4c07441ef837201aa0eac4530aa9010e36986810d7e010c363416588660f0c269416182c20d841b285be82c31b1c1b485bc81cf0e7c073814f030e1422073c5cd029e061c0ea80e6829f016c0b0810d0f561df40a787b308a21e7c4dd8228829f016c0868161029e11142fd87ab0efe056c3be879f08720cd43fb88c304c6242c4c7852906da1e8c11784f5126a119c1c083f507ba101c5178164829f016c0b0810d0bf61c243a481f30f3d043602d816107e21df434f82090872242422985c1021a053c3e4410d80b605843be83f1021a17a40f7420980b605841f8877d0d3e180c10f87b902b6164432a410d821a1c3a0a7c15b029d043638d86f504120cd408641ab83ee06aa104c70f0fee1c6a0b0c161044a08442dd86b506d207440f78259019a2524104422582c2199a10fc431097612f429f84d28423016c1c540e983a203a40f742098d6210e4104416182c20d9c1b585be82c30fcc0e8825902c2047c0f7414f866a053a0b0c3f303a20844335845302c1084612c8952841f074427581ee83a310c40e88413082225b2104c243118a1aca021c38500850596298841102c907561f781d483e70cf41d141ef9126104420c88ec83ab0fc438441ab873a0752099c3990265069e1cd83c083370fc428a416d886622c20b2c44b1212149c22a846f0eee1fa43b84161916e19a20a7c44f021b14a427a858a81cf08441e2890880b702540d582c5012a113c291805b071e0584223814f0d72039c04a810d00b5053e0f88235045a)))) (q (q (ReplayFast.packedGroup 6 0x207a00ac1e7083a15ac012805f003e0194053814901820cec00d81d5002a005a032c02500be018c0338065109e0f9c060833a814f009402f82d90e2a005c00a801b0182029a00bc0170ad5007e0f3841d0ad6017c14a801f01520b640238015002f005c2c040a980ce019443281fb1065007e0308065104207ec40d40158ad6009402f801503560e740998099032e15941fa801e813f129c0ff80cd052a000a04bc05f004a06e400d82d90a9e018c03388511332088c083809f015101fe03180670b2a166c02bc363069d0096012856b0ace24ac28585230159009601285650ad601940a58566804b02bc290819509d212d42b58027088a018c0338065004a167c05881f1046a0f641f483f507b602d4233841b0166166a012c56b004e02dc0128a310ad6009c0f881e3061e13a4031806700ae0db41aa83510ab1015e2b58027032a12644f383f50116018c1ec86730a8a01fc2ce40258ad6009c02b81e30ad6009c14289d30049024e1c78445012e10040cf83c713c60f2c3fa40578ad6009c0fa802513a60b9c04981bc804b018c0308065109a209402b802510aa20c425b80f1100902de1c7856b004e1114031806100ca08d411c80b7037e0834412884d00ae009425b86c0816f15ac0138239047608d41c7856b00c601940ea86e111f2213205ac0af0a4206542b58027088a019c0328315085e078c1c1859f07d20f6a059c36d06a102c62bb82210b1102be2b580ad8686113a055c3ef1146074c39a830f139102a644b8859047a2222053c06300ca2132052c4090f8e0df2051c39f000501ae035866c81430f8c41e83e680d723fc3474055820e069c19d805500d5015e02b812702c5012e137800f0096229a034c06906b501c621882ff00e2104438f409d91c6280a002c005064d026e4718523131207f2048c8a700b502261c883ae80af050402b408186c60202043c6e3072902161fd81a2810710940c2408187da0b5203fc0d30f9d01c617f820a80bb11343b0400d8722003413a83ff0e2a235c23480970581015e09380e080ab117c1f1405385960432027c26b079622ea025c03900090116212842d06320372020c5a3076100fe4808721064900c61d7826f0b0e05f2015c84300b500a621c820503de0bec15788de804b00cc060812901b100860cc8000803f10dc16483bc8007000c00e83ef003e00840c881df10ce07741bf866280430dfc30c401f8986081c01081dd003a0fbc00187790c4613bc00f85b90231007e3fb852708de148428f843903ba18641f7801f0c420d9c074401f87de007c24e8583004a18ac1fc811c803f186412c83a1003e1104247821b0c39007e1f7801f12d202bc30e4025893a160c31588ab02390086010801d0ff619a2010c00303be0cf4446401f8af2047200ec1df036e007400f83cd07a20ee4012819110ae008440380ef01ea2104488883480430a2415582ad054e0082012c01d036e077c07980f701da20d440384d91081008643388851116221c014835304fa091441384cb0a5e00aa00fc1b703be223a00ec1b70351000e0ef81910456084443340018006214c00f800310a60004292882e800b0364062831e8003000443d8057023d000600084b70002000c42980050a1e20ba002c01d1001000600288750006214c0008169003f007c4004005800a20040018853003f00744178911051d007607a887c800b208c440800100ba0a9c43e825d10ed000e000801d1002000c41f80e50a3a20ba001c003105e03cc43e4003803a200402a800190fa000c42980010856109c04280ed019220fa001c0010856109c04280b11002032414740018002200443e8085051e03d410f4001816a21ec0008877016621bc202888305022202000c0a9104601840588853016621bc43e8001016a21ec04d801f10ea000c16582d110f209341798091068e212c08d8135000a040405d80bd02a220fa002c2e3008a0dec24a849100fe126c0ed815e800702d443d82e30162214c054882310fa00041188085014e137c26e84cd09a211ec010882f000a000c13d832b0431001605488230162214c010882f013602140388005022e046c1a381111095007e05888530152208c11880b510f60b4c01280a709be131c2c74005813602140108071034208b2000c0b510f621fc000837910f9000643f800110ee007c411803110a602c400280a310f100160588801007e02d443d82e50462026c002830309ba11ec0e34005816e21bc0308045016a21ec17282310136022404282cb05a6014c43a886d049a266c0e082c307a6001425184a50906122409d883f0b2e212a002c1c1008a06d40b7816b000a217c041831d0082028409d813f1096031c41f4041899a09ec1968321122220fa018c03f00c2011405a887b05ca08c404d8089026e01041c4848309b6013c251830310020b2c16882d3016621e443a886f00622204155822e808300fc05a887b05ca08c40278801016621bc0e181c110e621b402084df09ba1334268847b010221e412482d100960ba4159832d10960d1c41f82230229020605a887b010e0f74029879b125a217a029c2cb05a61f641268874808308c405a887b01360c0c16582d11102010443c404f809e0554114403f910600fc05a840510f501063ec8403077e265a00fc0ab10a602a4400801d81ee21f2000c87f0002) (q (ReplayFast.packedGroup 6 0x129c035872f003500c60178019005a099c01f88eb13b212dc09583a4805f099c391806e8053007c01482670e460c9418b8429063200bc04580e708be0262017c26701fe01dc3d48131020a059a014c267003e1c8c475806f01ae099c3918019005227640dc805500fd00a6094807f0115007e00f8267063e0014214800312ae00e4014401f814600c4016802f13c2069400f86dc8063028c016804b005f1c943b187d50f86056430b402d80062784133831f008a229a007c033005e003a012c1750141003e007802d0066061c16285d3061200cc0c3805d0ade025c2d2400f805a00cc001800f04de22ec1e7826f11761404012402d8006009c018803300760c2402888bb064e00b401e832280a30c2401d8265075a01440ba802f0a3601241c382f704fd014613a818e8063000c04a8003004e05ec018403d8a020e32019c00300b620341e781ba804b0a3401d40078006001c01286cf004e1b341fb807c800f1b3c0018033000e00840c3867f0ae219aa019c6cf015a14ac25f852709421484253802500061a7433586250b2200f40198625036219aa01ec6cf015a14ac25f869d0b22149c2508521094e00f402d4033830e029a011c3050ae9001e01986cf013e02a406986bd068a001c028815713fa0904270844907461d3439d81870386148429481eb03da014c24c84a708e2036c07c8023027a0484119810280a31af43c189fd030e053c40681d504de1e141c881930f0d001e1a286bd013e02a406980ad12fe148429484fd0932129c4d6847101a20eec0c3818b00a6001c0ab869c800f03ec07e80f900a202bc003825b08b6049409180730272108423c40af88fa124c0e381210272040a054c719068a027c37881570d7a1bc41498638813f16bc057860f0d7a0d1422485210b96027c00480a90c1102be144860b0212180413c83cf1151027e2e5809f000502a60c4856c814f0024134409f80ce175204ec3cf075d025e381866c8077025c17c803b0d5e02b42908523094e027427d845b0862022c053858704de027c0be8065120a22b434740a780b622b4281409f8b0e09bc0be8905030e23f44a9876a813b00ec17c866d0bde0d8413789530df900ee3578097086200ec35684d30a4202b204bc2f90722025c33286af015a14842538523086211140ea818703fa079421780090d5217cc1e7809c812f1abc1c881d5030e025c33c409d875e1a9204bc5710cc902561e78030802f10d41f881d7002d024e30c8663061a16ca046c6710cbe066430c4035872213fc1e78034810b233c109408389a6115c228800b0ce501fe0fb853480fb00243654075815a1484253805b030e01f4005405d934e0784046405787e2015a00fc01f0002017403a85c702b21a1a007c5a11226003a00dc01b00c901f62b788fd025901ee1f8800a80eb1bac0cc863e80e302540b981d480cf079c21d8571030e016c466829480cb114c3fc4041882a07f429e403580822432014c3b500b5006e1f7866e801300241c781d500361f04004838f088e07c421781d5046a024c517890f125a1a0c04286d50f7e0dda00dc1f100ca024c4968a2e801300a41c78447015a148425381d5030e00240fe820303ca0334217801b006a003a00dc0ad0a42129c0c388fd025a019a004c0350012161c00d40358f820e3c0ea844707d6233c097401b8f8200a40568521094e0e3c0ea8187088e002413788f30306168403881530036271c0ce826f088e060c47989d900ea0e3c1d7832503e6237c1298a1b05e20c2a004c029015a1484253838f03aa061c2238035085e00240384035815a14842538029071e07540c389c70b4200d2038c42d03ca08041924067842e002a014c029015a149c237866d0cce198c15c861880530e3c0ea84470cda19a401481830cd501961fc838f03e208d404181e280170824208841911ed001e005800680c70f2c1a188b280c322840a188a880bf007c36e405786ce11ac04e8016808f0fc437340338d9e19ac354869d01461b240128625006627843658a0907ee1484293852b0d9a129c25084bf0056164401ec187036100ce35983f100e21b1a012c70b0d39008602d820f05da075200fc7570042196200bc2ff07e21c5412c849707aa25ba00ac0df03b1002e2b5800b0a420052005c00b015d005622584390aad002e2a584b50442153427484a70016005400b8187040607f4066841f1292018c033855300ae156200bc015001615ac29184e9094e10c402d814f13d2005c03f85531192156200bc02500be2524085831b01ae0354232853500350056005856b0982019c0308259002a016c2b1855307e60b5c1b3855c802b09642b584a7004a017c0c38179007a080c06685730ac6099413585510aae0ce400a807b00fa123438080e70afe028200ac3ad00c220a2005c00b002a09bc0c84015894e002c0c3811f0405002e01284a700be0054005827113d2007c15e806f09d2018c0338016803f129c13889e909d2018c033873f05ba00cc4a480178ab2150c1b2834e802b07e402f84fd004a018404f841d002a06e400b8295008e096400f881b03f60e9c2b1401f80be009400a81b9012e011a00bc05f004a00540dc801b03ce018c03380d5018202fc00f850f11f6005c424853b1039005e012856b07be07540618445002d007e02f80250372006c060806300c2) (ReplayFast.packedGroup 5 0x1b72024c00108e5011e00084b2808b000411540438002051a020c00105d500fe000857a80730004389403580021aea019c0010b8d00c600086f6805f000436b402d80021a8a015c0010d2900a6000868680430004362401f800219d200cc0010c5d005600085d0801f000436f400d800228da005c1cd000d002618a80068003005400584450002000c1c881d5006223cc486818301410006001800b0012000400a803105ea0032005c00900020054007801f0016023c00680028017007c007801500060e44015826b11e624344a980a08013002400a8001000601b4015802d0031002600a8009001e000c01a8a2e8003002400a8003072213fc0b880270052019c000845b03c2013403a40018012005400184ff030e0004014809b0a220e440138021001500a60048671141214ac25f80930cd9009e002809c8043090c18a8a13121a01241fa840b039e07741b586988013000c0048063001d007e002800e802b000c014801f0042061c013844503060d0c00a8027001202b429084a70082001c2938505040603344a2803b005e0d8c14e81c9019e01e2017c00708a61ae450040298062009a010c8a7029d007e013801f0042016c406897300e1007e2228009008a006e50988d0800310c400d80030002022c014803b003e02b40b0805b0b5614840c3808280530004313833f089e14a427a852708de006c0458027088a08d40b0830108820292000c0030036189c21883910002003c05681f1088a00c4291842f095200a2000c00300560e4400d86270862013c00284a902e2000405681f1088a148c21780288003000c30d800100ce0232016c10b005d006e00180330c4e006c01c803f007602b42908529094e13d401685a906d227cc321403f807200cc00d8627000a09ac02d844f030e148429489db12a6129c27484f5000e23f42d480690c8d00e6019801b0c4e0cfc19a803b012200140c385ab001600141f8864c803700cc313801b00b6061c277844f0a42129c47e864506ce01ea00dc005003500ce0198039000a00c400740398c6a18c422a8627008e18da019c0a30c7900c6002826f1362004c01d8009031a0f3c030402f8fe605da016c8fd030e0242014c065000d00961ac8006804724c40034019800a1d1c0218019073a009200dc00f00120252008c095000b000c0088267063e255c0028429132500461338327005a099c01880ff005e004406b80d50676008c00c803f0396006c00189e1034a0a1c11588b500bd006e01480cd11d6001c01680a30066053400d4033806200b40178011019a278403881a5010e112c0c380010a4226b4046401b88621d4422485210a46))) (q (q (ReplayFast.packedGroup 4 0xdb400084f10e960174066833712d600e2000c009000200bc01a801908aa0574478801c80170004017803500160062007c4f109f2085425f803100821352005c00908aa002c49e8496801700244788778800300bc01a82ff003211540238309002e00fc018803900aa0004004800f055e233c01484f10b161d2c0ad836d002a008c005831f04b2125c3f6832d049a1de43ee827501c60604008402985fe0d9c3f784d2801f00bc00c8035002e00e4000800900aa0c2417f8455004a0db43f7819a8003015417f81b305620dbc188867d081e003c3a582af09e62114272800100760cba00bc017005e006401a8367008e11540f4811f0e69005e0178019006a0d9c023845503d21cd406684350a32135c17f8259092e0abc02e8081001e005c00e816d108a000200cc02b000e0064023802d006600bc021843c802311142ad400780be022c0088549088621141fc8007009e0212003c01d055e022c0038453005e0d8410e84e7117a0082008c08b000e114c02f8001003e00bc014836103ce10fc00880ab0039004601784350022015c01a40078fa60144004800700fe00dc029814480bf111411a816480bb0024190405b85de246201dc27900750156199803a800f0d7c0034053857e001a028c10b000d0136087803a8097110c09740018002) (ReplayFast.packedGroup 2 0x1140ef8013081a0bec026400b8016000a007c00f06c200ba007c4530056007c00081e900061cd402c817e8017009c002826f0852108c00d89b0800300bc00c8047006a0d9c0078001005e00d4005843500420cdc0d9400b800200bc01a803906de0cdc3a54001805e00d41b38019008e002400582af004a)) (q (ReplayFast.packedGroup 1 0x340018005011200f41378715008a0f3c0ef81ad0026012c1fc804d13ce1efc02d40078002003c2298003000a09bc0038049003e253c237800b101a) (ReplayFast.packedGroup 0 0x40028003001212b2002c007008e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14066 : (runProg 6 (evenMask 217) (s14066,get4 s14066 0) p14066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h52 h56 h64 h76 h84 h86 h90 h106 h107 h108 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u92 := (R (R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96) u124 124)
  have good : Claims4 f s14066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6808 u28 28) u92 92),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1312 u28 28),(R u127 Z2869 127),(R Z5021 u107 107)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1814,Z3382,(R (R (R Z5215 u22 22) u86 86) u112 112)⟩,⟨Z621,(R u56 Z2047 56),Z3780,(R (R Z5361 u90 90) u124 124)⟩,⟨(R u65 Z854 65),(R Z2480 u64 64),Z4347,(R (R Z5620 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6947,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1472 u30 30),(R u57 Z2948 57),(R (R (R Z5062 u22 22) u84 84) u86 86)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z7746 u28 28) u52 52) u92 92),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1847,Z3512,(R (R (R Z5243 u22 22) u86 86) u96 96)⟩,⟨(R Z673 u30 30),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z3859,(R (R (R Z5401 u90 90) u112 112) u124 124)⟩,⟨(R Z964 u84 84),Z2570,(R Z4714 u124 124),(R (R Z5723 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7238 u28 28) u92 92),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3034 57),(R Z5090 u84 84)⟩,⟨(R u65 Z418 65),Z1919,Z3620,(R (R (R Z5279 u22 22) u86 86) u107 107)⟩,⟨(R u71 Z733 71),(R u12 Z2260 12),(R Z4051 u84 84),(R Z5447 u112 112)⟩,⟨(R u7 Z1132 7),Z2645,(R (R Z4931 u22 22) u86 86),(R Z5803 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7496,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u106 Z1740 106),(R u128 (R u127 Z3247 127) 128),(R (R (R Z5194 u22 22) u86 86) u90 90)⟩,⟨(R (R Z544 u76 76) u107 107),(R u7 Z1981 7),Z3696,(R (R Z5314 u90 90) u96 96)⟩,⟨(R (R Z805 u76 76) u96 96),(R u62 Z2351 62),(R (R Z4230 u22 22) u86 86),(R (R Z5492 u112 112) u124 124)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z2766 u118 118) u125 125),(R Z4972 u112 112),Z6331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6831,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1364 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),Z5030⟩,⟨⟨(R u71 Z322 71),(R (R Z7691 u28 28) u92 92),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1818,Z3388,(R (R Z5223 u22 22) u86 86)⟩,⟨Z632,(R (R Z2077 u112 112) u120 120),Z3803,(R Z5367 u90 90)⟩,⟨Z879,(R u57 Z2515 57),Z4399,(R (R Z5632 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7032 u52 52) u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1497 u94 94) u125 125),(R u121 Z2961 121),(R (R (R Z5067 u22 22) u84 84) u86 86)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z7752 u28 28) u52 52) u92 92),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1857,Z3566,(R (R Z5250 u22 22) u86 86)⟩,⟨Z683,Z2196,Z3863,Z5419⟩,⟨Z971,Z2589,(R Z4907 u84 84),(R Z5730 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7301,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u1 Z1672 1),(R (R Z3092 u52 52) u64 64),(R (R Z5115 u84 84) u96 96)⟩,⟨(R u65 Z427 65),Z1923,Z3642,(R (R Z5286 u22 22) u86 86)⟩,⟨(R u71 Z742 71),Z2310,(R (R (R Z4190 u22 22) u86 86) u90 90),Z5458⟩,⟨(R u7 Z1146 7),Z2665,(R Z4941 u90 90),(R Z5817 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7518 u108 108),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1750,Z3319,(R (R (R (R Z5199 u22 22) u86 86) u90 90) u107 107)⟩,⟨(R u12 Z550 12),(R u7 Z1992 7),Z3735,(R (R Z5320 u90 90) u112 112)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R u62 Z2364 62),(R (R (R Z4246 u22 22) u86 86) u124 124),Z5521⟩,⟨(R u57 Z1242 57),(R u62 (R u56 Z2774 56) 62),(R (R Z4984 u96 96) u112 112),(R (R (R Z6555 u28 28) u92 92) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6840 u28 28) u92 92),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1388 u92 92),(R u57 Z2938 57),(R Z5036 u112 112)⟩,⟨⟨(R u71 Z329 71),Z7705,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1823,Z3441,(R (R Z5229 u22 22) u86 86)⟩,⟨Z647,(R u57 Z2095 57),Z3828,(R (R Z5385 u90 90) u107 107)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R u121 Z2538 121),(R Z4486 u112 112),(R (R Z5673 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7108 u28 28) u92 92),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1554,(R u62 (R u57 Z2966 57) 62),(R (R Z5074 u84 84) u90 90)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1879,Z3572,(R (R (R Z5259 u22 22) u86 86) u107 107)⟩,⟨(R (R Z703 u94 94) u110 110),Z2212,Z3873,Z5427⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z4914 u84 84) u112 112),(R (R Z5736 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z7356 u28 28) u92 92),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u65 Z1700 65),(R u62 (R u57 Z3129 57) 62),(R (R Z5141 u84 84) u112 112)⟩,⟨Z446,Z1928,Z3663,(R (R (R Z5292 u22 22) u86 86) u112 112)⟩,⟨(R u71 Z749 71),Z2321,(R (R Z4207 u22 22) u86 86),(R Z5475 u107 107)⟩,⟨(R u71 Z1169 71),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R Z4950 u90 90) u124 124),Z5824⟩⟩,⟨⟨⟨Z269,(R Z7584 u108 108),Z269,Z269⟩,(R u106 Z1756 106),Z3337,(R (R (R Z5203 u22 22) u86 86) u90 90)⟩,⟨(R u12 Z557 12),(R u71 Z2013 71),Z3759,(R (R Z5344 u90 90) u96 96)⟩,⟨(R u1 Z823 1),Z2423,(R Z4266 u90 90),Z5536⟩,⟨(R u121 Z1274 121),(R u62 (R u56 Z2786 56) 62),Z4991,(R Z6675 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1392 u92 92),(R u57 Z2944 57),(R (R (R (R Z5057 u22 22) u84 84) u86 86) u90 90)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1831,Z3452,(R (R (R Z5236 u22 22) u86 86) u96 96)⟩,⟨Z653,(R u121 (R u106 Z2119 106) 121),Z3833,(R (R Z5395 u90 90) u124 124)⟩,⟨Z926,(R u121 Z2548 121),(R (R Z4594 u107 107) u112 112),(R (R Z5691 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7182,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u127 Z1597 127),(R u57 Z3021 57),(R (R Z5080 u84 84) u90 90)⟩,⟨(R u71 Z369 71),Z1902,Z3613,(R (R Z5264 u22 22) u86 86)⟩,⟨(R u7 Z716 7),Z2250,Z3877,(R Z5435 u96 96)⟩,⟨Z1067,Z2613,(R (R Z4925 u22 22) u86 86),(R (R Z5796 u107 107) u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z7447 u28 28) u92 92),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1712,(R u62 Z3182 62),(R (R (R Z5163 u84 84) u107 107) u124 124)⟩,⟨(R (R Z487 u76 76) u90 90),Z1957,Z3677,(R (R Z5299 u22 22) u86 86)⟩,⟨(R u12 Z771 12),(R (R Z2342 u110 110) u125 125),(R (R Z4223 u22 22) u86 86),(R Z5481 u112 112)⟩,⟨Z1182,Z2743,Z4960,(R (R Z5848 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R (R Z7591 u28 28) u92 92),(R Z294 u86 86),(R Z294 u86 86)⟩,Z1773,Z3372,(R (R Z5210 u22 22) u86 86)⟩,⟨(R (R u12 Z569 12) u28 28),(R u71 Z2022 71),Z3764,(R Z5352 u90 90)⟩,⟨(R u65 Z847 65),Z2459,(R (R Z4306 u90 90) u124 124),(R (R Z5589 u96 96) u107 107)⟩,⟨(R u121 Z1280 121),(R u127 Z2862 127),(R Z5005 u112 112),Z6773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6814 u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1314 u28 28) u30 30),(R Z2874 u120 120),(R Z5023 u107 107)⟩,⟨⟨(R u71 Z319 71),(R (R Z7596 u28 28) u92 92),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1815 u107 107),Z3384,(R (R Z5216 u22 22) u86 86)⟩,⟨Z625,Z2052,Z3784,(R (R Z5364 u90 90) u107 107)⟩,⟨(R u65 Z856 65),Z2507,(R Z4370 u96 96),(R Z5626 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6961 u28 28) u92 92),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1487,(R u121 Z2955 121),(R (R (R (R Z5064 u22 22) u84 84) u86 86) u107 107)⟩,⟨⟨(R u7 Z338 7),(R (R Z7749 u28 28) u92 92),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1848,Z3519,(R (R (R (R Z5245 u22 22) u86 86) u96 96) u124 124)⟩,⟨(R Z675 u30 30),(R (R (R u106 Z2186 106) u108 108) u122 122),Z3860,(R Z5404 u90 90)⟩,⟨(R Z966 u84 84),(R Z2581 u52 52),(R Z4716 u124 124),Z5726⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u127 (R u121 Z3055 121) 127),(R (R Z5102 u84 84) u96 96)⟩,⟨(R u65 Z421 65),Z1920,Z3632,(R (R (R Z5281 u22 22) u86 86) u107 107)⟩,⟨(R u71 Z736 71),(R u12 Z2261 12),(R (R Z4055 u22 22) u86 86),(R Z5455 u107 107)⟩,⟨(R u7 Z1137 7),Z2646,(R (R Z4932 u22 22) u86 86),(R (R Z5805 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7497 u108 108),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u106 Z1743 106),(R u127 Z3254 127),(R (R (R (R Z5195 u22 22) u86 86) u90 90) u96 96)⟩,⟨(R Z545 u107 107),(R u7 Z1984 7),Z3716,(R Z5315 u90 90)⟩,⟨(R (R Z806 u76 76) u112 112),(R u62 Z2356 62),(R (R Z4231 u22 22) u86 86),(R Z5497 u124 124)⟩,⟨(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R (R Z2767 u118 118) u125 125),Z4974,(R Z6335 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6832,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1365 u28 28),(R (R u56 (R Z2900 u52 52) 56) u64 64),Z5031⟩,⟨⟨(R u71 Z324 71),(R (R Z7692 u28 28) u92 92),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1819,Z3390,(R (R Z5224 u22 22) u86 86)⟩,⟨Z635,(R (R Z2081 u112 112) u120 120),Z3805,(R (R Z5371 u90 90) u124 124)⟩,⟨Z884,(R u57 Z2518 57),(R Z4414 u124 124),(R (R Z5634 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7043 u28 28) u92 92),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2962 121),(R (R (R Z5068 u22 22) u84 84) u86 86)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z7755 u28 28) u92 92) u108 108),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1860,Z3568,(R (R (R Z5251 u22 22) u86 86) u112 112)⟩,⟨Z689,Z2198,Z3864,Z5420⟩,⟨Z973,Z2596,(R Z4910 u84 84),(R Z5732 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7322 u28 28) u92 92),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z1689 65),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z5118 u84 84) u96 96) u107 107)⟩,⟨(R u65 Z428 65),Z1924,Z3644,(R (R Z5287 u22 22) u86 86)⟩,⟨(R u71 Z745 71),Z2316,(R (R (R Z4191 u22 22) u86 86) u90 90),(R Z5462 u124 124)⟩,⟨(R u71 Z1158 71),Z2695,(R Z4944 u90 90),(R Z5818 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z7529 u28 28) u52 52) u92 92),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u106 Z1752 106),Z3321,(R (R (R Z5200 u22 22) u86 86) u90 90)⟩,⟨(R u12 Z551 12),(R u71 Z2007 71),Z3737,(R (R Z5325 u90 90) u124 124)⟩,⟨Z811,(R u62 Z2368 62),(R (R (R Z4247 u22 22) u86 86) u124 124),Z5524⟩,⟨(R u57 Z1244 57),(R u62 Z2777 62),(R Z4985 u96 96),(R (R (R Z6563 u28 28) u52 52) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6841 u28 28) u92 92),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1389 u92 92),(R u57 Z2939 57),(R Z5037 u112 112)⟩,⟨⟨(R u71 Z330 71),Z7707,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1825,Z3445,(R (R Z5231 u22 22) u86 86)⟩,⟨Z649,(R u57 Z2097 57),Z3829,(R (R (R Z5388 u90 90) u107 107) u124 124)⟩,⟨(R (R Z913 u84 84) u86 86),(R u121 Z2541 121),(R Z4506 u124 124),(R Z5676 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7112,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1579 u63 63),(R u62 (R u57 Z2970 57) 62),(R (R (R Z5075 u84 84) u90 90) u96 96)⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1893,Z3579,(R (R Z5260 u22 22) u86 86)⟩,⟨(R (R Z704 u94 94) u110 110),Z2247,Z3874,(R Z5431 u96 96)⟩,⟨Z1023,(R Z2610 u122 122),(R (R (R Z4921 u22 22) u86 86) u90 90),Z5739⟩⟩,⟨⟨⟨Z164,(R (R Z7413 u28 28) u92 92),Z164,Z164⟩,(R u65 Z1701 65),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5158 u84 84) u107 107) u112 112)⟩,⟨(R u12 Z452 12),Z1937,Z3672,(R (R (R Z5293 u22 22) u86 86) u112 112)⟩,⟨(R u71 Z751 71),Z2332,(R (R Z4211 u22 22) u86 86),(R Z5476 u107 107)⟩,⟨(R u71 Z1171 71),Z2719,Z4955,(R Z5833 u124 124)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z7588 u28 28) u92 92),(R Z270 u22 22),(R Z270 u22 22)⟩,Z1757,Z3339,(R (R (R Z5204 u22 22) u86 86) u90 90)⟩,⟨(R u12 Z559 12),(R u71 Z2016 71),Z3760,(R (R (R Z5345 u90 90) u96 96) u112 112)⟩,⟨(R u65 Z840 65),(R u127 Z2441 127),(R Z4270 u90 90),(R Z5559 u112 112)⟩,⟨(R u121 Z1276 121),(R u62 Z2789 62),(R Z4995 u112 112),(R (R Z6738 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6891 u28 28) u92 92),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1393,(R u57 Z2945 57),(R (R (R Z5058 u22 22) u84 84) u86 86)⟩,⟨⟨Z334,(R (R Z7741 u28 28) u92 92),Z334,Z334⟩,Z1833,Z3469,(R (R (R (R Z5238 u22 22) u86 86) u96 96) u107 107)⟩,⟨Z654,(R u121 Z2126 121),Z3835,(R (R Z5397 u90 90) u112 112)⟩,⟨Z940,(R u121 Z2550 121),Z4627,(R Z5703 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7192 u28 28) u92 92),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u127 Z1598 127),(R u57 Z3022 57),(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨Z387,Z1903,Z3615,(R (R (R Z5266 u22 22) u86 86) u124 124)⟩,⟨(R u7 Z720 7),(R u12 Z2251 12),Z3878,(R Z5439 u96 96)⟩,⟨(R Z1070 u86 86),(R Z2634 u52 52),(R (R Z4926 u22 22) u86 86),(R (R Z5797 u107 107) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z7449 u28 28) u92 92) u108 108),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1715,(R u62 Z3191 62),(R (R Z5165 u84 84) u112 112)⟩,⟨(R u12 Z503 12),(R (R Z1971 u110 110) u118 118),Z3689,(R (R (R Z5301 u22 22) u86 86) u124 124)⟩,⟨Z774,(R (R Z2344 u110 110) u125 125),(R (R (R Z4226 u22 22) u86 86) u112 112),Z5484⟩,⟨(R u56 Z1191 56),Z2744,(R Z4966 u96 96),(R Z5858 u124 124)⟩⟩,⟨⟨⟨(R Z296 u86 86),(R (R Z7592 u28 28) u92 92),(R Z296 u86 86),(R Z296 u86 86)⟩,Z1787,Z3373,(R (R Z5211 u22 22) u86 86)⟩,⟨(R (R u12 Z571 12) u28 28),Z2030,Z3775,(R (R Z5354 u90 90) u107 107)⟩,⟨(R u65 Z849 65),Z2472,(R (R Z4308 u90 90) u124 124),(R Z5600 u96 96)⟩,⟨Z1296,Z2863,Z5006,(R (R Z6783 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6819 u28 28) u92 92),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1358,(R u56 Z2888 56),(R Z5024 u107 107)⟩,⟨⟨(R u71 Z320 71),(R (R Z7689 u28 28) u92 92),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1816 u107 107),Z3385,(R (R Z5218 u22 22) u86 86)⟩,⟨Z628,Z2057,Z3789,(R Z5365 u90 90)⟩,⟨Z859,(R u57 Z2509 57),Z4374,(R Z5627 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6972 u28 28) u92 92),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1495 u94 94) u125 125),(R u121 Z2956 121),(R (R (R Z5065 u22 22) u84 84) u86 86)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z7750 u28 28) u92 92) u108 108),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1850,Z3524,(R (R Z5247 u22 22) u86 86)⟩,⟨(R Z678 u30 30),(R (R (R u106 Z2187 106) u110 110) u122 122),Z3861,(R (R Z5406 u90 90) u124 124)⟩,⟨(R Z967 u84 84),(R Z2582 u52 52),(R (R (R Z4904 u22 22) u84 84) u86 86),Z5727⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z7254 u28 28) u92 92),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u1 Z1663 1),(R u127 (R u121 Z3057 121) 127),(R Z5104 u84 84)⟩,⟨(R u65 Z422 65),Z1921,Z3633,(R (R (R (R Z5283 u22 22) u86 86) u107 107) u124 124)⟩,⟨(R u71 Z739 71),(R u12 Z2262 12),Z4107,Z5456⟩,⟨(R u7 Z1139 7),Z2647,(R (R Z4933 u22 22) u86 86),(R (R Z5809 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7506,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u106 Z1746 106),(R u127 Z3256 127),(R (R (R Z5196 u22 22) u86 86) u90 90)⟩,⟨(R u12 Z547 12),(R u7 Z1986 7),Z3719,(R Z5316 u90 90)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R u62 Z2358 62),(R (R Z4235 u22 22) u86 86),(R Z5501 u124 124)⟩,⟨Z1235,(R (R Z2769 u118 118) u125 125),(R Z4979 u96 96),Z6383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6834,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1379,(R (R u56 (R Z2904 u52 52) 56) u64 64),Z5032⟩,⟨⟨(R u71 Z326 71),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1820,Z3433,(R (R Z5227 u22 22) u86 86)⟩,⟨Z644,(R (R Z2082 u112 112) u120 120),Z3806,(R (R (R Z5383 u90 90) u107 107) u112 112)⟩,⟨(R Z887 u22 22),(R u57 Z2524 57),(R (R Z4462 u96 96) u124 124),Z5655⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7072 u28 28) u92 92),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1499 u125 125),(R u121 Z2963 121),(R (R (R Z5069 u22 22) u84 84) u86 86)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1863,Z3569,(R (R Z5254 u22 22) u86 86)⟩,⟨(R (R Z701 u94 94) u110 110),Z2207,Z3866,(R Z5424 u112 112)⟩,⟨Z976,Z2602,(R (R Z4912 u84 84) u107 107),(R Z5733 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z7333 u28 28) u92 92),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z1692 65),(R (R Z3094 u28 28) u64 64),(R (R Z5139 u84 84) u107 107)⟩,⟨Z440,Z1925,Z3645,(R (R Z5288 u22 22) u86 86)⟩,⟨(R u71 Z746 71),Z2318,(R (R Z4199 u22 22) u86 86),(R Z5473 u107 107)⟩,⟨(R u71 Z1165 71),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z4945 u90 90) u112 112),(R Z5819 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z7568 u28 28) u92 92),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u106 Z1753 106),Z3333,(R (R (R (R Z5201 u22 22) u86 86) u90 90) u112 112)⟩,⟨(R u12 Z553 12),(R u71 Z2010 71),Z3756,(R Z5332 u90 90)⟩,⟨(R u1 Z814 1),Z2401,(R (R (R Z4248 u22 22) u86 86) u124 124),(R Z5525 u112 112)⟩,⟨(R u57 Z1245 57),(R u62 Z2780 62),(R Z4986 u96 96),Z6633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6843 u28 28) u92 92),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1390 u92 92),(R u57 Z2941 57),(R Z5038 u112 112)⟩,⟨⟨(R u71 Z331 71),Z7713,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1827,Z3446,(R (R (R Z5233 u22 22) u86 86) u124 124)⟩,⟨Z651,(R u121 (R u106 Z2115 106) 121),Z3830,(R (R Z5390 u90 90) u112 112)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R u121 Z2542 121),Z4531,(R (R Z5678 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7118 u28 28) u92 92),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u127 Z1592 127),(R u62 (R u57 Z2972 57) 62),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1894,Z3591,(R (R (R Z5261 u22 22) u86 86) u112 112)⟩,⟨(R u7 Z707 7),Z2248,Z3875,(R Z5432 u96 96)⟩,⟨(R Z1046 u22 22),(R (R Z2611 u118 118) u122 122),(R (R Z4922 u22 22) u86 86),(R Z5792 u107 107)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z7424 u28 28) u92 92),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u65 Z1703 65),(R u62 (R u57 Z3131 57) 62),(R (R Z5159 u84 84) u107 107)⟩,⟨(R u106 Z473 106),Z1945,Z3674,(R (R (R Z5294 u22 22) u86 86) u112 112)⟩,⟨Z758,Z2334,(R (R (R Z4218 u22 22) u86 86) u107 107),(R Z5477 u107 107)⟩,⟨(R u71 Z1172 71),Z2740,Z4958,(R (R Z5841 u112 112) u124 124)⟩⟩,⟨⟨⟨Z288,(R (R Z7589 u28 28) u92 92),Z288,Z288⟩,(R u106 Z1758 106),Z3351,(R (R (R (R Z5206 u22 22) u86 86) u90 90) u124 124)⟩,⟨(R u12 Z561 12),(R u71 Z2018 71),Z3762,(R (R Z5346 u90 90) u96 96)⟩,⟨(R u65 Z843 65),(R u127 Z2443 127),(R Z4290 u90 90),Z5562⟩,⟨(R u121 Z1277 121),Z2825,(R Z5003 u107 107),(R (R Z6754 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6920,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1469 u30 30),(R u57 Z2946 57),(R (R (R Z5059 u22 22) u84 84) u86 86)⟩,⟨⟨(R u7 Z335 7),(R (R Z7743 u28 28) u92 92),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1836,Z3491,(R (R (R Z5239 u22 22) u86 86) u96 96)⟩,⟨Z656,(R u121 Z2128 121),Z3854,(R (R Z5398 u90 90) u112 112)⟩,⟨Z958,(R u121 Z2551 121),(R Z4659 u112 112),(R Z5717 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7198 u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1614,(R u57 Z3032 57),(R (R Z5082 u84 84) u90 90)⟩,⟨(R u1 Z398 1),Z1905,Z3616,(R (R (R Z5277 u22 22) u86 86) u107 107)⟩,⟨(R u7 Z722 7),(R u12 Z2252 12),Z3879,Z5443⟩,⟨(R Z1072 u86 86),(R Z2635 u52 52),(R (R Z4929 u22 22) u86 86),(R (R Z5798 u107 107) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z7451 u28 28) u52 52) u92 92),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R Z1734 u42 42),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z5176 u84 84) u112 112) u124 124)⟩,⟨(R (R Z541 u76 76) u107 107),(R (R Z1975 u110 110) u118 118),Z3690,(R (R (R Z5305 u22 22) u86 86) u124 124)⟩,⟨(R u12 Z777 12),(R (R Z2345 u110 110) u125 125),(R (R (R Z4227 u22 22) u86 86) u112 112),(R Z5486 u124 124)⟩,⟨(R u56 Z1200 56),Z2761,Z4968,Z6213⟩⟩,⟨⟨⟨(R Z298 u86 86),(R (R (R Z7593 u28 28) u92 92) u108 108),(R Z298 u86 86),(R Z298 u86 86)⟩,Z1788,Z3375,(R (R (R Z5213 u22 22) u86 86) u107 107)⟩,⟨(R (R u12 Z572 12) u28 28),(R u56 Z2042 56),Z3776,(R Z5355 u90 90)⟩,⟨(R u65 Z851 65),(R Z2475 u64 64),(R Z4318 u96 96),(R (R Z5601 u96 96) u112 112)⟩,⟨(R (R Z1310 u28 28) u30 30),Z2864,Z5007,(R Z6789 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6829 u28 28) u92 92),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1363 u28 28),(R u56 Z2894 56),(R Z5029 u112 112)⟩,⟨⟨(R u71 Z321 71),(R (R Z7690 u28 28) u92 92),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1817 u107 107),Z3386,(R (R (R Z5220 u22 22) u86 86) u124 124)⟩,⟨Z631,Z2069,Z3801,(R (R Z5366 u90 90) u112 112)⟩,⟨Z864,(R u57 Z2512 57),Z4378,(R Z5628 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6982 u28 28) u92 92),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z2957 121),(R (R (R (R Z5066 u22 22) u84 84) u86 86) u112 112)⟩,⟨⟨(R u7 Z343 7),(R (R Z7751 u28 28) u92 92),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1854,Z3564,(R (R (R Z5249 u22 22) u86 86) u107 107)⟩,⟨Z680,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z3862,(R (R Z5413 u90 90) u124 124)⟩,⟨(R Z968 u84 84),(R Z2584 u52 52),(R (R Z4905 u84 84) u90 90),Z5728⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u1 Z1666 1),(R u121 Z3059 121),(R (R Z5106 u84 84) u107 107)⟩,⟨(R u65 Z424 65),Z1922,Z3635,(R (R (R Z5285 u22 22) u86 86) u112 112)⟩,⟨(R u71 Z740 71),Z2295,(R (R Z4139 u84 84) u96 96),(R Z5457 u112 112)⟩,⟨(R u7 Z1141 7),Z2661,(R (R (R Z4935 u22 22) u86 86) u124 124),(R (R Z5812 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7512 u28 28) u92 92),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u106 Z1749 106),(R u127 (R Z3263 u125 125) 127),(R (R (R Z5197 u22 22) u86 86) u90 90)⟩,⟨(R u12 Z548 12),(R u7 Z1990 7),Z3733,(R (R Z5318 u90 90) u107 107)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R u62 Z2362 62),(R (R Z4239 u22 22) u86 86),(R Z5504 u124 124)⟩,⟨(R u57 Z1239 57),(R (R Z2770 u118 118) u125 125),(R Z4980 u96 96),(R (R Z6551 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6835 u108 108),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1386,(R u57 Z2933 57),(R Z5034 u124 124)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1822,Z3437,(R (R (R Z5228 u22 22) u86 86) u112 112)⟩,⟨Z646,Z2083,Z3823,(R (R Z5384 u90 90) u107 107)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R u121 Z2535 121),(R Z4478 u107 107),(R Z5656 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7097 u28 28) u92 92),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1553,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R (R Z5071 u22 22) u84 84) u86 86) u124 124)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z7761 u28 28) u52 52) u92 92),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1871,Z3570,(R (R (R Z5256 u22 22) u86 86) u124 124)⟩,⟨(R (R Z702 u94 94) u110 110),Z2210,Z3868,Z5425⟩,⟨Z982,(R (R Z2607 u118 118) u122 122),(R Z4913 u84 84),(R Z5734 u112 112)⟩⟩,⟨⟨⟨Z141,Z7337,Z141,Z141⟩,(R u65 Z1698 65),(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z5140 u84 84)⟩,⟨(R u12 Z443 12),Z1926,Z3656,(R (R (R Z5290 u22 22) u86 86) u124 124)⟩,⟨(R u71 Z748 71),Z2320,(R (R (R Z4203 u22 22) u86 86) u96 96),(R (R Z5474 u107 107) u112 112)⟩,⟨(R u71 Z1167 71),(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z4946 u90 90),(R (R Z5821 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z7578 u28 28) u92 92),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u106 Z1755 106),Z3335,(R (R (R Z5202 u22 22) u86 86) u90 90)⟩,⟨(R u12 Z555 12),(R u71 Z2012 71),Z3757,(R (R Z5333 u90 90) u112 112)⟩,⟨(R u1 Z817 1),Z2402,(R Z4258 u90 90),Z5534⟩,⟨(R u57 Z1248 57),(R u62 (R u56 Z2783 56) 62),(R Z4987 u96 96),(R Z6673 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1391 u92 92),(R u57 Z2942 57),(R Z5045 u124 124)⟩,⟨⟨(R u71 Z332 71),(R (R Z7735 u28 28) u92 92),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1829,Z3447,(R (R (R Z5235 u22 22) u86 86) u96 96)⟩,⟨Z652,(R u121 (R u106 Z2117 106) 121),Z3832,(R Z5393 u90 90)⟩,⟨Z917,(R u121 Z2544 121),(R Z4546 u124 124),(R Z5689 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7133 u28 28) u92 92) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u127 Z1595 127),(R u57 Z3020 57),(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨(R u71 Z368 71),Z1900,Z3611,(R (R Z5262 u22 22) u86 86)⟩,⟨(R u7 Z714 7),(R u12 Z2249 12),Z3876,(R (R Z5434 u96 96) u107 107)⟩,⟨Z1064,(R (R Z2612 u118 118) u122 122),(R (R (R Z4924 u22 22) u86 86) u96 96),(R (R Z5794 u107 107) u124 124)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z7434 u28 28) u92 92),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u65 Z1704 65),(R u62 Z3181 62),(R (R Z5160 u84 84) u107 107)⟩,⟨(R u106 Z484 106),Z1949,Z3675,(R (R (R (R Z5296 u22 22) u86 86) u112 112) u124 124)⟩,⟨(R u12 Z770 12),Z2336,(R (R (R Z4219 u22 22) u86 86) u107 107),(R (R Z5479 u107 107) u124 124)⟩,⟨(R u71 Z1174 71),Z2741,(R Z4959 u112 112),(R (R Z5845 u112 112) u124 124)⟩⟩,⟨⟨⟨Z291,(R (R Z7590 u28 28) u92 92),Z291,Z291⟩,Z1761,Z3353,(R (R (R Z5209 u22 22) u86 86) u96 96)⟩,⟨(R u12 Z564 12),(R u71 Z2019 71),Z3763,(R (R (R Z5350 u90 90) u96 96) u124 124)⟩,⟨(R u65 Z845 65),(R (R Z2449 u107 107) u112 112),(R Z4291 u90 90),(R Z5566 u112 112)⟩,⟨(R u121 Z1279 121),(R u56 Z2826 56),Z5004,(R Z6760 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6922 u28 28) u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1470 u30 30),(R u57 Z2947 57),(R (R (R (R Z5060 u22 22) u84 84) u86 86) u96 96)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z7744 u28 28) u92 92) u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1844 u52 52),Z3500,(R (R (R Z5241 u22 22) u86 86) u96 96)⟩,⟨Z663,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z3858,(R (R Z5399 u90 90) u112 112)⟩,⟨Z961,Z2560,Z4679,(R Z5719 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z7217 u28 28) u92 92),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3033 57),(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨(R u65 Z415 65),Z1914,Z3619,(R (R (R (R Z5278 u22 22) u86 86) u107 107) u112 112)⟩,⟨(R u7 Z723 7),Z2259,Z3881,(R Z5445 u107 107)⟩,⟨Z1075,Z2644,(R (R (R Z4930 u22 22) u86 86) u112 112),(R (R (R Z5800 u107 107) u112 112) u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z7491 u28 28) u92 92),Z194,Z194⟩,Z1735,(R u128 (R u127 Z3246 127) 128),(R (R (R Z5193 u22 22) u86 86) u90 90)⟩,⟨(R (R Z543 u76 76) u107 107),(R (R Z1976 u110 110) u118 118),Z3691,(R (R (R Z5308 u22 22) u86 86) u124 124)⟩,⟨Z782,(R (R Z2346 u110 110) u125 125),(R (R (R Z4228 u22 22) u86 86) u112 112),(R Z5488 u112 112)⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),Z2764,Z4971,(R Z6219 u108 108)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z7594 u28 28) u92 92),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1813 u107 107),Z3380,(R (R Z5214 u22 22) u86 86)⟩,⟨Z599,(R u56 Z2044 56),Z3778,(R (R Z5356 u90 90) u112 112)⟩,⟨(R u65 Z853 65),(R Z2477 u64 64),Z4346,(R Z5602 u96 96)⟩,⟨(R (R Z1311 u28 28) u30 30),(R u127 Z2865 127),Z5008,(R Z6802 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14066 ok14066)
