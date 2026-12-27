import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s42857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359083) (lf 936857581124190278) (lf 57349)) (node (lf 12013887651) (lf 119852807651368) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614601) (lf 1103503963624030216) (lf 114912455614601) (lf 114912455614601)) (node (lf 129207851638955) (lf 101164465717260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 110511187370117) (lf 119856096297000) (lf 110511187370117) (lf 110511187370117)) (node (lf 24741897609229) (lf 1035922479140831276) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085524113) (lf 1103475378200330276) (lf 123709085524113) (lf 123709085524113)) (node (lf 1108019663920054450) (lf 909828289865531414) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14027202705) (lf 136348770959424) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703204) (lf 1117018059967332404) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558297154224209946) (lf 7305541231908302716936) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178761) (lf 107762877661252) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349911) (lf 1026904284635398168) (lf 101715631349911) (lf 101715631349911)) (node (lf 13624713411) (lf 8634031099575349706824) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 7305766411889671651336) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244351) (lf 882798992432857130) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 126450682822696) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982089117834) (lf 134699570364428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941733) (lf 693635713455046676) (lf 1941733) (lf 1941733))) (node (node (lf 1155085) (lf 1026915279751708683) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 9150566939844758159404) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 1103490771497566246) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 87971265708058) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1035944471588290644) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 8043735279319965663286) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 7453160220494521352200) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 130852622024808) (lf 3293463) (lf 3293463))) (node (node (lf 14698111123) (lf 1026904284635496472) (lf 14698111123) (lf 14698111123)) (node (lf 125907571876035) (lf 8634058127770183745620) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 999873890375893000) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 999903583229689918) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1026940568519524392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495254455284219916) (lf 1103496267847827476) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 131407411994799) (lf 792714904183635988) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81605370723245044590002182) (lf 119856096297012) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 1035927976698888244) (lf 7449468967) (lf 7449468967)) (node (lf 14967005383) (lf 134702926594110) (lf 14967005383) (lf 14967005383)) (node (lf 958573) (lf 90170691616804) (lf 958573) (lf 958573))) (node (node (lf 954846693886673028) (lf 1026943869403299936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136351858475160) (lf 9150611981338590085174) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843297) (lf 87970057879560) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 855774095059959844) (lf 3195173) (lf 3195173))) (node (node (lf 10805829787) (lf 8412616101106624823320) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106405347334) (lf 8486529214475047567450) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143297191) (lf 7674512144379207122956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 114361558040656) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 1008889888475185176) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 981879282806980652) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 1103496268250480666) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 909808495569223700) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1026920779927552054) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1117002666804314164) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426865737) (lf 134703462809670) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014640521278) (lf 104465953980478) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10671546515) (lf 1117018061242564708) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 1026940568519524416) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005126304) (lf 7305676339897124077576) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3457325) (lf 101166210547750) (lf 3457325) (lf 3457325))) (node (node (lf 123156108132496) (lf 9150620972045170425880) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535120453641) (lf 1103463281693196296) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139051561) (lf 828752500785184780) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342687) (lf 891820484265033796) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548869) (lf 3506539) (lf 1071965570348154950) (lf 548869)) (node (lf 55528088969251) (lf 128649974415400) (lf 55528088969251) (lf 55528088969251)) (node (lf 936859236700815496) (lf 1103463281961631756) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1062978719843958954) (lf 891789697939456012) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 900799099506311300) (lf 125353654517800) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403915789) (lf 8412616112101741101100) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1103489671851704356) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 891795195497594902) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 1026930675263766600) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 900819985864589366) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 6124985639985762959368) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 108862389289030) (lf 3293449) (lf 3293449))) (node (node (lf 101715094446217) (lf 774702702281457688) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161600707) (lf 9150566955237920948296) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 7674728314962298044424) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 909820590197129258) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 125355869642884) (lf 981894675969933352) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478159274122) (lf 1103464382010146836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960551) (lf 891800697082265620) (lf 7449960551) (lf 7449960551))) (node (node (lf 368653) (lf 1035922481624170540) (lf 368653) (lf 368653)) (node (lf 8707709976289488486540) (lf 9150593961442522431532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 1103512761730449446) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 765696604954247194) (lf 16577781943) (lf 16577781943))) (node (node (lf 3556941843) (lf 1053958868151468043) (lf 3556941843) (lf 3556941843)) (node (lf 105015642742935) (lf 8634031089679745056822) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338139) (lf 720660611901636616) (lf 6510338139) (lf 6510338139)) (node (lf 3490073) (lf 8781397866791225835556) (lf 3490073) (lf 3490073))) (node (node (lf 156132396138508) (lf 7379517368183718068248) (lf 156132396138508) (lf 156132396138508)) (node (lf 125907571875973) (lf 8634085149367948017748) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 5534689831825006821388) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375437) (lf 936856486981271620) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630814725) (lf 83571943604235) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 1053965465221333032) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 1103512760522489876) (lf 5436465227) (lf 5436465227)) (node (lf 17248936113) (lf 936849887495585812) (lf 17248936113) (lf 17248936113))) (node (node (lf 1433745) (lf 126450682724363) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 116553870213172) (lf 12819243183) (lf 12819243183)) (node (lf 14966907031) (lf 134704134553680) (lf 14966907031) (lf 14966907031)) (node (lf 2105565) (lf 101166211137574) (lf 2105565) (lf 2105565))) (node (node (lf 30238650343447) (lf 1035951068926492768) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819341467) (lf 954873077803057216) (lf 12819341467) (lf 12819341467)) (node (lf 1585320401457315920) (lf 7305649318299359805448) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227943) (lf 909817290588504100) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 8043735262827291246616) (lf 10671579287) (lf 10671579287)) (node (lf 127007486189767) (lf 9150639022727563657306) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 8781316788803793485836) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178841) (lf 130854232637528) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122439) (lf 1053925885017407512) (lf 1122439) (lf 1122439)) (node (lf 10994736874783047434250) (lf 1053936877918650412) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714443) (lf 134701986873392) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 828747003898052630) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 1116992772475125814) (lf 3288473609) (lf 3288473609)) (node (lf 97318457409680) (lf 1035944469373550644) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287234073) (lf 134703731245130) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105569) (lf 114361558630480) (lf 2105569) (lf 2105569))) (node (node (lf 1253401) (lf 1117019159478976523) (lf 1253401) (lf 1253401)) (node (lf 11732417495893667069982) (lf 1035951066443415616) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040483) (lf 7305703361494888349704) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 891803991590617126) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 94562295316520) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 747672312786239496) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282196222757233557544) (lf 828753600296828940) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3490145) (lf 909834882774548548) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3309935) (lf 999910174930747466) (lf 286739)) (node (lf 55528357437477) (lf 1008906378532012072) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 1103473177566429196) (lf 1663051) (lf 1663051)) (node (lf 893035) (lf 909804097522712588) (lf 893035) (lf 893035))) (node (node (lf 106507) (lf 128652189450280) (lf 106507) (lf 106507)) (node (lf 11068532859376786243596) (lf 8043735273822407524396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12470404363979179180050) (lf 134701180977188) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2007253) (lf 82470352125974) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 1053952273296474184) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 1116992771199598646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 666607517547266056) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 111061412544586) (lf 3244303) (lf 3244303))) (node (node (lf 828746454143238280) (lf 8412490000317058220056) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8338874188302428700867) (lf 9150593976835685220424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678058756990325784612) (lf 7674737322161552801800) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522881) (lf 101166881767472) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1053952271081603112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5033730061) (lf 1103473178103300116) (lf 5033730061) (lf 5033730061)) (node (lf 7449927727) (lf 999887088139354132) (lf 7449927727) (lf 7449927727))) (node (node (lf 94567664820362) (lf 1116987274916986924) (lf 94567664820362) (lf 94567664820362)) (node (lf 3288719403) (lf 8634112148975479734316) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486509076) (lf 134701583630378) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496543863466164312) (lf 7674755346455666966554) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3556941829) (lf 1117009265149542484) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651925142) (lf 8486484158687564480566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153249393756454942) (lf 738678308946083848) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 765702103586127908) (lf 3293467) (lf 3293467))) (node (node (lf 19059081228) (lf 9150404799263056248856) (lf 19059081228) (lf 19059081228)) (node (lf 1026930679425286276) (lf 9150611997831264501844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 6124985642184786214924) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490125) (lf 936857586492899398) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 83566373568519) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 1117018059967332392) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 134702523662358) (lf 5302214727) (lf 5302214727)) (node (lf 140753462198480) (lf 855765300040679444) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1695883) (lf 128652189450292) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 126450682822708) (lf 16040452267) (lf 16040452267)) (node (lf 122059885166742) (lf 134702925807678) (lf 122059885166742) (lf 122059885166742)) (node (lf 2007229) (lf 101166479573034) (lf 2007229) (lf 2007229))) (node (node (lf 10256632915856673923078) (lf 1117015860944044043) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819194011) (lf 1117002666804314176) (lf 12819194011) (lf 12819194011)) (node (lf 141302345490641) (lf 6494001586253917896712) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408169) (lf 828755801064947750) (lf 3408169) (lf 3408169))) (node (node (lf 14966579351) (lf 8634031073187070640152) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 8634112177562782056544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 101165808320524) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 7674728344649111994430) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 94567328481320) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 8043600165833586163756) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 134703329050692) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 87970997272598) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 116557561364544) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 1053962166686400564) (lf 3557187603) (lf 3557187603)) (node (lf 12691792317210304249880) (lf 134704133898320) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3252619) (lf 130854233047150) (lf 3252619) (lf 3252619))) (node (node (lf 48929945329673) (lf 1117021359777448042) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028272) (lf 1053967664244621376) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772459235) (lf 891813890416492552) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 828759099868315690) (lf 3391797) (lf 3391797))) (node (node (lf 6644097059) (lf 1026915279751708712) (lf 6644097059) (lf 6644097059)) (node (lf 48933166948361) (lf 134702523547656) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164705535475786) (lf 765688909446594572) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3424613) (lf 8781587035567761784900) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 1071971067906293840) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1116992771199516712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979639883) (lf 1103489670241091596) (lf 58829979639883) (lf 58829979639883)) (node (lf 892973) (lf 828744804740546580) (lf 892973) (lf 892973))) (node (node (lf 1155211) (lf 900814492534374444) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 8634031084182186917932) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 1103478676869480486) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 101165808435226) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 1008922873824018516) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 8412616117599299239990) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253801626) (lf 720658412878348296) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 1071971071261786192) (lf 3162391) (lf 3162391))) (node (node (lf 10404368998033136959498) (lf 900803493190074392) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042054213) (lf 8634112164368642523208) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 7674755336560062316552) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 909823888732012592) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1035944469373550632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315529741) (lf 1103486372243030036) (lf 7315529741) (lf 7315529741)) (node (lf 16040943791) (lf 738671708655091732) (lf 16040943791) (lf 16040943791))) (node (node (lf 647185) (lf 116557292929076) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 954863182198259764) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364884) (lf 1103489672657010736) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754200477940) (lf 101166076919844) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117108257235077) (lf 1035947770391609434) (lf 117108257235077) (lf 117108257235077)) (node (lf 136901614297241) (lf 8634085132875273601078) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101321375) (lf 891800696276959240) (lf 15101321375) (lf 15101321375)) (node (lf 3473693) (lf 792723701350400036) (lf 3473693) (lf 3473693))) (node (node (lf 6375596059) (lf 1053925882802470936) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 8412724223781565628506) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 7010429357724455305228) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342673) (lf 1071965575314260038) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 900803497686532120) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 819749693805723692) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731143) (lf 134700913082394) (lf 7449731143) (lf 7449731143)) (node (lf 140753461969072) (lf 8781532965983954173972) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1433759) (lf 100059853537291) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1008916274136809524) (lf 1450033) (lf 1450033)) (node (lf 1108007568218308758) (lf 1103503967650562116) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1153055660864929980) (lf 101166882226224) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10268893331) (lf 1053967664244621323) (lf 10268893331) (lf 10268893331)) (node (lf 104466222497946) (lf 1035944469373550656) (lf 104466222497946) (lf 104466222497946)) (node (lf 141302345375905) (lf 8191102041038283653128) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195179) (lf 882806693175001126) (lf 3195179) (lf 3195179))) (node (node (lf 123705863905425) (lf 8486511163792654336024) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259987013) (lf 9150621013826612281444) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 87970326183948) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162463) (lf 909831585313407038) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79791760605864921497911300) (lf 109960223064104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 9150404810258172526636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573321) (lf 134705073881182) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 828753600967917590) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 125351036977163) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 1053965465221333044) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 5534653800828964536328) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 999903581619077182) (lf 3326211) (lf 3326211))) (node (node (lf 88520954929301) (lf 900803493189976088) (lf 88520954929301) (lf 88520954929301)) (node (lf 4765294659) (lf 1117021358502264896) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 999900281473581064) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 891813892698193962) (lf 3522869) (lf 3522869))) (node (node (lf 15235063971) (lf 100059182432296) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 1103490769484300296) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407546245323) (lf 882806691430170636) (lf 131407546245323) (lf 131407546245323)) (node (lf 3359079) (lf 1071964470836527172) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 90117) (lf 3391851) (lf 999907975236354118) (lf 90117)) (node (lf 15235113123) (lf 123151745187880) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 134699302060040) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469458690250) (lf 101164465848332) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 110511187435657) (lf 123154362794024) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 1116987273641459756) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399313) (lf 1103478676735262756) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 101165136805910) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252833928) (lf 954873081494143048) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1387172460461703188) (lf 1053968763756265524) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558295504352788506) (lf 7453115184498247565320) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 999906880153960516) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 1035911484024356888) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161584323) (lf 9150539933640156676168) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 855758701897170952) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 891806190613872682) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 128649974513704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053955576127045770) (lf 1103503963892465676) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941677) (lf 765699907515662356) (lf 1941677) (lf 1941677))) (node (node (lf 1140957189) (lf 1026915282369413164) (lf 1140957189) (lf 1140957189)) (node (lf 6936768500368374268044) (lf 8412724198492798189612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 1103496269055787046) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 999887088542007322) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 1035944469373550603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 8265096208204882935862) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305045) (lf 7674521149379438624776) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 6494001601647080685604) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 1035911484024455192) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 9150566961834990714964) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820014244) (lf 74773770731528) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162443) (lf 104465953521726) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 1117012562409111592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495254454881517580) (lf 134700107235348) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1076488969238724782) (lf 792714905257377812) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187979) (lf 123154362794036) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 1053942375476805684) (lf 7449600047) (lf 7449600047)) (node (lf 14967005335) (lf 134703329247300) (lf 14967005335) (lf 14967005335)) (node (lf 25502318700) (lf 999889287967916068) (lf 25502318700) (lf 25502318700))) (node (node (lf 116558232961156) (lf 1026943869671735392) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475160) (lf 8634112154473037873206) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690018385) (lf 6125057697579801018376) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 882795693897973796) (lf 3227941) (lf 3227941))) (node (node (lf 10805829783) (lf 8486403077401597247512) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106338197510) (lf 8634103167064992415834) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805189808295) (lf 666609716570521612) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473749) (lf 114361558171728) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 1008889888743620632) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 1008900880973856812) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040730831) (lf 134700509888538) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 936830092259754004) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 1035927979182309430) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681310224) (lf 981901273039798324) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48933972287513) (lf 1103512763877933126) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014103650366) (lf 107764488863812) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12282159251) (lf 1053968765702455398) (lf 12282159251) (lf 12282159251)) (node (lf 4362592311) (lf 1053962166686400576) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564843680) (lf 7453250292487068925960) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3506477) (lf 999900283486847014) (lf 3506477) (lf 3506477))) (node (node (lf 1008894837821472912) (lf 9150638986443679940632) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57730333745223) (lf 1103464381204840456) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 7453223273088327909388) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375457) (lf 8191246189211708604484) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3539307) (lf 936859779073704010) (lf 155659)) (node (lf 29140078338083) (lf 136347495333928) (lf 29140078338083) (lf 29140078338083)) (node (lf 110514207752328) (lf 87970326421516) (lf 110514207752328) (lf 110514207752328)) (node (lf 1071985919098699946) (lf 891789699013197836) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 900803497552822404) (lf 126452897726504) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11068532859376786292772) (lf 8486403088396713525292) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 1103490771363348516) (lf 6107603027) (lf 6107603027)) (node (lf 958517) (lf 891795196571336726) (lf 958517) (lf 958517))) (node (node (lf 5570207763) (lf 1035937874518523976) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 954863182198341686) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 828743704423596040) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 999907979665588294) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349897) (lf 7379472332187444281368) (lf 101715631349897) (lf 101715631349897)) (node (lf 15235342531) (lf 8412724213885960978504) (lf 15235342531) (lf 15235342531)) (node (lf 59930162274341) (lf 882780299661443080) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440961) (lf 855785096081817648) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1008916274136809512) (lf 1368103) (lf 1368103)) (node (lf 5436432453) (lf 1103466581033435156) (lf 5436432453) (lf 5436432453)) (node (lf 7449960527) (lf 909815095591780372) (lf 7449960527) (lf 7449960527))) (node (node (lf 95117487743109) (lf 1053936877918584843) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 8486529189186280128556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486623812) (lf 1103489672254357546) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023607) (lf 999900282681540634) (lf 2023607) (lf 2023607))) (node (node (lf 3556974613) (lf 1053958870366240852) (lf 3556974613) (lf 3556974613)) (node (lf 135802505322647) (lf 9150539923744552026166) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338127) (lf 6125012661583527231496) (lf 6510338127) (lf 6510338127)) (node (lf 3195163) (lf 828755800930730020) (lf 3195163) (lf 3195163))) (node (node (lf 19059130388) (lf 8043600154838469885976) (lf 19059130388) (lf 19059130388)) (node (lf 125908377182341) (lf 9150593983432754987092) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 5682263784414951669772) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391821) (lf 107764488273988) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9463472261) (lf 109960223064075) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 1117015860944044072) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 134700913049622) (lf 5436465223) (lf 5436465223)) (node (lf 16040730801) (lf 101165002588180) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695889) (lf 126453166161972) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 119852807749684) (lf 16040468655) (lf 16040468655)) (node (lf 16577716375) (lf 16443179096) (lf 16577716375) (lf 16577716375)) (node (lf 2105533) (lf 891803996422455334) (lf 2105533) (lf 2105533))) (node (node (lf 84022336846697872777953286) (lf 1053965467167572064) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685041819) (lf 1008916274136809536) (lf 12685041819) (lf 12685041819)) (node (lf 193520556769360) (lf 738665112659066888) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260711) (lf 999889283538681892) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 8265096191712208519192) (lf 12819095707) (lf 12819095707)) (node (lf 15503794375) (lf 8486529217773582450784) (lf 15503794375) (lf 15503794375)) (node (lf 1108012517094375590) (lf 675616915825278988) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277145) (lf 122058139566174) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1237127) (lf 1116976279532273688) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 1116987273641361452) (lf 11745468587) (lf 11745468587)) (node (lf 14966972615) (lf 12349341813) (lf 14966972615) (lf 14966972615)) (node (lf 13651122103079349665842) (lf 693636812966674454) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5435957257) (lf 109960223064128) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 1053958868151468084) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 1071967769841221706) (lf 66526963769369) (lf 66526963769369)) (node (lf 3187075) (lf 12349341784) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 1117019160754192486) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 1053965465221333056) (lf 12819292335) (lf 12819292335)) (node (lf 7181475939) (lf 792708308187611144) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 891803992664358950) (lf 3244337) (lf 3244337))) (node (node (lf 2885984291) (lf 900814488306286632) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 1103473177297993736) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 828755799320117260) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 909834883848290372) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3342703) (lf 999913472794493008) (lf 548883)) (node (lf 55528894308389) (lf 1026920777309929512) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107521091) (lf 1103475376589717516) (lf 6107521091) (lf 6107521091)) (node (lf 7315742765) (lf 936825695286984716) (lf 7315742765) (lf 7315742765))) (node (node (lf 221195) (lf 136347495235591) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 8265096202707324796972) (lf 97318390292645) (lf 97318390292645)) (node (lf 1745107) (lf 1103503965503078436) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 1071939182068957206) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1117002667811340360) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 7822320307239519846454) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 8191020976244990836744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 114359947427920) (lf 3260687) (lf 3260687))) (node (node (lf 828750302635278472) (lf 9150359763266782461976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1613893) (lf 8486529204579442917448) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 891787498916200456) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 891809489148756016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1117002666804314152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315480589) (lf 1103475377126588436) (lf 7315480589) (lf 7315480589)) (node (lf 13503516619794991923246) (lf 87970863185940) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 94567463469188) (lf 4295393291) (lf 94567463469188) (lf 94567463469188)) (node (lf 3288719399) (lf 9150620983040286703660) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 134701583761450) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264583272) (lf 936833391868379162) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5704687637) (lf 1008926172627337306) (lf 5704687637) (lf 5704687637)) (node (lf 9076626847213796245654) (lf 9150566945342316298294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321435) (lf 747685508200841224) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 828759099465662500) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 900803493190172696) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 8634112170965712289876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798886) (lf 6272559594774731063308) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539277) (lf 108863999901766) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10000375941) (lf 83571943833624) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 1053968763756265512) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 1103489670912180246) (lf 6375989323) (lf 6375989323)) (node (lf 140753462198448) (lf 7453367392674450538516) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1302663) (lf 136348502523956) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 128649974513716) (lf 12819226791) (lf 12819226791)) (node (lf 135254830104726) (lf 1103490773510832196) (lf 135254830104726) (lf 135254830104726)) (node (lf 1941725) (lf 891806195445710890) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856606773254) (lf 1117015862219309152) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12013887643) (lf 981901273039798336) (lf 12013887643) (lf 12013887643)) (node (lf 123710025113761) (lf 828753600028393480) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457321) (lf 828759099599880230) (lf 3457321) (lf 3457321))) (node (node (lf 14966841503) (lf 9150539907251877609496) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 9150621011627589025888) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 891800696545394700) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 882809986475393086) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40134926082057) (lf 9060122664) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772000427) (lf 8412535047308448284716) (lf 15772000427) (lf 15772000427)) (node (lf 6510223439) (lf 134703731703882) (lf 6510223439) (lf 6510223439)) (node (lf 2007219) (lf 87970997403670) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 119856096297024) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 1117012562409111604) (lf 3691405331) (lf 3691405331)) (node (lf 12691900403601361141784) (lf 16442523736) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260675) (lf 891817190561988670) (lf 3260675) (lf 3260675))) (node (node (lf 1261056275853262868) (lf 774702701744554008) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 21475369022) (lf 1117018059967332416) (lf 21475369022) (lf 21475369022)) (node (lf 15369789635) (lf 909828288926007304) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 792726998811541546) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 1035922479140667432) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 1103486371437723656) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164705535475754) (lf 828759097855049740) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3457381) (lf 999906875724726340) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 122052770775128) (lf 1138821)) (node (lf 125905692565667) (lf 109955995140136) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1103490769752735756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941739) (lf 675621314945531924) (lf 1941739) (lf 1941739))) (node (node (lf 1269899) (lf 900814492802809900) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 9150539918246993887276) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 101166210785318) (lf 1794259) (lf 1794259)) (node (lf 974951) (lf 891800697484918810) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 1008922874092453972) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 8486403093894271664182) (lf 105015777091751) (lf 105015777091751)) (node (lf 990912328639266970) (lf 6272568599774962565128) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 10738270296) (lf 3211543) (lf 3211543))) (node (node (lf 10671579283) (lf 954846689523826712) (lf 10671579283) (lf 10671579283)) (node (lf 6778691653) (lf 9150620998433449492552) (lf 6778691653) (lf 6778691653)) (node (lf 1099008066820260036) (lf 909801898499457032) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227975) (lf 891817192172601406) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 1053958868151468072) (lf 127005875298467) (lf 127005875298467)) (node (lf 7315431437) (lf 1103489670777962516) (lf 7315431437) (lf 7315431437)) (node (lf 16040911055) (lf 828753600833699860) (lf 16040911055) (lf 16040911055))) (node (node (lf 385055) (lf 116553870114827) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 981884780365135924) (lf 4228243499) (lf 4228243499)) (node (lf 1098995421161226388) (lf 134701986283568) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058410315284664) (lf 855774099891798052) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 83572884127876) (lf 1053962168901124186) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416630936) (lf 9150593966940080570422) (lf 12416630936) (lf 12416630936)) (node (lf 14967070927) (lf 936836692550746120) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 909828290805055524) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 1116976278525181976) (lf 4228112407) (lf 4228112407)) (node (lf 12027628456416746422278) (lf 8486511200076538052698) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 127008828350631) (lf 7231790286609372577804) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342675) (lf 936859785516154954) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221666949) (lf 954846692946640920) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 94562295382060) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 1103472078994309146) (lf 7449862223) (lf 7449862223)) (node (lf 140753327751344) (lf 891794095985967124) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1695903) (lf 900819990092513334) (lf 1695903) (lf 1695903)) (node (lf 35737416622121) (lf 1026930672914726964) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287332425) (lf 134703328591940) (lf 53332287332425) (lf 53332287332425)) (node (lf 7449862207) (lf 891809493980594224) (lf 7449862207) (lf 7449862207))) (node (node (lf 100615985504407) (lf 1053967666459263076) (lf 100615985504407) (lf 100615985504407)) (node (lf 103366039781530) (lf 1053958868151468096) (lf 103366039781530) (lf 103366039781530)) (node (lf 1153045214564942032) (lf 747672311913824264) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244331) (lf 891813892429758502) (lf 3244331) (lf 3244331))) (node (node (lf 88521290481808) (lf 9150593950447406153752) (lf 88521290481808) (lf 88521290481808)) (node (lf 40136939708425) (lf 9150639028225121796196) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273269289) (lf 999887087602483212) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244383) (lf 936853182003937342) (lf 3244383) (lf 3244383)))) (node (node (node (lf 79791760605869319544422404) (lf 109960491499560) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 954857684640202796) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 16442982504) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 828755799991205910) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 125353654517824) (lf 14026940553) (lf 14026940553)) (node (lf 1466531) (lf 1117015860944044084) (lf 1466531) (lf 1466531)) (node (lf 50033349713947) (lf 720652915320127496) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 104464342908990) (lf 3449251) (lf 3449251))) (node (node (lf 84122774184073) (lf 954846689523728408) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033730115) (lf 8265096218100487585864) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 101164197412872) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 101166478983210) (lf 3359031) (lf 3359031))) (node (node (lf 11476983971) (lf 4295393320) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 1103492968507588616) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411962059) (lf 891813890684928012) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457383) (lf 909835982286176326) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 108858631192646) (lf 155653)) (node (lf 8338730055520019054755) (lf 125351036878888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362699792580) (lf 1103512759717183496) (lf 114362699792580) (lf 114362699792580)) (node (lf 1071986469458690218) (lf 882782498684698636) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 684626317392527492) (lf 123154631229480) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416805) (lf 7822320301741961707564) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206673) (lf 134702523777060) (lf 15101206673) (lf 15101206673)) (node (lf 991349) (lf 999900282413105174) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 981894679258415176) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 1117019159478976564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610379350227) (lf 630578721601978376) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227913) (lf 107762877792324) (lf 3227913) (lf 3227913))) (node (node (lf 88520954912905) (lf 1053925882802274328) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235326147) (lf 8412697192288196706376) (lf 15235326147) (lf 15235326147)) (node (lf 59930430971973) (lf 7305793433487435923464) (lf 59930430971973) (lf 59930430971973)) (node (lf 3350935) (lf 891806191687614506) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 136347495432232) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173398212746) (lf 134699570495500) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15906676909) (lf 101165808386068) (lf 15906676909) (lf 15906676909))) (node (node (lf 139277) (lf 1035922479140667399) (lf 139277) (lf 139277)) (node (lf 8707709976289488486564) (lf 8486511174787770613804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 134701315194918) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 87971265839130) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 1035944471856726100) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 8412670160794827784246) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160135155924) (lf 675614716802023432) (lf 123160135155924) (lf 123160135155924)) (node (lf 3408153) (lf 828753601907441700) (lf 3408153) (lf 3408153))) (node (node (lf 1812111373) (lf 1053925882802372632) (lf 1812111373) (lf 1812111373)) (node (lf 125908377215173) (lf 8412724220483030745172) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1071931485487562760) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 891820490707484740) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652230) (lf 1026943867054456872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495254455284170764) (lf 1103503964429336596) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16040960177) (lf 882806691967041556) (lf 16040960177) (lf 16040960177))) (node (node (lf 1187975) (lf 125351036878859) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1116992771199516724) (lf 11879702699) (lf 11879702699)) (node (lf 14161600663) (lf 134703463465030) (lf 14161600663) (lf 14161600663)) (node (lf 2105589) (lf 90170691747876) (lf 2105589) (lf 2105589))) (node (node (lf 116558434312324) (lf 1035951068658057312) (lf 116558434312324) (lf 116558434312324)) (node (lf 16644513944) (lf 9150620988537844842550) (lf 16644513944) (lf 16644513944)) (node (lf 193520556818520) (lf 6493992579054663139336) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162407) (lf 891802892078989348) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 8633977029991542095896) (lf 12819112095) (lf 12819112095)) (node (lf 13490512067) (lf 9150612001129799385178) (lf 13490512067) (lf 13490512067)) (node (lf 1108016365720846534) (lf 8191020978444014092300) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490133) (lf 122058139484248) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 1026904286984699928) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1026915279751774252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 134701181567012) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 936830093333495828) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 1053942377691824182) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 1008922871206674484) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 1103496271471706186) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105593) (lf 108864000491590) (lf 2105593) (lf 2105593))) (node (node (lf 12282224791) (lf 1053968763756265483) (lf 12282224791) (lf 12282224791)) (node (lf 4362592303) (lf 1117012562409111616) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214430625952) (lf 8191120055436793167880) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3522861) (lf 101166210678822) (lf 3522861) (lf 3522861))) (node (node (lf 123156108083344) (lf 94561490010152) (lf 123156108083344) (lf 123156108083344)) (node (lf 48933166964745) (lf 134700912934920) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282128667113555558440) (lf 738667310608580620) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408225) (lf 891820485338775620) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286731) (lf 3162479) (lf 936859780147445834) (lf 286731)) (node (lf 55528894275619) (lf 900819985864507432) (lf 55528894275619) (lf 55528894275619)) (node (lf 114362699792520) (lf 134700912967692) (lf 114362699792520) (lf 114362699792520)) (node (lf 1941613) (lf 7674755338759085572108) (lf 1941613) (lf 1941613))) (node (node (lf 900803498022609030) (lf 126450682626059) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11068532859376786292748) (lf 8633977040986658373676) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5704933443) (lf 1103492970386636836) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 909809594007109654) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 1035937872303685643) (lf 1812127763) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 981884780365217846) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245066955) (lf 7305577260705321746440) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 108862389420102) (lf 3162383) (lf 3162383))) (node (node (lf 720660063086346376) (lf 7822194189957278826520) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161633475) (lf 8486511190180933402696) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 882780300735184904) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473729) (lf 891813893100847152) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 1026930672914726952) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436432397) (lf 134700913033236) (lf 5436432397) (lf 5436432397)) (node (lf 7449960495) (lf 936836693356052500) (lf 7449960495) (lf 7449960495))) (node (node (lf 774698310208405636) (lf 1053936880133685292) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 8634103141776224976940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308436063486623764) (lf 1103492970789290026) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039929) (lf 101165405372442) (lf 2039929) (lf 2039929))) (node (node (lf 5704458261) (lf 1117009264881107028) (lf 5704458261) (lf 5704458261)) (node (lf 7010591510958326464662) (lf 8265123229802647207990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338079) (lf 6272586614173472079880) (lf 6510338079) (lf 6510338079)) (node (lf 3244315) (lf 7453250307880231714852) (lf 3244315) (lf 3244315))) (node (node (lf 19059130380) (lf 8412535036313332006936) (lf 19059130380) (lf 19059130380)) (node (lf 1026937276696404162) (lf 8486529211176512684116) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731273252903) (lf 720657313635139596) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440973) (lf 107764488405060) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000343173) (lf 83571943735320) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 1035953265466703912) (lf 57727112241189) (lf 57727112241189)) (node (lf 6376005711) (lf 1103472078725873686) (lf 6376005711) (lf 6376005711)) (node (lf 15906513073) (lf 101165002719252) (lf 15906513073) (lf 15906513073))) (node (node (lf 1302667) (lf 128651921014836) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 123151745286196) (lf 11745452199) (lf 11745452199)) (node (lf 16577519767) (lf 16443179112) (lf 16577519767) (lf 16577519767)) (node (lf 2007277) (lf 91270203244582) (lf 2007277) (lf 2007277))) (node (node (lf 10256524826167014998022) (lf 1053965467436007520) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12684976283) (lf 1026930672914726976) (lf 12684976283) (lf 12684976283)) (node (lf 123710025212113) (lf 8781388844198808289288) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309863) (lf 1071946878650351652) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 8412670144302153367576) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 8634103170363527299168) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720617126) (lf 675616916899020812) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342681) (lf 130854232637544) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1368199) (lf 1116976279800709144) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 7379517379178834346028) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 16443179168) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 101165808402454) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 109955995140107) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 1117009263874179124) (lf 3691421747) (lf 3691421747)) (node (lf 66526426767385) (lf 1103512764146368586) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195139) (lf 122058140024926) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346069) (lf 1117021359509012586) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819292319) (lf 1117015860944044096) (lf 12819292319) (lf 12819292319)) (node (lf 7181492323) (lf 855785093397463048) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 91266445148198) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 954857684640038952) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 1103475376321282056) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930564976683) (lf 7453250294686092181516) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375461) (lf 936856480538820676) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 114356189331536) (lf 548899)) (node (lf 55528894341157) (lf 1035927976698888232) (lf 55528894341157) (lf 55528894341157)) (node (lf 7181262915) (lf 134702523580428) (lf 7181262915) (lf 7181262915)) (node (lf 893029) (lf 76972793987084) (lf 893029) (lf 893029))) (node (node (lf 352267) (lf 136348770959400) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 8412670155297269645356) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 134701181108260) (lf 14698586323) (lf 14698586323)) (node (lf 991351) (lf 999881587628425238) (lf 991351) (lf 991351))) (node (node (lf 12013707411) (lf 1117002668079775816) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 8043681236124437119030) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999920078253867210) (lf 666607518621007880) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 999913477223727184) (lf 3293455) (lf 3293455))) (node (node (lf 828750302635262088) (lf 819738698689445912) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 5704851525) (lf 8634103157169387765832) (lf 5704851525) (lf 5704851525)) (node (lf 107598678076773038304034852) (lf 8191246156226359771144) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195205) (lf 891809490222497840) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 1008922871206674472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315529797) (lf 1103478675661520916) (lf 7315529797) (lf 7315529797)) (node (lf 16040943847) (lf 1071944682177413140) (lf 16040943847) (lf 16040943847))) (node (node (lf 253969) (lf 109960223064116) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 9150638997438796218412) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 101166881873968) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264583256) (lf 747687708834709540) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 83418980840614172431630340) (lf 1026940571136852058) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 8412724203990356328502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195727) (lf 101165808287752) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 7453277329477995986980) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 954846689523925016) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 9150621005030519259220) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214755541699262988326) (lf 6493920523659648335884) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178833) (lf 999907981276201030) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 83572212269080) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 1117019159478976552) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 134700241453078) (lf 7449731147) (lf 7449731147)) (node (lf 130857723101360) (lf 7674728321559367811092) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1433735) (lf 136347495333899) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 136347495432244) (lf 16040452263) (lf 16040452263)) (node (lf 135254024700054) (lf 1103496271069052996) (lf 135254024700054) (lf 135254024700054)) (node (lf 1941693) (lf 909820593955225642) (lf 1941693) (lf 1941693))) (node (node (lf 87421443301523) (lf 1035953265466703883) (lf 87421443301523) (lf 87421443301523)) (node (lf 104466222563498) (lf 1008922871206674496) (lf 104466222563498) (lf 104466222563498)) (node (lf 141302345490593) (lf 7305658325498614562824) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522857) (lf 792724800862027814) (lf 3522857) (lf 3522857))) (node (node (lf 8191210140627843104918) (lf 9150566928849641881624) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 9150639026026098540640) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 909815095054909452) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490139) (lf 891817185730150462) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79790579942186610048679940) (lf 9328558120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15772016811) (lf 8486322023603420708908) (lf 15772016811) (lf 15772016811)) (node (lf 6510223433) (lf 134704134357072) (lf 6510223433) (lf 6510223433)) (node (lf 2023651) (lf 738672808166719510) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 123154362794048) (lf 14026940557) (lf 14026940557)) (node (lf 1499315) (lf 1026943867054456884) (lf 1499315) (lf 1499315)) (node (lf 12691900407449987383320) (lf 134706147213416) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293443) (lf 936853186835775550) (lf 3293443) (lf 3293443))) (node (node (lf 1261056275853262856) (lf 83566373699608) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223028272) (lf 1053968763756265536) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 936849886690279432) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 792726999885283370) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 1053936877918584872) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 1103489669972656136) (lf 57730333810761) (lf 57730333810761)) (node (lf 13355938164705535279146) (lf 792710506137124876) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3506533) (lf 107759119564868) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 116553870213160) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314800843) (lf 1103492968776024076) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 720660612706942996) (lf 15906726117) (lf 15906726117))) (node (node (lf 1400971) (lf 954857688331354156) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 8412697176895033917484) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728707) (lf 134702523793446) (lf 1728707) (lf 1728707)) (node (lf 974903) (lf 909815095994433562) (lf 974903) (lf 974903))) (node (node (lf 14161207443) (lf 1026937272333533268) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 8633977046484216512566) (lf 105015777091735) (lf 105015777091735)) (node (lf 999919527894007962) (lf 828744803935240200) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 130852622024792) (lf 3227927) (lf 3227927))) (node (node (lf 120407194820755) (lf 981868287690702872) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926681115941660810297348) (lf 9150639012831959007304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820260004) (lf 936823495189987336) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260743) (lf 909831590682116158) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 1117009263874179112) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495254455284219972) (lf 1103490770289606676) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 16040911023) (lf 765693306419363860) (lf 16040911023) (lf 16040911023))) (node (node (lf 647199) (lf 116557561364532) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 1008906378532012084) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 134701986414640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437688) (lf 882795697656070180) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954846693886673028) (lf 1117012562409111563) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16644513974) (lf 8486529194683838267446) (lf 16644513974) (lf 16644513974)) (node (lf 14967070879) (lf 87970057748488) (lf 14967070879) (lf 14967070879)) (node (lf 3522845) (lf 101166076330020) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 7822320290746845429784) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 8634085152666482901082) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 7305577262904345001996) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375445) (lf 111063023157322) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 954846693215076376) (lf 13221798021) (lf 13221798021)) (node (lf 10920688686960707141640) (lf 900814488306352172) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14027448523) (lf 134702523695130) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 891794097059708948) (lf 958563) (lf 958563))) (node (node (lf 1695919) (lf 981884783653765174) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 1035937872303685684) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 1103512763743715396) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014640652382) (lf 96767761383472) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671562903) (lf 1117018060974129252) (lf 10671562903) (lf 10671562903)) (node (lf 104465551409306) (lf 1117009263874179136) (lf 104465551409306) (lf 104465551409306)) (node (lf 1013431976714698912) (lf 8781397851398063046664) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309867) (lf 909828290939273254) (lf 3309867) (lf 3309867))) (node (node (lf 1008894837821472912) (lf 8486529178191163850776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933703852103) (lf 9150639029324633423974) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 87970326315020) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 936853183077679166) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760605869320014209030) (lf 116557292929064) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 981879282807078956) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 134706147623022) (lf 15101206735) (lf 15101206735)) (node (lf 1859763) (lf 765694405930991638) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 128649974513675) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 1035953265466703924) (lf 1466515) (lf 1466515)) (node (lf 1558297154224275530) (lf 6124949611188743929864) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 891820489096872004) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462613) (lf 981868287690604568) (lf 101715094462613) (lf 101715094462613)) (node (lf 5033746499) (lf 8412670170690432434248) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 1071957875511640072) (lf 15772442819) (lf 15772442819)) (node (lf 3408183) (lf 999900283755282474) (lf 3408183) (lf 3408183))) (node (node (lf 12013854883) (lf 109955995041832) (lf 12013854883) (lf 12013854883)) (node (lf 114912455614661) (lf 1103496267042521096) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411962027) (lf 909828289194442764) (lf 131407411962027) (lf 131407411962027)) (node (lf 3309929) (lf 909835983359918150) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 999907975907491910) (lf 286725)) (node (lf 1351717) (lf 126450682724392) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 666609718516678668) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071986469458493610) (lf 7453376395475658784780) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7379382255801213173892) (lf 125351036780555) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 8265042159511796252716) (lf 59926672416781) (lf 59926672416781)) (node (lf 1008921229322158224) (lf 1103486373316771876) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958565) (lf 101165136936982) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 1008916277022687304) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461588500) (lf 1117021358502264884) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610379350219) (lf 720657313366704136) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 936857584882286662) (lf 3260681) (lf 3260681))) (node (node (lf 101715631349909) (lf 1116976278524985368) (lf 101715631349909) (lf 101715631349909)) (node (lf 13624729795) (lf 8486484168583169130568) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971941) (lf 7453367386077380771848) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375425) (lf 909820589123387434) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 954873077803057192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053962173196812426) (lf 1103512759985618956) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 855771900063236116) (lf 1957999) (lf 1957999))) (node (node (lf 106501) (lf 1035922479140667403) (lf 106501) (lf 106501)) (node (lf 8707655931444491223180) (lf 8634085127377715462188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972369429) (lf 134701315325990) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023655) (lf 828753601236353050) (lf 2023655) (lf 2023655))) (node (node (lf 1677893651) (lf 1053958870097805396) (lf 1677893651) (lf 1677893651)) (node (lf 100617327796375) (lf 8486457137089800208438) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 8191029983444245594120) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 747687705076613156) (lf 3424537) (lf 3424537))) (node (node (lf 156132396138508) (lf 1116976278525083672) (lf 156132396138508) (lf 156132396138508)) (node (lf 117111478853765) (lf 8486511196778003169364) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273482279) (lf 1071931485487693832) (lf 57731273482279) (lf 57731273482279)) (node (lf 3244363) (lf 909834889216999492) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1035951066443415592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 134700107366420) (lf 1695823) (lf 1695823)) (node (lf 17248936145) (lf 891813891221798932) (lf 17248936145) (lf 17248936145))) (node (node (lf 1302673) (lf 125353654517812) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 109955995140148) (lf 11879702695) (lf 11879702695)) (node (lf 16577716423) (lf 134703731900490) (lf 16577716423) (lf 16577716423)) (node (lf 2105581) (lf 1071946882005975076) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 1035951066443415563) (lf 1237015) (lf 1237015)) (node (lf 12819341483) (lf 9150639002936354357302) (lf 12819341483) (lf 12819341483)) (node (lf 193520556818512) (lf 828752500516749320) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211559) (lf 891802893152731172) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 9150485864056349065240) (lf 14966595743) (lf 14966595743)) (node (lf 13893181639) (lf 9150621008329054142554) (lf 13893181639) (lf 13893181639)) (node (lf 1108016365720846502) (lf 666609717644263436) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539285) (lf 12348883032) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 1035911486239457304) (lf 581639) (lf 581639)) (node (lf 10994736874783114616842) (lf 1035922479140732972) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14966972619) (lf 134701315784742) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 81370840498196) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 1116992772206690358) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 1026937269984591924) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769417) (lf 1103503968053215306) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018081) (lf 111063023747146) (lf 17249018081) (lf 17249018081))) (node (node (lf 6715326495144419672198) (lf 1053968765970890854) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592287) (lf 1026943867054456896) (lf 4362592287) (lf 4362592287)) (node (lf 1859683) (lf 828759097586614280) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 1071957877524906022) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 819749693805658152) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 1103472077786349576) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757367775272) (lf 738667311682322444) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3440993) (lf 7674755369545411149892) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 111057654448202) (lf 548875)) (node (lf 29140078370853) (lf 954863182198259752) (lf 29140078370853) (lf 29140078370853)) (node (lf 114362699776136) (lf 1103472078054785036) (lf 114362699776136) (lf 114362699776136)) (node (lf 7315742821) (lf 909804096448970764) (lf 7315742821) (lf 7315742821))) (node (node (lf 1138699) (lf 126453166161960) (lf 1138699) (lf 1138699)) (node (lf 11068532857727317475340) (lf 9150485875051465343020) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933395) (lf 1103496268921569316) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 936831191771381782) (lf 2007269) (lf 2007269))) (node (node (lf 3422773267) (lf 1053952273028038728) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503578662) (lf 1026920777310011446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 7674512142180183867400) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 936859783905542218) (lf 3211535) (lf 3211535))) (node (node (lf 828750302635278484) (lf 8264916047727113371672) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15235375299) (lf 8634085142770878251080) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 7453376393276635529224) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 101166881636400) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 1035937872303685672) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315480645) (lf 1103472078591655956) (lf 7315480645) (lf 7315480645)) (node (lf 7449927759) (lf 87970863054868) (lf 7449927759) (lf 7449927759))) (node (node (lf 79174300680324) (lf 1116987273641295883) (lf 79174300680324) (lf 79174300680324)) (node (lf 1433647) (lf 9150611975841031946284) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 1103496269324222506) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 66528440295513) (lf 891797395594592282) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46732801155093) (lf 1117009263874179083) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 8412697182392592056374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087583) (lf 7305604282303086018568) (lf 6376087583) (lf 6376087583)) (node (lf 3277083) (lf 765702102512386084) (lf 3277083) (lf 3277083))) (node (node (lf 156132396138508) (lf 8633895965198249279512) (lf 156132396138508) (lf 156132396138508)) (node (lf 954873085387358340) (lf 8634103163766457532500) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029808136231) (lf 6051198665889813790732) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 1071964475802632260) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 83572212170776) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 1053967664244621352) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 1103478675795738646) (lf 7449747535) (lf 7449747535)) (node (lf 17248690353) (lf 7231979442191768993812) (lf 17248690353) (lf 17248690353))) (node (node (lf 1433739) (lf 128649974415371) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 125351036977204) (lf 12819226795) (lf 12819226795)) (node (lf 135254830104774) (lf 1103489673596534846) (lf 135254830104774) (lf 135254830104774)) (node (lf 2007261) (lf 91270203375654) (lf 2007261) (lf 2007261))) (node (node (lf 10256632912558071889926) (lf 1117015861950873696) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819259563) (lf 1053952271081603136) (lf 12819259563) (lf 12819259563)) (node (lf 123710025212065) (lf 6272640657369000624136) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326247) (lf 1071946878650482724) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 8486457120597125791768) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 9150612004428334268512) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 765699906978791436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 7305793463174249873470) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 94560953106443) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 7822239236948668891180) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 134702926397502) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 891800697216483350) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 116553870213131) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 1026940568519524404) (lf 3557187619) (lf 3557187619)) (node (lf 12691900407449987481672) (lf 134704133767248) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3227907) (lf 12349341800) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346057) (lf 1117021358502264843) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015575691422) (lf 1035953265466703936) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504023779) (lf 882806691161735176) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 1071947978162110502) (lf 3375413) (lf 3375413))) (node (node (lf 3422871587) (lf 1008900880973791272) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745221) (lf 1103478674856214536) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076604459) (lf 765688908372852748) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 936856481612562500) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 1071971067906162768) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1053942375476805672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7181393995) (lf 1103486371706159116) (lf 7181393995) (lf 7181393995)) (node (lf 7315693613) (lf 720658413683654676) (lf 7315693613) (lf 7315693613))) (node (node (lf 614411) (lf 94562295316491) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 8486457131592242069548) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1103512761596231716) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 765699907918315546) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 981901276328181844) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 8265042165009354391606) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867162) (lf 5682272789415183171592) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 114359947558992) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 83567179104280) (lf 1269787) (lf 1269787)) (node (lf 6778593349) (lf 9150611991234194735176) (lf 6778593349) (lf 6778593349)) (node (lf 125909316706469) (lf 891787499989942280) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 909823887658270768) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 1026937269984591912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436383245) (lf 134702523645972) (lf 5436383245) (lf 5436383245)) (node (lf 16040943823) (lf 828752501322055700) (lf 16040943823) (lf 16040943823))) (node (node (lf 385041) (lf 109960491499572) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 900819985864507444) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364932) (lf 1103486374122078256) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693419988130267224) (lf 792723705108496420) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 117108257235091) (lf 1035947767908483083) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 8486511180285328752694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321423) (lf 882793497022201864) (lf 15101321423) (lf 15101321423)) (node (lf 3440925) (lf 792723700276658212) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 1026904284635594776) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276696404100) (lf 9150639019429028773972) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407143526599) (lf 828743704692031500) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244369) (lf 108864000032838) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 900803497418096664) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 1117021358502264872) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989319) (lf 134700241584150) (lf 6375989319) (lf 6375989319)) (node (lf 1153052362329948336) (lf 882786896731209748) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1695879) (lf 136348770959412) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 954873077803057204) (lf 16040583343) (lf 16040583343)) (node (lf 135254830006422) (lf 134703328460868) (lf 135254830006422) (lf 135254830006422)) (node (lf 1810621) (lf 93469226500138) (lf 1810621) (lf 1810621))) (node (node (lf 100615582834835) (lf 1035953267949748324) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466222563482) (lf 1026937269984591936) (lf 104466222563482) (lf 104466222563482)) (node (lf 123709890896033) (lf 7453232278088559411208) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162411) (lf 855785095410728998) (lf 3162411) (lf 3162411))) (node (node (lf 123705863954585) (lf 8412724187497681911832) (lf 123705863954585) (lf 123705863954585)) (node (lf 48933166964805) (lf 8634112179761805312100) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 936836692819181580) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539291) (lf 891817186803892286) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760533807327459983364) (lf 100059182333963) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15771984035) (lf 8633895976193365557292) (lf 15771984035) (lf 15771984035)) (node (lf 12396644407632502259728) (lf 16442982488) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 738672809240461334) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 123151745286155) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 1035951066443415604) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 5460866824533992112136) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 104464342777918) (lf 3318163) (lf 3318163))) (node (node (lf 1261056275853246472) (lf 819738698689347608) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 21475369008) (lf 1117019159478976576) (lf 21475369008) (lf 21475369008)) (node (lf 15772475619) (lf 101164197281800) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 882806693443436586) (lf 3506485) (lf 3506485))) (node (node (lf 12013838499) (lf 1116987273641295912) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 891787500862357512) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355929156955920744490) (lf 792710507210866700) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3539301) (lf 1071964470836396100) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 125351036977192) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 1103496267310956556) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726061) (lf 7453178241490100633620) (lf 15906726061) (lf 15906726061))) (node (node (lf 1663115) (lf 981879286095626284) (lf 1663115) (lf 1663115)) (node (lf 103915728511117) (lf 8634058105779951190060) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728659) (lf 1103489671985922086) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 936836693758705690) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1026937272601968724) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 7231799291609604079624) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 122056528953438) (lf 3277079) (lf 3277079))) (node (node (lf 14698143899) (lf 1008889885857579032) (lf 14698143899) (lf 14698143899)) (node (lf 117111478853827) (lf 8412697198885266473044) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 936823496263729160) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293511) (lf 104465953390654) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 1008926169741606952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495239061718728716) (lf 1103492969312894996) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 131407411994831) (lf 765693307493105684) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647215) (lf 119852807651339) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 1026920777309929524) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269653250196) (lf 104465953628222) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140754200461496) (lf 891802896910827556) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 116558434312338) (lf 1117012563684425818) (lf 116558434312338) (lf 116558434312338)) (node (lf 136351858475160) (lf 8634103147273783115830) (lf 136351858475160) (lf 136351858475160)) (node (lf 1008928926708908190) (lf 999887087334047752) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178789) (lf 101166076461092) (lf 3178789) (lf 3178789))) (node (node (lf 6375858207) (lf 8265042148516679974936) (lf 6375858207) (lf 6375858207)) (node (lf 12027736542807803314182) (lf 9150593986731289870426) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805726941351) (lf 7453151215494289850380) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 111063023288394) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 981868290710913048) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331929608) (lf 954857684640104492) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14027448519) (lf 1103489671180615706) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 7674755343157132083220) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 1008906381149601846) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416572945) (lf 1053952271081603124) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332287332377) (lf 134703462678598) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014640652350) (lf 96767761514544) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12282175639) (lf 1117018059967332363) (lf 12282175639) (lf 12282175639)) (node (lf 1548461) (lf 1008926169741606976) (lf 1548461) (lf 1548461)) (node (lf 1153045214564941984) (lf 828755799051681800) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391789) (lf 936849888703545382) (lf 3391789) (lf 3391789))) (node (node (lf 123156108132504) (lf 9150611964845915668504) (lf 123156108132504) (lf 123156108132504)) (node (lf 57729796874311) (lf 1103458883646619656) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738601) (lf 6272631652368769122316) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 84122371432581) (lf 116557561364520) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131661) (lf 1026915279751872556) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206729) (lf 1103473179177041956) (lf 15101206729) (lf 15101206729)) (node (lf 1728691) (lf 792716003695263766) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 136348502523968) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 1053967664244621364) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558297154224275482) (lf 828739306377019400) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3383707) (lf 936856485370658884) (lf 3383707) (lf 3383707))) (node (node (lf 88520954929289) (lf 1008889885857480728) (lf 88520954929289) (lf 88520954929289)) (node (lf 13356277955) (lf 8486457146985404858440) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 7231979435594699227144) (lf 15772442787) (lf 15772442787)) (node (lf 3424567) (lf 101166479114282) (lf 3424567) (lf 3424567))) (node (node (lf 15235080355) (lf 116553870114856) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 134699301928968) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411765419) (lf 936849886958714892) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342697) (lf 936857580050448454) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p42857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a422b85ad2315464e8c980c0a32b01841f083c0a3271c443828078a323031c06c82e8a31f17bc20d518d8e0a1eda8c5c25b07ce1bc603086f0a3131c340604229845208ca40cc835103219aa8c3c061049600fc03a51378e0a1daa885c06100820fcc03b474d80c244dc3ef874d04620044003910aa26f01843848721226d44a68948236a30b09ec174475d8fbe1d728c1c2cb0c8546060fa82a8a22b044488a47a18f0a1e828bfc055052e45f60fa821e8e1f1c3c060517b859619428bcd16906ed45de0f99124a2eb061c1a25173821a052a87bc06d21ed45c620b8bc084c70254131515f8d0a457a8b7c2dd06ed45b60e381e0a2d703cc14d82e8a21f0264079829b221d45a6411878a8deb1d7400b87df0de9459e163823ea2cb1acc8b1c6c3104220d44194753902a1d4a35ac6850916139435a50f7858e43da8b0d0ab0a89457e34a86b28fa320d43e8515d8d321acc187825106e1456e38e875aa2b30b648abc6270ca5208e41288228e2b1c54060515588fe15923dfc8350f7d454e2e89036907f210441f90e2a2a303dc0bf8084a29f118c06f514d88de14fa37bc0ef0ded452e0f9821ea22b01ac0e7831d02cd1d6606091150eb11d5e4168756a29303bc0424749903a1d22382c81d0e09450e032824f22850536031814ca25f018c8975147813e10928a2c68b0602438435947698eb21da41705081809a42028a1c03d00e943f687e82e0a07719ac361903b102d450637f86e0a2771a1437f90e2a2671d1c896c82f0eb144a689987488e8b019489d46f7813244a2375c7450e9a1bac37b87010f3e44b289fc71101811bc6060870d0e221bac37887010f3644b68968078a27b20743cd513b83da08ca89cc37d078544de03a800502951da64178768a26b027c22e80dea26344c4060471d903a1c72899c81d0e2144c6389907d029544be06087110de21c740a9476d8dee1db2896c009077944ae3148a668e3320b438c5129809602b2889c0632225449e03a90fb818243ec380512585a601b418d823e8e5f203c397512387fa0ec2883d1070e8944860da814aa23f0b4c199511d905a1d1288dc06901091cae417872a8f2f20b43cb511981821c44378879b0775445e060872b222b20bc3875113821a444606087110de21c740a6510f80aa02b2886c11102cd1c7e38f880f0e95442e0a5807522131c64883c82d0e011c5e4178716a20b1004267506f813e41ba881c6f70e9944064218803906a200a114c74d01821bdc38a42218442007c11450ff83da08c287ec0c10ece43ee416870ca1f301b416990f783e608fa045c069011543d603682d303e60902879d0270d6143c601090ef806a087a827c051209d43b634d90eb8dbe1bfe41f86ff106320c4361502b8d2a40aa874c6910d751bf60fe81ff0d011ad625687c50d6a1bf441450e782be0cca872c6970bae1ac2871c6950dc143864108771906a1dc237dc8230df61e2c1b850df85b20dc286ec0ff03c1436e2388656a19f1b0c2a390cf1065436635586b98d1a1b9435c50d7a0e200da86ac69d0dc1434e3c3877b90821dea868c7bf219f20d43f247738ee60dcc37d878aa19b20fc420876ea1970c0c839c6c320e61dca864c4710ca1431e34286b4a18b0bb4116830e9037206c33550c38e6e1f0641287c08f9f1f3c4208732a18305dc394c6fd0e5142fe02c8222a17b21043e750bb81fa0ba285cc68d0d710c4637d877f062142de1ab835905f609e285ac737216720943b950b1806200cc2c050af84060b4413c50ad859a09e2855c823104a1f9a854c68f0b361b4c25b50a78d3a0d8c18750a5803a00cc1d750a383ee07d41ad50a186ae0d6c84fc09d03ea0b3c13c509d89921304091509b80d203e40425099822a04ea82bc38720ad425e04f8465070e10a284ac1792127044409d5091a12236741ef8d928d7f1b9c35f5091a10a367c1f18d90a11f04ec0188224a11b0d7c1ad508b818e032c29f50898d461af2843c0cb01b60772842c3f507ba365a841c06f0d4e0f42840c06901ee0614043400180120014000844b07ba0eec0a6907f8f3a41f6407871ea0f702741ad5079838e14fa83bc0d101ae00da2cac6870b2a41d636187f120e7209441b507183ee07e434044d18d4e1344037846507a141be2338428a0db1a8c35c506b81ee070c0bf81daa0d3194432d82cb20cf11bc06f50658cea19ec269506381ee070c0bf81dca0c303dc034818b01091f6641687d8a0bf05e4088813ca0bb03140f2c0d303c1077e0f280c703bd416e06c81e0a0b301a407c8088a0af027c232842089af135c33b84d08ab315642ab86d88aa315442a686d8a0ab071c0ed505389a613443539050a08b027c1c09044a0a3117c03783fd06fe0f42827c06901f6100c044504d838e154c825c4610a7d4126034845f08020f42823c06901f6100c043504588ba1082821c6c306e220cc41a8788a0831a6427586b4a07f130c0c7503d882e184427e86c30f9e40ee4208830a073184420b85f4a06f1a14359858f206b20843f7c8350fdd40ce14590318d861d8440a8838a05f105c281502d8b82407223cc4790902037a815c6b320531b7c813c81f204b210441f50238242068a810c67b0cee172c2e282d5047d407e34285e309ce1ada24cc6850d321ad224bc497093200da80ec1fb059a091a358c6850d61) (q (ReplayFast.packedGroup 6 0x121a938c0fd090e19342ac526f8aa60782936c36f05ea0d6a935c2c903a64722934c1d320cd499e2bb8608a4cb0de41dd52638c6e037a930c05d075d47ee0e7806b23f5497e1848236a4bb0acc2d58632a0cf0b5c833525b8ae2182292cc61b0c11495e38087192439495618087710f120dc2929c14d24a341f4379524f88be121a926c0f5015d492e1bf83aea4930c241b75247806a0ec2922c6d50d96196a921c2330e9e1e841df52418312446a91fc75b247b06d40868334a477009c10f523980aa02ba3b4c27f0ed148de8388226a46b441c87f523388da0dfc1e8523180aa48be07880aea45b1a3419f522b809e446a847d08f0eb548a60b481daa44f0de41de522584f602b2911c61f054948860e7921f8222059a90ec1b5021a053290dc569206d486623f865aa42f0b5c153c46d01bd0a8e15386d505450a8602a80f1054202b23b4c2b10ed1485683a8592a42703d4056521186fe0eca907c61f055148361c28036a41703fc0ee5209856207ac3b4c76904c9481e36192058f220dca901c38507061a028f1c1b90fd5472e03a91bda21244828cdc2d706dd465e380871902991d0e3bd876e842f085c3a1875aa31f03dc8c5c1852313013488d513981fe121a894c74b20fa054a847c74921fd4226088817d027542163558336a0f71aac19743358e3a054a196c32d0cf20cd2836c10d02a508a6032822890830194894483d812e462a41dc2b3232d1bae03386ea89a313442694839812e463a41bc097237920d62299138905f1a34844482d813641ea412c059211d207603791ca9037112c8cd481780b2087a40ac3f7210901e6030807880eb018403a407b80c201ea03bc06100ed01f6030807c8b231a1c2c845938d0e164a118c0650461099604a82648333024c0cc43bf80ce0efa1dec06707790eee03383ba8787019c1e143c180ce0f0211ac065046908e6032823884670194119423780ca08da0a9c06302a5053e031814e82a3018c0a8414b80c6052a182c68b06090c0e3458302860f1a2c18344b18d1212c2257c689095d12b634484ac86031a2c1804269812a09a220dc09708351ace34286b28d6f1a1435b44ab8d1212aa133c09504cd1636343858c8b1f1a1c2c748138d1a41b2042c06b010920460c091e2901b209440d477f904a1dfa393c8250e4d1fc641287f0900f20d440b47ab906a1eaa3afc8350ebd1cd641a87348ddf20743774743903a1d0a3f5c82d23111e8e416880c8f2720b43d147918f261e423bcc7930ef11d963c987648eab1e4c3aa473d8f261cf23f4c7eb0fd11f563f587d48f8b1fac3e247b18fd61ec239dc7eb0e75200640a88068ff720543fd47af902a1eba3f9c8150fe519ae420866a8ff32104400478590821fe2248c7850921203e3c288128fff1e143ff47e18f0a1f823e6c7850f991ee63c287b88fbf1f7c40847fd8fbe1ff23e5c80f0f951bb641786ec8f2b20bc3ca4741905e1d02361c83d0d8520ce41d86c2902f20cc36147bb90721b0a37cc8370d8519ae40b866a89231eec24840178df2005a379c6f3002d1bbe37780168ddb1bb400b5201836e0aec1b450ff80ca43fa890c10d00c644828ffc0ef0096446a8b3c06d22cd45460349150a1d31a8c87450af813a42ba856c09d21591afe34686bea133016484c4421813e1082059c09901651676347859ca05b01b4816423f80da08fa211c09f0845109e04f8426848f01b4123424380da090a120c06d04810916036824484f3027413c44b98d2212e21e8c06f07a1059e0358166810f01a4043408d80d20232057c099015d02b604c80ac81630264058459b8d1e166a2d1c68f0b45167e347859e8b431a3c2d044bf8d2212fa25dc691097512de34884b6897b1a4425e408980d2022235ec68d0d791aee34686baa047026c81141a38136068a88ac17d222947f635086b8a0b3013c82c501d80da40728fdc2d7229d47e603581c30302059a886c1c300d605e488651f78afa00da3b0c8150ec1450e0749142a3eb1ba42ad51f38386076a8f8c06b038605fc0b34dd59baa069471551c580d6070c0bf91c4a293012c0359148a2e706dc032830b22e547be29f91ed8936146a3c1c7df0f053a067ae830b1d01473604c91cca3d7013c84d4085809a02128f4c0330769479e04d81cd2391479620084d4a3c701b40e1831f02cd478616382e8a3bf070c06f51dd806a0ed28edc1f304491f760ae84d48e270f2c26a40c181821c4c40787dd0a611d663ac8268a08f014482351d985a2190a8ebc069009e022227dc4fb207547560e191d3838e134a8e8c713018145260c19148a39f013c83051cd809602ba8e5c10108be037a8e4c101238f118406f51c582ce00748a8408582f602128e1c4171451470604a912ea37f1e5c38051a1813e46828dec37d231d44a689480c0a1ff0ae487f51bb820246da8dcc7990f4b20bc3d251b7813a0b1406f51b581fa076a386c06101821c34416870100f2001c11451b385ce037a3cdc0fd03b91c46060870d0e2220b440e87010f3601dc00483ba8853027c21451b18f6a11da8d7c06d058e037a8d6c4710cb546ae06580dd05d146a642186dc884b027c2338424a34f03f42b251a586161d328d1c30b225d468622e8424a33f06040ed519d8e0a1d6a8c5c0e908a2462a8ccc44900c20df48cc519b80c246661f083bca32f) (ReplayFast.packedGroup 6 0x2746e752f18d0a137441986f90f8a4bc29dbc48b095922f604f809b0a424eda42ec8bd10aa04cc42e48bd825a04ac45e53bd882e17da9ddc4ad06064ee63bc87c6a76f125428d53b580364ece016821ea7634ad415553af8f761fcc2c64e97813a026c74b53ad900217ca95cc45125714eae2b78680a7530aac9d3c01b274b00b411253a3a5c617ca9d0c48b0a5240f2188c31110894e7e3bc939ea5f34be437c539f90561aca9cec1a51bb14e6e16681fb04814e661f982590b1228b29cbc2c727194e5651b8397144d4e4e3458771100e0a2418350ed8c2618a487642018402080c34053918d02080c1ad538f812a0ac438a538d83e609028dcc45106fa0f0c8dc841aa71711541be85af07854e262d783c0a70f025c22987eaa70b096c7b25383857e06fc89f538182de05429bfcf010a863c0a9bec69b0dbd4dee07e9379838a037a9bbc0fd26eb071c06f537381ee48aa9b8c04f010d20fe41f881ea06b40d4359536f878a00da9afc06b26bd4db62b58592a6d74d4c06f809b06b54da6216842b1b754d961a186a3038a4d92956d2ad07754d9e6e1816f1b514d960f186e726c14d8e351936186761aea9afc06f09ad46fe07f80f11b810c568df83c0861b0c343318314a6bb17bc904535b80b205029acc5c1048d4d5e3f48832a6ab03ac2249110a6a7027416780dea6a30b4c11f534f87e24d3625484f0a6971e241b9511180c644429a4c27f03da098a9a3c05d006d4d160f5828104c54d0e2bc86a90d014d0615881eb04fa099299fc4590b520ef299ec0dd0196090400f8088a65b1194996533ba1661e2a99cc0af05514cde81286dca66b15a42c753338a461b620a2c523096d04fe0a2801d027d4cc61c984aaa65f0b3c1b74969892a12da491c61b0db106a60d489690dca248a996c38707a14cae39e81aea63f1fc440252fd860a199c2c952e18c42196a968c6210db10ede34587ba875b0eb401083b692ab1b9436c494787020eba49bd0b90cea1672491c1a9102625a2464c2ed0ef20c02453c7c51065223629485448f57148424a84b883531eac410915f035222344aa47d78c1e4b2a3d5c1a912aa18543428806887f125425e41a98c421f5c410843f0fa206a44a392e10d1e232221fc68506be229c40341a98fae20843e881a90f5610fc49187350126024496881ae921b189c36e443f8126025c04892fd25fe24dc29084bd07260e944868475087d1f5e98f890d0d2a1f5c4a384e7218d4ca630985f590621fe42fa532785aa190a992c15f26471aac26c53218d560cc298fc7d7128e06a434a90c709ba248c98ec3a52637124c25d530d874a12fa3ebc68f0fae4c3298cc0fd0ab6071c834530d8d0a4b5439d88330c1a4c328aac6e922a91f5e97087d70e7a4b5298bc7bb100217da1c1c67b0b3a166c02e8383075d4c562919313892612e2446c5df111906a60928093012206a40d748c98dd21b620d4c1a9126e049404980970e6e232439953038d56057c19848c9a17a42cc2818669119106a60d4812526054c46139908ca6071a14419873b26054c3e97d84ac835318340d489470a3e18544aa868f261b1ba436c835f114d4c2e2b88602914f1864453530986c20d5a982c73b10654bde355815f09a5259685590c683530494342809301224bdc491930509ce243424981a90e7a1b0c308861512ca25542b890a9874a42a2983c2eb06054c1634a90c710421cd40929303812602440d753018daa1b2c32852ff8a52140297ec093012e122424a8503126d4bee3e28829218d1f4e3e992f98f8212b297bc1250126024497b88210e6a06ba97bc4dd25eb1a5486352f38fca1f9c3df92f1904612b433090c691930c0c46452ef8aea15cc01b52ed892a1452975c49b0a2d46ce17291b2a5d30d7c36c52e7a2d20dca972c133035d4b8e40087baa5c3024c04b851f0a4624dc9648922a5bf09cc30252dda2c61ac296dc27306a94b660fa8278a597025c04a92caa5af458c86352cfa59e1cda96ac093012206b2969d2cf0fa54b4609988c8a59f208c86352cd88c2121406f52cb8ad617da964c48b0a054b1e032879f227a440c89f800d04654b1604b84550fd54b0e04c80f101bd4b0600e821ea57f015c05752bd80b2089295dc0ff24dd4ae61be83e7256f0ef48dfd1bf00f1471e0e380ff238d20d6031883520fe054a95ac68f04494ace02080e904b60fcc03c52b18aee180a957c04107b60ef4956d1bf00ed47c608c91f0a55700940d152a98a76126c28a450f8a1e408a2b1c5a90c6515762b186c90ab94a9e0be8166a54b06ec185814aa547126c28f85330a29482613e9208a54303f48cf508f857207b4185908e8c8b191436c51f78afe47da94fc5b70b7a1a0294ec5810d014a6e06c81da87130e2c1c48680a5331e841dd4759812a0aec3ac529787ce16b403d9107a20e08ca8b9c30b22e61c7c118529580a602ba7cec053245d3a067408f9ca527480c1d7529188be0f42947c493096d4a3635c8344a2b7456c134508fa11e09a2945c2c921754a260f49187220e08c2943c31d06dd4a1603581cf01bd4a0e16482e8a503154c0f1527f87ee01dc38587b908ed422602c9088a33f070c8cf527d83a2059a93dc0f9248149e600c80aea4b7186c92d52778ae2166a920c04d248149d616582e8a3bf01ac8ef464d8c9e193436c527381ba))) (q (ReplayFast.packedGroup 6 0xa400c8919094a12a41d78d84923301a403781251232522c72d8d00a91701a403792ab034a34ba48cc06f00d61eac26b853328be2464273892ca91301bc03686a70b95520e1848150a8fb1a9c26c54798a621f84391544d8ef20c1a7d2c67909b135be6b78d7107e23e926b7c3e507ae35ba0f8c1f12897149c9af52898d66438687083029fcb03a412782b30fd64444380800500e93f161f183ef1b09343e03780690e4e424468783dd1b3d3c5678a8fe107f63f9278ac3f107e64012785c3db07ce0f947fa472787ca1c9a687c06f00d242446d1472787c20f9c80a41f187a607c43938f0b1e2a0f841ed83e51f8a343c7f9854d1fd93f167858f1507ca0f840f887270dd23f14a258fc0a4f307b41144fc583e21c9c7858f1507ca3f141f38f1a9fc70ae49a24fc58aa649e47e24f159e1601bc2e681f10e4e3c2c78a806f0aa63f8c784474585721d127f1cf0b07f61c9c0f88f150aa601bc7864fb584964a2278ac6e907a601bc8018fb507e23f8c68792790abd3c2e39381f107a601bc0348f0b1e2a51e46c98d9107d251346c254799e2a01a41e994791b3a0f54a268d8aa8f33c5403483d307ba0f5c6c4944d8dd25132a36c83f22bd5136687944b8aca49e60c3946c9e2b01bc0348d711aee0f746ba4f0b8e4e4d7c2a9806f00d23c2c78a83e31a713c562a980691a81365e6cb83d71b193c2e2a980691a79396e06292789a27124c0a24d1180520064348868f0765343e0148019096a0eba426cf1507c23c2a393cd0f0e4e517c4a79475128a175c4264d0fa8fa07c2686c8df1a131aaca2548c38cc60c0a426c72728be253ca2e88c30d56457c46f88210ee24f122e6c5cd07ee0fe480245cd9ffe0fec80041f183e201a403785cd1a1907c6a41945f00d201b46848d130e4e07c4426894f1a2a16b42ee8945128351e44a0484d80d601a4426818c83e307c4687886109da253a687c069109a341a0f8c0691a2107be0f881ef0cd521362a98d1107ba343a393c0690a82396c4268d110a821c9a426c54128be035c069806f00d6139c26d892d09ae14fc39387aa8fcf44f41e147279cb611d4a2f872709ce136c496945d11a61aac4738547289a4f12393c0690a921f9c411872702ee21346bb81871a792136426901f10d5521e2b7859ca90b19ec33a84d49ad735ac6ad547f857e4692a3ac6a728b9514e1e980d7018a0f9424390149cb7396ca3f806f290a51d41fd94531e1151d6a2f806f28ea139c274886b030e3c32a42c3e507ce396ca3f8f1b28a7061ca294e5b9cb6520e1f383e51ccd52063b883069cb701bc2e6ce5d07f6396a2e4c5cd0cea1722a3fc06f28fe0fec1f28fb6a8ff3ecc1f38fc6a8fb009400c8142a44b48941704e9b9d3606946e952d18d1e4b42a3dc06f00d639bc0b58e28a8f31a9ca2354778d2a1b72a3ac06f200951ce3068806a8e300a400c8621076151be06b802928cd51b601280190275444e0da9112a557034c955546b904251a63b883009a53341c67dccfb034a34a2a33c61b08454ade00a8007256d5196310859a8e071e5438151878e021e5c1dd422fa30e1c0411787eaa4ab0bb492a52af86f24abaa31c06f00d61352a30d3c9060144de89b82e0a8b3035c069806f00d6516429f545f8d461ae2a2ec06f00d6516e24984d4a8b3126c26a54579c4a05ac7365129a25208e2a2ac02500320502a29c0d3018a078aa28c371289f1e444234d6b849235aaa26d0b30fcd35161288d4491730a4c17448539172214aa25c2f5066d5126127824b1e65511e037806d288b15bc2e553b18da24ec2a21d11b2883007c11f543f8e0e1e741f083bb001201daa1ec5ff0c021712a1dc6ab07111bae3758232a87309e4a1bc2f5286b0d7c1ab543386f20f5c1dd543183d250be1608232a85b012c0778086a85741dc1e8542988da0f42a13c5770c1550961c08420a8471bf411f542189f20662836c1b520d9507e03181bd0e29507624e838f0d01506e00f813aa833144482b5417857208e232cc05b081a0ec232ac6550d8e1962a0ac1bb02a5504e0778088a7834f04319541188d217ec1c78422a81f1eec40085f0a81b50340958133139950364d0812d15cd214e42d813310a522e6096812b1171502e0368241005a037aa04c8210fde16323e7c7cf0359501e05490c2a80b186421e5403892650063558680a7f718549fd52fd8f861f1c3f9877925f94ffe2b5858ca7fb1aac26953bb8cc2198c9dd53fb872e17742c653f9838a4d4a9fbc56f0b35251e2ce859b00ba251a9fac619015211163dd87af08894fce35584cea7e314a427e53ef87420ea401b50c38362430c25751e9803a47a29f6c36306e54fae02b80b2a4cf027c04e9266a7d3354c7ac83db1eb54f9e7a88f5d0bde3d9a9f2c22d1ec94f8e2b793e18796172a883d10700f14f7e34284e725ad40ee34f856d20754f7609988d6a7b70a0c6f553d9805a08fa9ebc2d905214f5631386dea7a718d432953cf813e02749e753d186061de441590c6a79f185430888a324b622b29e6c09900360274016822505554f2e04c809d05520a8c31293a6a7931fcc3ba53c785da04ac18153c585da0c0a9e1c6a70e254f063ef8714a77f4cac44485d1111d4cae2ec85df12ad3a5e99586c29c47388c10782151111388e43a8211118d373e04e8e971b9e06947114dcf8132) (q (ReplayFast.packedGroup 6 0x194aa63c1331c5d53160898142a98707d411254c198ee150c63c54bf95ce2baca5ec687295b183ca5654bb895a52e63348302a95b15ac98b4e978d1204cc74b537f8d2a4b5a8b1d1630d6d3bfe77f854326fe12a47184effa95a3bfaa5bcb010c1e2c1aa5ac1c103c152ce0e484d8a9630cf466554af89b6137457054ad895238b2a55c4dd09be269a94bc253252d1d660db8758a28711a48a14cfb8ba233ea9d8c6cd276150fe075943ea953126c97b53e58bb24f92a53c0ed05c54e0e0329382906b06f441a456388b2158a8b9c2bf22e5525e33e9496a88703f40f0542f8c1e50ba833c09920cd3a4630f8e909e2b0b1ca214f0b9e163c52a10c1b92841500e3489402a71311649c4537b85924dea90cc6e92431529615d82629073115441c483788a220da815c6852055406e0e6901a90bf073442f4861a62a21829b6c60f26d94d6616a9358a9470d8c86a541383a6466a95dc1c7257541063429040a617187498553cf8c324f3a857c04b2825143e0e6850e9177014c92648ab8bfa42ba437c0af00ae528a056d4a11daa02b23b1c61b11561d8c04880970c46188445d886f0442378a437c6210c4621ba6efd147084612541c084bc8ec71d8c4558091012a22ec3118621044221bc6ef4ed5803e00844b4c27912b3037421147639176188c856876312d203741688423070e25624b4d0ad04f200d4211846908ca25663068097012a17240d489690ada17da494c5af0dd522ae49488ab01e203243118097012a02cc00f82791da924a645580cb0846008431180b29157188c05848a18a2e19fc1ad486f90de084c10788a08ec71b4c306809701220254455862112b2085414787630f62110c1c9839b251e24a2a51c02100a610fc21354a18192032c13c80350845527e23782d101bd21be443821510dd22ae31188aaa93b1b0c39e81aca93719e41aa52e390461aca965c1f3047d25a634592e2919f0bd419748c58a66156a45fd3f3221922ee369860d0126025c048861b0c42233c46292cb10121ec43ea844307260e6c45d8969117e140c24484b692d31b4c306861b119e188446292cb10121ec404b809108860e6c45d839312d152662ea82110c2e4cd2956c031003a0892388c7110006003c956549786ae0d741af90aea56f07cc1214235a56e08d2a4ac67d0b95524e2b8861d0b39524607486eaa91f19fc199548d86f20efaa3fc0f501611bae95b86eaa8f711bc0e9853ea82f07b4a0b547180b2050aa29cfbf1f9a17bc7bf542f87364db29cec61915213a869ce8ea0a813148c25c5387820203f42ae50918d5215bc2e245cd8b9a42429abc35b0526428240ac5cd1b3e20546d1472795b604cc5be45cd8e4e17329a4c6ab09920cca833c06901de419a955c71f02a1473607791cc827b0134088817b02794a9e551839b152549c624a8516a4771a0490192258af600da879c69521e61b728a1c5ff084542b60fd90aca037119c288853ea007188c1744f6b804204ea7b4c11106324a9a76dc6a70b893b4e0e7836e9d9b07cc1234e9184e60a92692c2c70481348e89e83ba8b1b18542c64cfb8d2e15a4a0486b29233185481b48198ad217443598819104107c62d7942e83cb01ac0f8891903ca33ec1f283e71d2133ee0358069024a34941ee83d71a46347c67d935f00d601a42a98d189d97122c2554e8b8f7e1f942a54e5b8dba409c8634d0f8df61ada439d3570a95217e28881a2909319c433684d889fb087c2d041ef90fa04cc43941e59232343c72d81f103ca05ac48c83db007a0f94083812500da01ac034805f1d960634424944b1d164c54299885b10be1a2424584ab0f7a42f427e84ff08a20df40da814d0e361c8c37687a107861a6c0f78ecc9d973b2c72d4e8b92320f9c1f2901a9cb724640f283e707c2514a430c06b00de135c06b80d310c133ee1e980d701a601bc03580290032135c1d788618f5614fa0f2c9191a1e07c40f288611d960f4c06b80c5090d21860b6812500de01ac034818d09ae21842998e5b255633ea430c86128be139c4354cfb80d233ea0f2c0691a7a246468780c51d9607926e9c107029934460de814c9233374c48c81f100de34447458f9307f63e52745ced31ba607c448c8e8b02d603a409283d301a601bc036805f0b9a48947b483fb1ed63ff415991430e024aec76d90069ed305ac07480d300de01b402f8f691ff60acc8a1870125763b6c8015225805200648c2d0451de71eac1d74edb837a4e1a745c06f00d63a241fd8e8a9da724640378f149d97154c9af4d119da634447654ed387a601bca388f149d9701bc09283d301ae031401480190b9a3c542439271075e0ec42ab84b90cf6167414c923a9d7f06eca3f4d1187a601bc688948c9cdf0fcc6694dd3923207c403792251db6396c0378dd301c601ac737806d1d960494a3d803d01aa031474d91851de606ec15f91a504963afc174827b05264d24769518581aa031403783511da646149a4c06d00de3b2c0f682b901c6098c3ad870500ea094c786522583e201bc0358e6f020e01b47658125123251ec8a182b30e021d5c38c92a51de648946e98e9b06a24d24769522583e22464037812528f601b476591430e121db4159824f01d2031400c9224a91b334c1f98ce0a91701bc00c8027256a322a91dc019247524660f8806f00d2364c034806f07a6) (ReplayFast.packedGroup 6 0x19a4257494b81420aaa493c629281d2486978868f2b2a09bc4b6894b124e4ba4ad0850b12422edc5ad86951766563416c837714761e2c2ec92e2924309bcad0896d04d60984aba892100660bf4211943501b634fa493c26f25e225b44a5868f2b2a098436495932b3a24845db8ba9124e2eccad18b8109ce11d4a7890e492431044745868b1242544c5da49218d1610443089513262e24845d3865f2b464f7c5bf4e8ba9c2544c574496d8dca5684ac682930b3a0e3ca08842308ba19424a5d2f10d1e09bc9989597129604cc4b692e90a122de4ad081332aea563416c94fb27e62d1a4b6c68f2b2a2f544b686c92b26568ca698b9d14930e5423a8e8b0961252e97893312b2e1a3caca894b25d2142c099826f2b42563416c8a4916d64c1e26e952c949304ccaae8bd114921a542ec86b3104220ac3b88791260e0d841b8555d826613749dd955cab4b04cc9dd955e92974bc4998894b2b2d568e04f93ef0b36168c1c7821d006d252e13786c90d1e5654ac99575013e4bac0cb851312961a54ad18b8f27de133c33a859aab4704ccac290c710421cd43df81af087612c2acbc68f2b2a09bc5838af92b46568456986952b2e5632ad1c6950d1e565457c84dd0d121b2497581972b3f4b5c863882110521cd43f481ad0872152a998d2f12b3e4cc2ad0d59d290e00cc149951f0845567e13084112a5718443448133262e1994a95559d8ade16742cd821d070241dc211559b832e4baa998c4112aea0984135826f25e21a3caca9330ab335434211559785b25572acac6e90a3e4ba2aaec4dd2a8d547e22e84690cad4cc630886892a2617d4aae93310c4e547aaaec6110d12544c2fa862721224cc634488330f8a4c5c3328b0515ee1374998955cab27128c0d08516a66b084c99a559188ba108aac7c5d10d65563632d865308ba476267dc39b19f5562e30a8cfaaaff2bfca898afca5e30984aba84112afe126c978958b297a1854ac6951d176d5636345880710421a5435985d1099e1a9c5d9558b8d162ebca89953d17594bc6abf868b25e20e6c30a88158d8620cc3bc87c510295626a5c84ae914f0e6c30a81330d16229a978c49b2afe09ac13095750822562426784d727e619e433686a30d4e3b4ca1a850b25d21ba49788bdb09ba2f32978c68b2a2618440998bd925e22f2aac4d51d2ae355c4ac38bdaaae31a2c3089317106619943e29570ab0f04cca9655858d164b5aa89c6112a25229e45384b0aa5b4eeca96557faaea0d7cabf89550a125472abfd5752afe1ba428f92e92b0719c4ac0c66d099d55fe20882612ade52fc34495752afa2be457f84dd0d2a185496b557daaf255cca5686270ace15b476d8afcaaf70bd49a155798c2217d2abbc38d084555d61c38465084555ce3089316aae304cc256556f960252f458354b3880a01442065205a40a211a936c1a324d93e967d294b296430d8c590556d832e140255ccae315ce2b2455c8ae515da2bac294860f06c644eaab5c2f506da0d527d2c1cb039e3e941ad54b386aa0d6433c94b2a59f42341aa81cb0345252e4b6894b02664b3aab4c56b0c1e559e83a858ea8d70bb4a35540f8ad6183ca0752cf8d2a4b3aab2c56f2ac71a9c34048bf917e135aab0c5e30bae2932aafd50f218d557634293170ace166aaadc0db06dd1f8e5bc8bc917aa50e429485450fca1f8c3e8902527e219843705559813e12dc1c08037022612e2aabc1130275555634286871601554e0f2891291d70794475555186c653aaaa7c1e5121d553609281aaaa571a2437c931721661f042b3952aaa9703ec044554986c20c3aa9fc0292a7d551e8bc90c6aa8b133c33d8edaaa870d1464255418d3a0d8c36f553f81ae10a2a9ec6a7099d54ee35385ceaa731f143fa550d871e0e042cd4203840607d42ce54c9858a5322a73c4690ca14b4e34a84dd25a65432422d4e7108954de24f8036aa6b057c26b4b8f89ba13845c7543986c20d8ca1c8b46aa6719ec33a84ceaa63072408c81a2aa5f0d8c561552da18e52ee41087710f7e52eaa95c667060a12bca94c20707261682967c4dd259e06aa983d3072869549e3b993c4aa4b41ac26b47d3aa1a122c26e87d29187201c37c88212166230c3595523832e06aaa90c8a7095d547e11f85c8aa3b1a8c267551b86da0cc2a8cc6a10b89545e5638363156d545688d8406aa2715b498b55118d921942a87d4811041543624593f0aa1700dc17e9509893e1a02943c6a30d76135c267867f20464a1ca1a54cba99612baa83c11909ad535e33d84d8902b205433494d6902b04cc25745cd8b9a205269fd32306dd21365788af915be14a44268d3ea647127c0b19322aa0b058ca81c49f02455406294946ca9ff017411254fd8c4e1942a7dd3c526760ddaa7cc37722d21aca4aac68d12a91ad609686b4a9ef008411254f58dd21582a79c66d0db153c6855854aa9df46cc156483f907e431a987c695261d53b626e94eaa1c30bb409990e1093153ae9738498a9d308742d054e79046457aa72d0b30605538e6228c390db63122a70c6850d122bb2a6fc1c101bd537602e82aca9b7201c410915ea9b31a2ca5686f9262e2e94859866729af04cc18150f38b5a43ca45ac1e51169535626d84dd172d534e26d84dd1739534634a9036a99f1764a3650b5a16a0c1aa66c4b129974ee418354c985a2)))) (q (q (ReplayFast.packedGroup 6 0x1ec436187652b1a0854a07862701521104ad78290ab1b55d45d88bad16ae1a343d98423071a0e3cabd95192b1a2c92abcd57508222a5454d8a97281e1b9435086270ca255e42e250c98c22297c5738aed01521a1ca0786e51066189c3d890c9088156ae30895ab0d2a56d4adbc68510661ec436187650152110c22084712b6e0854a0782910c4e56b2adbc3930d0a201c41095850d660fbc2028b7cab6b1844342880710422a54ad9c6950d66177c4f655b188820a4431395af88e256b616c8654ab571a143088a5f15ce02a42b5940f10661be431386290f621fc4574844308824fec1c9847115ae19542e484092b530b1c07c82e8ab4f1844acb558d8c4e5502a91c2ed06010a361cd86110d1220cc37c94ad0f621fc42218281285d085e0568921042e0a34ad384fd0846117423493292a462ad430c958caa4756a49eb9581032e1864a9155a9a7ae4bc43748aa6ab4f24840568217051a55d420895a6a9e31a241cd94f0ab4f3b540998689069602a436188331d2e1de43d88197278a110c1cd8b3f05ea0d6c36b92eaab430854a4dd44d0d850d2e76a81330d122ab41cd907310664f143e28a77095e12249f9428d8d12104453486190696557210bc0ad2aea248410b828d09fa108c22e8469265255bc3448411293618443dd88012b1a566e9928ab2ab2f1eecacac8012649526e22e84692936184cac6c0a91d2e065c32895818d921b2c450556fa90e172432a909121ed526e34484110c221b0c3dd877910024c949eb86e902664bc41838aa5040e521a146c217015a248414647b3819655ba3d6c13308861eb43d987c10e7a12bc9728489032e145a146c28d29361a2430894bf8d861cf4099957ca9371a2430886c30e7a04cca4d86c9297d526e34486110f762004208949b155e4c948fe8aaaa9371a24a4d5579871e5642146c6890c221b0c3bc873d026610449e2828d0d921b5c285835b05ea55f430886892af10a36308828d2aff02a4acd8e96aafb02a40d8552381523a5a146d523051955e6a4d8a72851b1a543088133051a55de34488330f8a1b0c3bc958506061384334855b095e11fc1cd8a88851b184434488330f8a1b0c3bc828caa471a2430886c30e7a04cca5fc6cb254f548c450428d82664bc418192a712d9085e34480ad1242085c27e8423051a11a422e86112a22032c36193d72ade1cf43658a6b114202a4284428d8c221a24146834b8d8620cc3b2834a851b13f4211846908ba544414644fd806a008427e53d781ba032ca79434b8f621044054844308820e4c238859b0b46504410393d70ca90a36308868f0d1255d420886c3100e1eec39e882110020a34975851306964c94ab28a66a64b15b431485f0851b228436c81970a261ba453184dd035612640968a59264a262210bc0ad2aea24842088217051a1b2436b850b06b20d6c1b0867d05ea184434494bf29370e6ca4d54bf9602299455f90ed0d3a201c57e884327aa5462a4dc833281e1ec431390c908790a3610b892105194cc60548442851b1844208828d0c221a24419940f0f62189c1cd8443087a02a42388a6b26531b9432851ada602194c163896982020ba2146c68908222c04532895501521b0c419873d0f62110423881ad032e4c0428b84692aed085e05695751242104414686d70a160d641ad83610cf219f430889690d12085ca5649698d12299434a880721da210c57e89690dbd0a36490828ca1b711fc32849698c4e1712146c4112aea0a343088969042f0e6c2b5868910661be4a0787b10fe20af4221942f0b1a02a405381eb268a177c10b49698d12299405486c30e7a566c0d64509832e06b2146c6110d124cc4a5685f50d8620cc5328af50c4e1d943d880a90dd20a3422082d921b502b6056892112d2526c13093290d16142434590ad04c255d420891aca6531044490826112d2526c05694be8a132a645d78ed5042a14228d6d4bd152a544c9948bad0c4e1722464c8c90d85428616c91ac9dab185430c8aac815b2484056957d12d21a24a4d82612aea104476a90a12af155f6a5086e52ade108c01a94c9a99209e2abccab519f62f6aab7c6e501ba53ce174951ea14310441308689295a04cc85086112a261b0c39e91fd036202a455550a18c222abc36180a90e7a06c276ac6892ade5574a5695792ae655fc31385672a3133ee10a8bd18c3214260549031051d02b620889212aea09844b4949b26623b540a180ad29e604cc5e886d70a3e142428594d9154e133c5e68215015219e48508dae97a30984aba841125d6144c1a6957d099e19b435386d90dd22f345e88aa70c2e33eaabed4d90dd2560436c54d98c225362a79c4112aea09849988689215a5574a568af50a3e4bac1a694f2aabb1a24aae54f3a95a55e4ab98af52afe189c2b386e929e6173a4b4c031006625a2998d2f10d124cc4aaeca6915fe18641cd9527815253c641994d38f62110aa4dced5293600d427ec38f070213f2a4dc423040641da998d2f10d1255f2978c4dd2b0d4b8e872836e8fef0d8c9034305a7920c123fac7f50fee1de43e2896d06093a2e22e855a92430d7c49090e52aea3a2c1af8fa5a7e63e94267836f2935439606480dd05ca108c1548021015d3a2e33f851321192b463148ad09a7f0d8ca9343758e7a1e441af908d06aa065c1b081ad06ea028416c82a892db) (q (ReplayFast.packedGroup 6 0x1f54ab6835ca1934c9488087e2a07b185c403462d8c4218b24f4c215042627a278ac38d099d3bfe01980ac971f1f7c3cf428d814e0a3436a8623171d2ece11f85ce971f451c06e80db084e00cc01a8279015912b609784ac8a4b1de42924a6f847e172a51fc8430fc5229e374835f228e109c06e80db2a3e00cc1c78381015a0a4c2d048a58fe21e2a450c5d9147d213630988328fc718a434d86dc8fa7084481b45258cc60c021a5c12f2a590a360538525051a13f4213428d851a029c29287d302661a2484b8411228e109c76a834b01ba036c01a80330df209e485980ad278a43243688b3f05ea1aaca0e47d388225572292c28d014e54fc84b841106be451c21380dd0196036c22e8035006600841c783810346050c05687d32b4616848eb82932a3e1ba40f08525109a2e3cac347d3814e0d7c2138033228e037406d845d015a0a34010814303460e0401a80cb0d12425c20887d30a4a1ba4a8f82d9250e2f6c5bc86152872410a292c52503c225543f18eff17a91f4e20880a7051a451c22e8469114a04cc2138381212e22843e988a7080a2e3a3e9cbc30fa62f32452c68915e22bfc245861507361be441887bb0f8242f43d784af25920694221462d89fa4f5c214428d814e451c21380dd006a00cc146827901b6032c06e80ad0beb1b2ca79428d814e109c1c0838f0066451c06d80dd051a425c208835f015a098431688a52a3e0b6414985a1250e52f4344861116e62f142fa848b207a1b6c82148a588221ba4372952b297a1a245e293a129b118b68a3845d08d2109c01980db01ba0d7c0568381071e18b4450c6e90ca118b6208859b0d5a0984a5e957109ba5362146c0a70c5a0a323d6c6790cfa1712316c411228e109c06e80db08ba11a401994bd04c2142698080ad834602b2146c0a70c22109c1c0838f071a425c208859b0d1220c43fc93252a7a2bf2056d26d06b1029e05380ad0c42188c36a86d30c1a0a343168a9901522ebc10a868b0f7620cc3b0873b051e098428488a08c5b18b4146868b015a188c05386210daa183420888a50f5a1a2caba86210c461b5430684111536201ca56940f2b821df413086272a321724ae5867d045629bc1aa82ed0d3a5522452ca9516ae1a2c41887f901521eec3d7844108e2571437ac20f146d18b614680a7015a1a2c31086230c1a104431686f50f5b085405487bb281e1d843d795b08ec7208409594808deb183431186210c5a1a2c40388212b6518b6aba8411152a1a54adb428d815a188c05395750c4218342088aeb15ce0a34576862115ce1a1c57584112b7d123607c8f14851b15ac3438a5f01521be43dd87f10f5e4fec221844115ae0e4c2388404814f02b4aba8411014e188431186d30c1a1a24146955d026656841a5428d95fe55fc55640a7851a029c056860d0919123e3fe879e891b02a40998689041b20cc39d81b0814f029c056828d0daa1b4c30681330d121044a56883304c21cec95340a7815a188c14680a70da61884363860d041a47f4557420d82661a2437c90b3176652a434a9576814f1d8c208912b0736188c369860d082204cc3d680a707361a24a0787bb295a20cc31686290fe61f14452942f095e08349a2848d091e1bd2895c6890c42188c306959715550a3605686232aea188436a86d30c1a1044895946f29420a34ab955cd803e459aab9c0a90d122b3c4188833204a1cecaa08627035a065c2e490ad1141528614686890c421834acb8afca8df44ac0568621082255cca37828d157d51be89580ad01520bd4344946f0c461b54369860d10661cec0d681972b9622841ab846929420db49a95573ab9e44ae05686232aea18843b1860d08222994ae6839b225655cc52d55d18b9215ec8b355738d3a29941cd856b0d120d8c40395730df220cc8a0940f0efa0af43f887b108b6189ca178443087a17249a280e704561d74a0f830cab9f02b431084112b9e104405695d10c1a15b42f888010d121eeaae8c6210c52573e1468afcab9b188431186cd0822299452c839b05ea44ac35495cb08d25044211838d0d01572e35495750c4617142e4838f047a108c065845d05d21952895c6230c4229942b5860d2256299c2f888050fe216342ea89e48f0b1e1440f55c98ad2454e34b9152ab8f137457b55c58d161b0c3c887790602199c17593170be2098431383550caa570e1b090dea9fb53f42f855c1952a249c54b55bfa81e18a48fe8ae8a7934f2418355bd8d2a56128bdd17b0cb5460e8c1865aab770bd43548332ab7347f457b55b5a8be2c1a9d5c6ab275551aea358498ab57085430b95a782660c1cac7c68920e5563699d8306ab0302840d854a982664bc4a9684e52952275aabcc6a70796133aa78c49b099d432605494f097674f1453949218d2e563a10bc38d2a3902b610b9575124210440568a9915d61a2c30c80a9219213f4211845d08d255bc9948bb3176e1a5c41987b108860e4c345880710425614202915f07de2e02864c921042e02b454c80a915d655d42088baf0c321a2c41987b1088611041c9839708e210145c040ad842e02b4aba89210822432427e842308ba11a4ab793292b021a2cac686130d861cf40549578ab1b569c54b55818c222ba4a709596aaf34f5c2849580a193085c49084112aea56ac864868b082218443dd8801264a55e440388431066) (ReplayFast.packedGroup 6 0x572e17d82fd006d4d5604b9354ab8b0afc7da50cb8d16432aae0c2c504f122ae1aa88ab0d0156fe41890bd205d56de1c08422ab671a3c17d85750d0156c62748872ab47184430c8ab4ab4319dc85c5451a8a21b7aacfc20f0601547616a85caa95b41c410f5469841e548aa30c6992b09507640393058f120dda91dc03705f648ea81bc283060d3e968af90371042199ca3445f58cc651820d7c1af0be92ece1b086fa835f029c29081af092a507428b41af814e06bc24a951c835f029c29084950a2e065c10b81af160e2be47d28aff0c2a1a145d94fa5842e029c29084950a2e065c7d284e7096e0e9456f4fa58d2a1a14acf4bd58c464ba20d7c0a7035e0d7caba8521092a564c3d584b700b60e0421180dd20ee09bc7d241af814e085c24a85210a2e065cac981af1daa1eac09281ab10df1a2c98241af8a42027c31094d907020e941d584232a9e00dc065886f035e0d7ca5641afa9b20e94aa78381013e0eac01b8575092a1a4417d86810d260e4c34581af17aa2ad4ad88b9c835f5684ad184e7035e2a32ad8c47527e9568e345959eab432a9c0d7c619035d567631085a2ab331174acc559b8c2e55c227ecef10db63bb210bc4fd2b36425c10b8426ab37029c24a84fd2a3b55d4a8e5595842a084c4f7557f825634faabbc2c70ca555ce599836316c955c610a93d6aadb1aa42bd8680841b1a2c106555d842a084c4fb555b86b60d5c1678278aa9b0374aad54e58d0a5392aa4c6d30ca1551634292d6aa7f0d7c056552b8bba286aa8cc61315395446354836ea5bb1a1496e44fd89fa17d60539147084e17d43118381071a11a422e9511096d17d62138035228e037413c803301b6032c05686d50be9527633e8354a873458486352a785ea500a6efc3811583016c1d844fd814e12542908517032e564c2088ac1293a5074a8c8611287213f49538ddf160a565439c44fd8c4213f453584230152032c43794b518155466a8c868b1bbe1cf430886c2aa331a2caba8621082213f4211845d08d255bc308883310621cec3fc959b29e702a40d654e5ab0a1be433194e4a9b3125429084b6a96f18849fb549d814e125429095930a2e2b040cb949d0c2206baa56c21b295906be34286210a42125437c90b3035e13f421184b70f560eac0929077060e15d4103859c835f1a14419873b0df242cc3108521092a0d7c25b87ab07560e040928423060e06bc83b8207014252b613782aaa93b029c24a85212b26145c3428ac1032e1844a1c52a78c424a9aa1cd5750c42104441988310e761fe46ef84fd084606b422e84692ade02a49928a66a54f521c10d959c9bbf18840d58125097a377c1d5838120ee43962ba821b0b392b060538ac1092a148428b9439293a4a9c29084950a2e065c30790e4a54f029c56084950a42145ca1c949d155e184c34592a6a93b5554a5b8a6b032e02a4a4e54a9841e2912a50c21114055206419946f8e7606aaa1cc6110d0a029c953c8330e7612542908517032e4a9aa0ed41d084600d401480212ab150763748e8aa6130bd41b58354a1cb1a2c9844ac19582029c29084950a2e065c87252e3824a1eaa872c68b0c222ece419873b2a9a1eaa568c6a924752b0605385212aaa125428b819f283a2b04567957506be188c208940f297a189c568826121ca4b8c1aa86790cfa0bec5d94ac18c22067ca1c957506be188c2088807281e52f43c486270c52098487292e306aa19e433e82fb17664fb456054398fee2afaa0ec0a72aea12549f953fb8a421254994c05d00b212f2984c8330e764a9e0d5812509710a3687181972611029e053842726520a34316c62109f90a36146862d26522a6430c8aeb014e109c1c7838d175e08549538bb724da2ca49ebc68b11914a9e316828d26522a645758619014e109c8a3838108ba425c9535329814e0a34316842707020e3c1c6914708d2117457590970c464ca42cd8baea653188c5ad868b0c2a4a9c5db86e524da195c59482d906c6410a953c68b0df2208c8af84050bba2e02943c6131e2b0b7482147b38c424ca2316c0a7228e037431680db084e0e341c7926d06de425c01a928704f21ecc36a83550cf23c52943c46908ba1b943118650a4db1a3417a86a50d01495633c85caa257184c40346f5842a1bd237dc6fb0d6518b6053862d0c425434213462d8c5a029c8d086e9228e037406584690ca2400c32a51018c4e0b6432b503585ea0d7255cc36324a9249e3539544914f183c81a93fe8c5b029c146862d212e10448a3842701ba036c22e8469006a0e341c78381114e183c4938b5316aa14a48648b5922021a9c5d94927914e183c4938ab917462eac29490c91db62ed255cc60f0d1620c437c87f91046194498095c50c460854ad949278c1e1a2c362892717462eac29490c910622ed4812957b29462caa493c6cb0d8a00d4493957b06de2ecc33c835504c252f2493c60f0d16249c5d3869525ae10142738b7e924f183c34b85d10d6620844019324914f2ec45d286950c22561420284e716f918b655c86e9051a029c4938ae70c42229c3164927851a029ca7090970822109c1c689272a7a2ba2880c6a90b892ae6053828d15c62b942948ab90c42425c208914708ba11a4308956f21922ba255cc28d15ca029c571852915da1a54a70841115ce183c8a094ad157220cc1b0826105ea))) (q (ReplayFast.packedGroup 6 0x5c460b18332ad5b5a84b56570f82be4bdcb86c67f26415c2e1e797098c763b6ab83c63d0ca95c1616a8652ae0719dc33c8122a47b48f439649078ae60e8c2cd48638b4616742b983ae90b3218c27384eb10b1218e43184ed120d575e2df86809e9b122c2574f4b8d52172a5b6d5d716d93d067a08f4b1e995ace35484972d655c062d68a2eadff15d4afb56fd82b2048ab7dc2f521cd5be6b10853eac3b1aacb0e56f7838a4cbaa84c6392dca195aa2bc53325d54f6e79f8e0305023dfa7f9d4571a693e3e31a86049e6b1a9ca844f2d86c2576a6f1cde31e6a09fc7964f719fe63f4a795cf7127b63caa700cf7b1f1e09fc70056f5ad2e1952b6bc09f2dad3dce0e983569e6f1b2c3294f2f81b2036cb10969c9beb3cbc7b98df505023cda797cf2f04fa0a0c6f74f2f9bca09fc79756f38a522a4a7a5c6db1e955bc60c48344addf149c9754ff78186033c1744ff39fe61b6c7fb56ed865e57bc1a25179a2f24bd2b75d6a12803126ca0056e9a3de1462b73c62d08455b9616282cb0c0958860639620adc75a5cb5156a98ae21674b5496e180ba166a9e9c62127a55b7eaf384dd09c22e365c685d914555b76b4b9274ac4b19f40fb9624adb7072408c8166a58300c496056d9a14a166ab6bc381006d39c67388e2e9e331b6c2a18f189ce339c4b6ac16b1a795b4e1c68420ad7719ec2d055d7abae139cb5d56d185ba290a3b9c77306015b3e0e8818ca9c31a2ca7056cda8b24d7ab65c15f21ce4c84b64c2d304815b1e16b8642ad8b11ac1e856c3866e0cf2b60c3d91b255afe94894290ca95af633c94472b955aee5898b1709ba2c7ab5cc5d915155a8e32d96a30ca55ade519847514955ad635496b3ad421a02b42c61905215126b428d4728923c92b58c1d309ad3cf67c78f3d04fa3deab57c3df07f235c2b56c6ab2a115aae54384dd15095aa62b8860922fa1672b50c2f72d415a9e02b9212ad4b2a3c55484db15355a5e06480cb0c855a16b4b9684ad47118c24356a185f200dab4fc461090d5a763218654ad37079443c569985aa0902b11d623137a13ac5bd562389ca13744df50298d2a40a272dc6951cb53f960328fe4abc711d42a549dbabc6276cb118baa96d32dac3148b68ad2f09541248d52ad2b471c26b56939af65a467c8824f1ec95a3e9f7968d8d56127c17c8680ad17175c4fe56898a4e2112b43c15f25ee135c24e83d0a10b51ec29f81d1210957860ad818cabb31b8c9be8bc70a522f4a873c6ab21cd2db6af08b2a96972d2c5a88b5d09b62db25a5d5d909c213745a556859ea651246b3471180ce1c42b41cb650a522db2b40c115022e1a02991c46f08da4c8ab3fc2f9065d59f6b398f5304a6359ab3dc49d072159e644185d9128943368669540acef08b4853475983da1d62b38c4752ce159d629c816509b159ce128825b1aa559c61ca84db1fd921164229476acdf0064014806900de0ed4205566dacda1384272898aacdb2a14276898cacd759ac27084e5138959ae5c084ed13a158662459618acd31a9c2e3566789aa49f42675665881a52cc88d5663842a3e92b30c0c9018e0dbab2fc34506653cee79d85891f4d4dae23e848526d517c62b585f0acbb11fc206565b85920dbab2cc6a90b8d595e1b18370ac335864418520586c64814aa04a3f900e28fa4e6c4eb139959561769654860b0854182936cacab12e409290ca8beb17d42c756538d4e1a04912c579244913fe272897e851b208440f87d1204a0a3427f47d38ad6183c3e9483f8d2a20fab28c2150df258fe3f890b3060e0c0409286672c7e12f2b27c05d246d59361b092068fa7177c3e9564b86de0b5c16985c8ac930f2c20256478bbe283aa9cc5d10bbe291a54cc6170c1e2a629dcd3b9095d50bea9c942ea9430854a50564585ba28d2b21c21505170b7414556418cc213fab1fc3930b2558f6a5190cda19a548ab1dc56b0be54e469c8955aac730ce435d56378d364502b1ac21112e94eb63dd856b275958ce11685b2854f01bc1535631882e10f2b17c5e115093b563088ed4ac5b1a1cab4562b8d1241d4a174fe989a61354235853e9c0b0e547f68fe9085a3812b14c0530281589e16a9422ac4b166c02e821ea05340a4863562389d22e0ab10c0db090d587e81293d4a6ff1a149bf561d893a1a02b0dc1972bd9586685e84feac2f4fbc2cd561586721af2877c05d21de0ebab09d0ad2c230c6c1aa532f86b64cbc1ab560f8502110a8d4c8072351583640388430dc5582e2338422ac1315bcafe560785aa08fab02c3cb0819580e17690caac0307d4ae0434b89ca0d2aaffc56f0b3d57f61e58edaabf71884a4355f9840e57de310859cabeb136c1ca8475095610f43d787c2abe718643088a98abe3184430c8a68abdf057c84255ed891640baaf5c01f006a0eba9d5c68f27554b5e36187790602198c96b4aa78c22186455355e7abce175c2ec8a26abc7578c4ed55e989ba138427289beabcf2dfc2f18a38abcb425c26755e389be138c5c855e19676136c58f55df85da1a6418755dda21a414aaecd5d916a9576e16e8370a95f52bc5708afb09b62bb2a57d5db295e139c56b55db95b2138457255d989ce2d22aebcb2309c22c5a4edc9db138e136c4e9485783ca215aaead5cb06a9574e3429162ab9f0d5c1ac809d2b953be604d809d06b13bd677c85431de9) (q (ReplayFast.packedGroup 6 0x156a496c68f0d221c9a48ec68f0d221c9c338866d099e13540e8866f123a120c230892d2a3a5f3e347868d0d2211fcbb6492d80d61a3c337866d10ba037c2e5895690bb01ac34880df27b2057c42e491d83a201ac367868f0d8a1b3420694b322a215944eb8943010641a243ec68f0cde19b4362868d0d221b34338887d125a247c5d8891d0bb2178c5d68b7d2f9e5f4a496c66f0cda1b1434686910d9a19c42ea85df0bc22ed449689312faa2e0a43ec68f0cde19b4362868d0d221b34338887d146e21fc51e85dd0ba2289c51c97d587965f4e26a85c5099e0744237863d01be5f46241865b01f21032be7c68f0d222df41e58bac89031b3c362848103b21592be6c3cf09ad58ce34f96328b9f5dcc2e7438d871a14342144fe78bd6105c2138fe6af9709bc846551daa3a1712923c01f248d0c96192823eaf6b5ed498957c9842617d2be3c62521e15c6e312859cad5b5ab401b4f7388de5c6a7aac1cd1ee53a5624d96d29ad73a546b58d4a9d2b3a54127824b1e713a5679382551ea9356e0da81b91d29092612b82491ab55de6074825b2ef14af60f992bcacc71a5430b9662af8b124cbe1c6ab02be1352be0c6910a421b62bdfc52928ed5ef628f81a2af77015490957b989264bdabdbd3150a465ed602d84b6af6715dc7c74e999d323742bd8c113022e145abd7c63525615eb604e82d12e3d08de15f82369253116449457ab81c601e27c8d7a91e7e3e441248f64af535ea412b824d1ea55ea679982511e4959062949025217a590436e458d872e1632a27d44f27d95e9e2ad80ff0abd5e96344880698b331640d28c0caf4700840444e99834a3a62bd0ca51141608544fb579f841e08445804a5994b22afc1078a7294b3084c1088a58af3b013ca56579b92c222c410a88d6a7b34f6406f5787807e5e1abccc25b00f95e5e01f8076af2b091412083210df95e4e018813aaf2300bc1d8578f8ae21874b7291c89b2b365427c8d8eaf1b119ca12578b89ee068abc4c38507615e1e12a8074af075e0c383578584a616b437557838f9613c2bc0c37d08a20ef2bbfc03b00ed56de22e95b6aefb02a44c9577b803a00cc1d8508f9b7236a46d8908f1b655de615882e2aeef013c112821f2eeb18942cd504b8386078a77bc1d120953bd677a8ef6aee707ec166823eaee34b2c02780c92235424e0269092aedf01340a0576d97962eb426e8bd8aed704042008088a86316aca18874f0ffe1792bb4c00f002a08a2bb3c6130c655d96bab851b0a2e167cbaac3812c152e3e5c78632929f18744a7431380c60194189525186265d5403192509d1714d47458514aec71394aa24fa582be064a2facfa50cbe17d290dc69724355d86074913700f1452e1e586a70ade52dcafd83a92296172abafc6e710251d0e3a19522a3eb148c23f91f4aebb04b4258575b8af20f342e5575988fe103ababc67b0a2e146c1c7960aaeab0c3c18981bb029942863e387bf0f221f941bb90a10a955d4e2338420ae9f19fc33c84d2931f5d3c4c784dd13195d4654d8aa909be264aba7c4eb09ca2a4aba6c0ff0ca95d2e2bb85c6aa3f547c31b8602ae93107c28a5747893e1352af2c5c10815536e34294daa0df41bcaf2574580ba5b5a9d6c68727595a46038967d2d215d0e03595cf023200daa48c5af0b563eda86ac2b329210c4634e831121a95d0630686110c065cfe30a8bdaae7b471c22f84ce8de70dec02486f2a32701848c9573b8dfa090ab9cc09d01320a8c4385737837a374a38bc457286504d638d871702695cd604e82cd01bd512e228837d077550e608c885ea4e3070c0c081dca0bb06f40a94f9f81ea117405780210841253e2b8860491ff148493848e781d201e2469c70700ed220e2bb92de907f20fc19b48618d4641744418f9f11a613ac26e802500321aac473813b10c2216a473c06b00d20cf40c948d391a623fc35588e71a7e253c099892c9f3f50e447f945f01aa034c35588e706de0d8c19e8f9e91ff1a8c47f5439a89650e2b99c6790cee145c36b8356a873220c3499438ae631044301483f86c220fab8ec13327892196ac58864acf313acb8e50f38c2a536a686c5af21e525761d29464929f1a8c35588e705da035c069955326be218429f812529b20e944ae8615219525160a1818c92831374a1c48f58cfa19d419948df8a421452441c88311be517c4a748df91be251434b967900da01ac359881f204a4d7c293946d06c223d4a518d0c91bf237c2ef894091bf01bc03685c90c4e40ac1b0973111be0d8c47a563b84c258eab98c06f00da01ac3548f4b0cfa0cda96dc35f25b55cbe96f827329394b7e30f92deae5b1884b95c3a527ed5ca62e09698a87f112ca1f54a7856e529a7c7c61b1f1d17c630785f0ac77183cb1d53ff8c1e4ffa833c1d320cd3a461af8e90a8af147ca2b50e58c4a4392aaac68b2aa95c9e35286e72c7108be032822ea2bb1a148ae48198d0e2062898c06322615c9602283e306f21624254839ca7270fb40208076a227024c8895305809e435a81bd037050f0a1c9c99304a06f201c37c8789216640dc1bb503d8d0e40f2b91c04d010d5c8602d83aeae3f03fc8a752e7a5ce1acab8ec12b27a15c6e1659376a307460c3284e839c9635dc0b58e82ae33014404556c19e16362cb608da2ae2f058ca42571582c65c4e26a96c509a5) (ReplayFast.packedGroup 6 0x6c04e802d1aaa0ce41128d491a020a8c8da8d389a030264680809d1ac20a047fb887104ae35a26aac5a5019e00b411f8d550036602c04e8d61049a3f8c89987449fc702746b080991fc63402c06d80d28be604e4b098118baa22526cac02f00360ed420b88bd127d34be4b080d1019a00bc00d8d2f0a7e22f41da893107363612697c09b1a5e027c6ca893f301f126c28e580d911e033c00d802d04823554126980b844a3522a87d50f22bd173e2b785ceb013188c4aa58078c22201ac02c35f052a0b241ad81cb01bd5f262ef97c8b0070d7cc00826f2ba9600601b81a12b9d5ffe2b8803304e60bf496f925b211a11a40d08420affb027404f925aa9d318941d594e8afcb09cc1af8e912e6b0aac07980aeaa9355242ad571f8d9e1b142b256c387362bb2ac1c4d308d61352a55c1c50cde19b4a4496c301be0f3ca559582ad8719bc33682d305ae171ab1ec6cf23de026c06f54aba4d2171217fc1f32e510a362408ccd051a52ac17f89d7288521761e384d48deb18542fa42ffa9560bfc0c586f52ffa05a4240868d1806315c65e803d020e03a403b87010e3221740a755698cda19cc346937b235e5b0a37ad7fd051a52ac17f84810cde19b4362868d0d221b3433883d303ca52bc4eb84d509a611ac37a818b18060fdc1f88cf119b603fcbf290512e3e194ca84d1af0b8d53be083814e8deb049436886cd032203dc857921b0112321400d8051198612a4a7786f4a7bb13242034a9988960f02146d4ab05fe1204146818119990a36336867109a6149c26a846b051a52ac17f946303b2075c240868f0ce61b4434686912e6a5ffc54c891f17622d5c06f963d28da2c941b08355059a0cda54cc48105fe52ac0eb81d928c60a34336867109a6135423585272e6a5ffc2a993dd0bea149c33786730da21b1434886cd108a189c41680df2a12195c8d98a98a7bb120417f94ab03ae0764a31828d0cda19c426984d508d6149cb9a97ff0d1a1a442a9866f0d8a1a0c36693dd01be55a4a848bb6afff1a3c34686912ffe2ec41098a3cafff1bd434786730da21a44c008213123e5ffac00c6730da21a4443f97ff81be51b41b0826b06a95cd6099828ca73f1a649cf9522851b1204346828d094f0cf4666428daffa52ac17f946303b2075c240866d0ce2134c2a985330cda19c426985270ce61b4434686912e6a2b2456a8acb094e0a32b9ac68d0cda19c426984d508d61a3c33786c50d221b34bff93dd15da2c0406f84a92e6a0dcc3c487ef27fe542458357358cda19cc3689734afff19b433884d30a4e135423586730da251b4b9ac361066e5cd41aa57fda9560bfc0c08481199956565018af50422298aa54d59529522a8abfdc15f03195fe6333830090bb0c2419e46f58dea1a3c348885d13d91bd634786910de95e0ebc18076afef0ffc26a54ab890231ea90dc68f009e08940fa82210da21b34857905905513e3e3cb87c893a319b433884d490bb084c54a42ff890231ec17f80f713ae076a40cc68f0d222e9451a821315c90bfe24082ff02e2300a17fc2ff0d1a1a44248c9d30266269a17fc4810ce61b44346869105fe266ca55899f0952129c27089990922149c299899d051b0a348af42ff89022064099869112f6084c17f89d1139e21741cb89bc93a319bc33986d10d22248490d881f0c1e185c81289d1131a4b7c139862706aa0d849be42ff8d2225ec1098f8f139e1a5c17f866922893e3e348866f0d2a598c453898d13a209cc7c74b8f971e0f0240cc68f0d225032248c6cf0cda1b1433884cf2fea156a00bc491002d0bfe2b486970d66206441082ff0fde16425bdc13316f52476205891d257d5fd61fe8cda925b1a3c346892cafe706ec6e953af8ad24ebabf8c0eb27255fbe1b197eaafdb075c29c855eaf9f1a3434897cf17055fae34c92e6afd304cc5d5573d93ae518c33686712e7a037abf3cb8b29aa2df2bf2c0c301a2121abf1c6c50d9a19448bd94630cda19c483480df08da133abf0c05124215f7e347869124215f7606d86c50d9a118483451d58c4e51da4ebc66d0ce247524e6c68f139a5f4c27284dd13b217444eb49cd8d1e1a44be997db0ba227345d257db974e13ac4e749d989ba13944ec57d98cda19c40ae84d3038e0632188c2ed06c60c429eec68d0d224f7449857d78ce61b4441654638cda19c4a3157d58d8a1b3423d865108da1032be9c6cf0d8a1b3498c566f9ee6194298cc47f24324c648aa448190fa1204b3784e110fa1a3cbe88133140a21742e88a06afa304cc4fe566f890221f4346813314154cae241865a890321f424085d50bbe1784be9932b2cde2176336866f0796171433884cf08de13540e885cb0d8a1b3431e97d110b959be34689e1025e2c12995c87d0baa177c2f097d30d1a59bcbea86c50d9a194433794892c0a18ec041932aacdf21f42ea85df0bc25f4c347868d0d2211ec241966f26565f560998b04a65719bc3368671079613542e285cb02be057499557d38d1a5f3e0998ae0ae3f18f4b8f551d8c7a194a995c63d27b1120643e868f0d1a1204270892c890321f4347868d090224b60998b00923b03d4077840c890321f4347869109ba1764272891d125a1c9c037887d09ca176434786c50d1a1a4436683cb2eda277499597cf090214e4834492d8d9e1a3c362868d0d2224b41e5976d2f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x499c4b884171d62402c70683ef034a3f9c25a8e5e921b517c28288bd127e11044a98023013e00bc00d8a3f121a245423a8493262612dc1d897fd12e2105c80583fb1b320614787490d8882517c28288bd127e254c294945f0a0a008c48689611a030e94947490d8c2a1a1c04f809d100e210c68089712f66186c4b586070d362432680c7e3079625aa51fc0c3249e0ff494745058882517c498868901a2033404f809d013628fcbfe89610a0a149c8f786d324ce181c4b586270c2a1a6c8d44505819e033404e809b1a0213bc33e867509a6057c2824d018cf613ba51fd45f0882027c04d8d01147e149cc074a3fa8be25c40118441147d345e06880cd013e026cb744a3f92621a243088d17079628fc4b54d179262254c061802f003624541d7924f2ce134064b8895312621a249d0893e99fb0aec8984441aebe110232cc09b28ad110632c8cfd11620274bd989710046026c1e59457122a24fc20b861111ae1a2c054884d0f6211041f5844299fb026ca2b80cf019a00ac04e953e99f31a1ca074bf7847e171a32cc02301a200bc4b5801b005a00aca1588950cb21754374847f12c218848c14a6f8c36190a480c09f013a509a474c03b0bd25eac3ff870a8f1b081c1514023a8be008a3a1c6c921711a86129825b04b23c8a192c0990036027401682a314de0892011c325112a096412d8253019e030c00d809d005a026c01190350ea60ba410f8f2306363cca011c325112a034406780cd0046030c9ec833d2d221a841744659813a5ff44b085d52f6625aa192c3252ffa19643a1878d0c421f9a471c2f510591f9e068809d013640d417a96c71e6e0d6a3a9c09d01361d4a3c6c659019e030c04e809b05d21d4e17a908c8e870c94afd82070cb215bc7a5874305b208ac04e809b0fce2254480825d0ea61e341b8836120691f9e84886490ade3d2c35486bb062e56849d54743abf629bc9da4659864a1964bfe80d1019e033401180c327b2238c3f346a191c634ba32cc6a11fee0c9431287430dca196485c474381320274474896b112a235c34f822d05da34bc1af836105560c3c103874297d33a6c7144a6f8132027431289568d431a84471c0cf119303341b746a1864a238c35088c92ffa033c04e809b06b21f9c36a8a6e91930c94bfe897111d2033c04e802d013625ac1238be906ba0d6469788d70cfa1b54458859d0c26081c4644be997ee16b45f446a1864a5ff406880cf0d42190c37286210ca51a8606786210ade1a842e58a6fa596521a471d45f112a1a3c01180cd01a2030c06793d9013a026c1ae8d2f067a19fc33c979d1f210c9619288e292af0d7c15448e3a8be2584c08896b01a2033c06680230186027404d93d90a0a232e33c94948fcf172404e809b06ba525c92a441b9b5e16246dd4325864a106c35280c30036585488d441b92c21a1c04e88950baa25acbd989710c1e35844808361112a027404d82f5211a3c54458432588360c9453780cf00360274016809b05ea423411387e70b5a232c4518e230482350a465ca6f0b5a006c0168227064a1754067802d048221d443882151a851f9e00d802d013a026c17a908d044e033c0618957119622a410a8241111e0ba435ecd451a85106e1928a6f019e033432c841b0b5a255c4b588e30d7a1f9c4b3860f06de232c697957111511f9e04f809d0c0e1b1c85c46bd819e0344066809d01361af220dc0cf01a2033404e809b08361af632184ef0cfa141220dc0cf005a091c04f8d57013233f404e841b1aba16a44b386070c3e02a445446598cf2033c066809d013614161b7835c89df027c04e92588837353c2f78d5c864b033c0668d492a220c9432c841b028e535c2e58d491aaa1af4192865912c224fc44a85e1122a59744a985291af10c9604f809b301e352427780d1019e033401180c3013e026c8f7963d0dae141435383250f4f19f44164325819e00b42e583250d0113be04f809b0a3e146c33b867b0b963554b2e86e90d76258444a85e11229106e20d84ef0cb222f404f8d21013233e4017801b076a10c468f465989de35a4353945b1a0113be6a48a6f01a20334017801b0d4e130c3d3853f1ad2150449f87e71a02129425b93130762445432c83d3209a34f404f84ef0f921e5ca258d729a0324c44b08a6f005e006c1da840b073624541f18d8a8fcf1b4c29192671a0225c23d3c0d10186027c04c802f0036026c45e91ed28ae1b241da90b9081624c44a98915090e136c702441b9a92027c04e809b083634b46b18d1b1aca13e43f3441b8836352406687a72c96027c18e8d728f4f352453787a70fcf0334b25809f01361aa418e83291e9619ec28e86bd127d1e9e1be84510b4a033c066809b07861e7c881836f06120ca4a0b8d2b09f2356220dca6f1a4e027c690837d0136345c22b84f9013233e42d287a7083610c48fe8d951a3d1e9e22b87e70f4d35268fe8d489ad30344066975f0a7d35266a48d618136027481a4d49867a027404d903511d224041b18d6c9a5f027404d835f06b134064988961013e00bc00d83b50736105c6c34a6fb01a34046b88d490d4e033c0168d2f0cfa0bd45374d2f97f21a042bb8d2f12e1352606780cd0cee19ec33f85cb1a92026c04e835c9aab033c0668d4986360dba697c09f1b1e2584697965d1b2a24541cb8d849a031a8435e8099019a) (q (ReplayFast.packedGroup 6 0x17645f994ab17252fb60ab8025005619b4339847b26f60cc40c38d468e831a4434791e917ca11c4173801d1aae35840ab8be300c60c2434792ad17ce05a40828025005600c4362862304f62fd40248c030ca216247b98c01037a052c38d8741086e2f7c14a8bed012a07ac376821906f209345fc972917d5358e0c38bff051a2f826b0c68d067a2fc26acc1550245355e88d8d4c9aab1a3403b807902d20964aa14d4f804a00ac33986c50ce241a40e881cd0245351e012802b0ce619c466981c30382048a698c42d18e5334ebe981e097f75f44513448197f612046988cdb19a60f8c66b4d3187a62fde3478691075924b69cd9397055512065fd83d30cde19b434682e5125a192c240833d19865f7c828801f17ed24b65fd8d3107a61a3c34883ad19a912061728d4f004620742408bfb07a624b45fa8d4d2fbe016cbec492d85ca353c011881d1a9e0fec0d9830917f605946a38c55125a05426a8c3452641353e5fd83d30d1e1a441d68cda97f72fec1f88d4587e633ca5fdcbfb1806120467083d719e52fee1f783d919be34c4311848117fa192c5fd8d449a9b1a341a28bf097f73014347866f0d1a0a5414d8bed0c0a2f9c2c4957517f617bc52785e317b5129e34684a69a9300d401093b09a8f1a340b48345199524b61e983fb125a30846998cd6925b0fec83e87070d1e1a3434880e3007601d42f085e304b22c045d8892d299935162408d45184a0fcc5ef4d4589020f4c347868d0d221a0c21d8395072e2ec49ca85e318060fc48b1448187a60b9c044804d00a2350c6a28c3b0902335a6a2c2e507a634c41738089009a350c1f78cef0112006c40e89d718ed350e623828d19e534c669883eb07d233ca699c0572fbd34c61e9868f0d220eb466d83f519ad349e0b481db1a3f0d146364d1b8c6a5d2a68bc013077525b64ad8f3f1eca092c6bd495b92b6094c1268d4692b73c9412c8d5292a72dfc0998adc929b42340e583549293075c2ae49438aae44e249dc1d70abd24e6b3e9692926b58941104933849a094c6a6492b9d6a094c698491184b2093469946bd8a7e345c06f46a19ad6244435086bc924b03ecb91491f89520f5c4de491793f627a450f49119ad6095c12c824d1aa1241630c828e91831a2c9fa48918c365b9431c865291131a94b1c487f81f221d602880888fcf251c1d645ed8a0e5e32111c13312da432a011c02d0036030c06780230d5a088cbfe86210bda21d413d82e910fe223c12087e7043e0cf4bd4487f90ea088c13d8805803600b4402487590ea033c066875306de34ba43ac01b005a087c4a948718c2256fa2f6c0230bb2088c2c189490bda105c30886852b2d202624995628dff0e4cbac422380461bfc2ef887500461bfc2ef809d10125ecc44880c3019e21fc174802d0036088c43885ed013e026410a84171bc52206342904290ff188c04c801b013a00b411286588dff027440497b312b6008c4448685013623ec37f8753206a228c1b092868dff008c444801b005a089435680cf0186026404e823f067a3e4417490030cb30d7c15545ed8056006c2f68143004622f444088bd0bda049446080230d0a5ff449d86110cb2081ca4d46598c4222f401195fb0b4624e41d286fe8bdb033406185ed10fe19640f048f3819a030c0f0487f90fe17b406680c3262a078244fc5272f7121fe2f688c100461a1448b887f113e4f3ca5f487f82660334061862303c223cca9684e1120a486416c94fb0ea623722f6c5ed004621fc440c9350bbe220243fc5ed1182008c43f8911262a4c7449984e71209244604c809b129921fe01186852ffa24ec48889168dff175c48245ed8046247cbfe887f11a2373c68f85ed0bde1a1437f8d26922304cc68d487f9222008c04d88bd0d0a21fc09992f11a36515c4a1487f804621fc2ec89249223008cbfe86ad0d0a006c01695fb040e244410f80990136346c74c87530679244601188bd12564bc4ad2894309c2147c8aa89109a4f1a5436f83611a59247e6938d1f1b9e22f401185ed0bde350c48f85df10fd350e04f809b2f4a210c24d851d0a4e51da696c09f013a026c1ac835d0dae19fc28d4d2b8266432a693c023013a2024bd9895b0bbe2242690c417297925367508e2e92932244bfe88889287008c04e894d2ffa5ecc4a185d11291347e04f80990136375474e4d1b9a36373cbfe80d1019e17bc2f68e350df242cc18382072bf6190a68dc09f0132026c6ea8e1e947f04aca7249618a464c324a9c02310e2177c2ec88a32bf622a2486c685283920269df8022900b087cafd4505868a0cc2220d44f2945008e06680c30882517c4a980230a0a24fc0ee886d117a24c426f8805117a00ac00d8140900b04b4717450589ee517c011844112a6034406680c3013200ac00d809b03ba14fc2948ddb1d46069409d8e308047517c51f8023079625ac40289710a0a0ff448686d70da620b433e859b3025201648686d70da6027c04e809b0c1219f41ad45058a0a28fca2f890d0dae1b2436988bd127e184420b8d1b26360e4c1d289610ad653f43088099013a201440487f10f624db4221820701520aac4584d1b8a0a28fca2f890d0dae1b4c04f802d096a103c0c4882d0cfa166cbbb8f3b12c128fea2f8505121a1b4c45e893f0882254c01180d10186027c04c802f013624541e8848708ea) (ReplayFast.packedGroup 6 0x1a3c3488d570d1e303c9d3829b18e60b9424082bd17da307c3258c2708b61164611948b238d2fb624082bd18e6303c14d82931a92313462b89630c964aec5f68ced08b6339a5f6c455086233724b1ccd50862339215ec29b181e0a4c6a48c730cde188c15e8c1f0c9618144b195911839258e3258c270526188c3378605184a304c34793a70cda0b942f78c17103a306c2e285a9272e258c5fe847b17d9305e61381c5038e305c36d8c22857b038c15e452f93ae05c466542bd8536303c1498d490d1e4e9c030866f05ca188c2978c1f182630643258095008230943028c272b220af460e837b18b605a403b87010f2e1fac99f81b3103a306a62dc68d068a3052297c29b181e0a4c6a48c7302aa1a34173827b189a315c62d843119aa32ac3258cdd0a5e05a41a28cc28a5f17bc15e803b0122018403b87010eae1e4c3f592bb04ca336400a852f1071316e01d809100c21a446728cad0c9633a467682bd18b605a403b87010fd651c40d98c3f03c211fc5fd4c5b8d1a0d146634c578d22029a626c03b052619bc311827b0bd65ecc30293970c96328c6788caf03da0ae41298265233a5eaa053d60b014d303e14d8c7300c21b4417382e50c460aac607809d0122038c01d8481194205a403b870118b6323c3258c572576325c6448c930862116c646845d23be31340de87eb05860b046438c7f038a01b49a94c5b8536303c01d848101c632840b480770e161ee4639868f0d220b9c2168437191a32241c08c81076a322c02d844b185e11dc0d28541296a316a650c68d2a85320603784710536303c01d86230da20aac04e8c7300e21b1417382e517ee194464897d51ee6477c6498c4d089a150c0b789d085370a6c6508ce319020f4c1f68d3319113206671806f194235a414d82951902025404c8c7300c2055434882e50c46350c617803d1a8e007c02b8c891ad611b47b99729192a4b0c6498c7f1aaa06cc22682b921f535ae33786052aea10ac6464d4785ce02ba671cca108e20a6c03881550d220b9c64583e1192a4afc2048d4717f71a3c34897cf0e4e177c5fd4ca19ad20a6c14a8c8105ca09ec647864b18ae120464b82bd19420a5404c86730da2338a6b4c29b052a320404c86730da20b9c172827b016e03ac6478481257e3284671c94d10393286644864b192e3254337866d191617141bc933f19421e64120912d03ce098a639c2e518e6038c632916b181931ce6398ce318ca31c41498d491acb1a3c3488d5780ba0ed26a7c05b0285338e14d8c6498e731cc1728ce29a8f30bc6a1c0530285338e6328c7522d610dc6064c738cde0b94311864b18ae31948b582931a9218146068c712b2210c46394bfd8d1e1a345fe8b9b145e177c5c94ca18d1e1a4464a8c9718fe32242d58253149a0e6c51c4c578902192c347866f0cda1a4417283ad07fa171462b824129fe325464b8c8b18fe0b04129892898af1a3c348801f23b9301616082530e192fb634786d105ce188c8d991b701324ea20aac68f0d1a4ab45f68c05068a061c632868f0d2247a40aa803f0d1a301419e830917da0d140b481870226044400e82e719c6315c650825919b5338e07180af1819315e3468c05067a0c241a2816917da061c0888155020a1b3c347869119c60fc4bcb87010e32350c8aa814f18ae09642c48a3714a213745224d438d1e4e6463d4ce38d1a301419e8309068a05a45f6811302220554631848118aa46f4bcb4cdf944e13745154ca198be472c6294c0597da0554173868f255a321401f8c05004a00ac8d98c6d088e32840b481e1199632a62a0847d13a23322650c691027d30165f68691180a05a409f4c0581b60554012802b05ca00c45f681110d1e4ab4642811318ba30149bd8c6c980b314433686730662330411f8c9d049607a48b94bed8d1a30141a28bed199530f61098ae0980b05a45f6815500e21a3c9568105192200fc600830902ae064462a80bb029641f4383848100f6096467940bb861202ec05a81bb1f6a334418d8ca498031a34a584bed82aa01c4012802b0cda19c414689d72fb20564ac191b293af1a341a28c3693a303ac93f4741851a30da0aac2e7003a1d040448d57004a00ac337866d0d8a0b943118c010ca2274431d80df27c21b1432881550cda19c42e084d493a30b94173801d1aae1d04018866d0ce609044e884a702ae0ccc93d8d4293a30b9401882410d8a188c173801d1aae1d0460086510d1e4ab4012802b13a22fb463f85ad191611b406f89d718c92fb617280310482274431182e7003a355c3a08c0117da32843368673180a0ccc93d8c3d0b5a32941468c30987b337c1468c3c99431a3419e8cc50b5a32725f6c03104821b143288169004a00ac336867108da037c0ae84d303a6353c0e6924118a232746608c5d03d209348b949d185ca00c412086c50c460b9c00e8d570e82300432880890d1e4ab4012802b0cda19c44e8846d07fe037cbe9815d09a6353c9208c85198616245f649d185ce00746ab874113a2301600e818322a231b2600c01d01120094015866d0ce2100423d80df02aa13525fecbfd0b5616b46714bfd995216a46504bed8d1e1a343488a4d2eda0934652474185ce0b943a08bfd09022f943258c051806358434792ad17ce00746ab8033004a00ac3468691238e30045f683b317ea16245cb8a2d0db6))) (q (ReplayFast.packedGroup 6 0x16a46dd841b07b24cfc24785e4995757340444ca980f6094c12c8db119474b2c6d74c97863636da649c3ff10e9323e04a9278991b0d446d54c8ba39e36da644c2511b8d321e2b18dc683e316bc22c913d0e920ef400a81f0990303b4160824f07c224a263fd26918fb008c6e34c5d8a22425a38ac0f71b590d1e8e38dac84530acc03282290e2a43f40f381ed0fbe09ec6d98633068e0d442f5834f2ab530162d58c5d180931ce8df8dac98c7119403785ab04a20acc9a98db30e8a1d3c40786330bd655d2630cda90992371262fc52d08ed3176001800d220d1c3604b84490e19316e6d4936723491fe66208db68faf09546d7456398b6158c3eb94a68ac7158c3ebc25b04ae33dc6db8daf239e36b22b1cc5b0b520f7c15b80ed0896019c60382e118ba0ef43cf913d0ffa1f7c3db85e50bce158cbb38477207a20c442187f90fae44fc1b3852d21c5317615b80ed18b60b842d483df0896019c00783c10f3e44f43fe87df0f6e44fc2f3976708ee0d9c296913a98b716a41ef844b0ed644f41e04c599b860f8c6e34c579b6e31360c18c4999ee31161f28dc2988336b48fc8181023236ac0db8db92cc24d9261fc4c918671b6c6e24c31830636da615c5af06f211641e14c27abb64cecacf49db93b6362c1f08fec93b70f541ed8d9c9397276cb1195e909da139c4e54c238dbe1a54aec4c218c32264260fc4e509d62e9260ecb6709ba2d5a60dd4a114893066108979f041e2bbc57a92d315cd305e26084c70df930567758d3502de39b2609c16f02e2385a608d23f2949303e33884d297fb126c269415582aa170416a824508da2ff474a8962929b0d7c4a64c0d889a27425fec1550a7a415a5fdc0a723212fb65ae813315a9263e4c7975094bf133434049d7ad424c824c6c15d0321258e0b293fc92a7254c095812d14bd254e4c68133131124b674c8e2490334da472a47418e82397c2188dc08e8310dc2158dbe82ab170416a846d14de0b542e0846d2e5207fc3048642814f029c0aa8d4d17ca358c0538bf102ab05543468741068a062c6168815851a31da3a0cccb0e8205560aa869105ce4904bb7818518d91a0e19e8c37051a3002297c741199512061e4970883df1a3c8ed416b9a9a057c6b040bb80420f42053c0bb0d1a05ac1a280a700e2055434881ef0902350c0c6448182fa30b20f7c0bb0d1a05ac19e834500e20494bfd40bb8d1a05ac1a280a7052a02640aa867305ce060405d81d703de423214dc09519f907be36786c50ce2068c74594632ad102ee0b5868d068a06040c3833d0612029c14a829b04f602ec6218c33185207aca2181b3038a4e0461c871b225a529205dc16b0d1a0d140c0833d061205a40538295053609ec1468cb118aa07ac08380bb02961c6c8969443038a5294668416b814e026414d81550d220b9c1728c6d1a8612044eb91f318a2077c297816b08fe07ba0b5c54102d600fc36786c51992332c2ad89d126ee112c0378cc48a5f15040b5803f088e11f466489d1199512060b48c6d014e026414d803f05ce0b9424091df0386332c2238ca903c112063488155014e350c0388190857b007c05741ef8d1e1a4466683ad2732330a053c0a7182a07bc604828d184107be34691751819029e0f7829b08e2188c3688207055610dc216881505ce14bc24081ef01d60a6c01f8077086e1c0431186d1040e0aac03081550d1a1a4405382bd028645d402d8c70857b07bc216829b086e11c431186d1040e0aac362869118761a0c61f40a781221a440d282bd1a623164638885f06a20e0463c8c6f014e11340df85ff0fd60b0c63e42bd857a0a3463142bd813a0d440e094b5057a068a40ac6c50d22188c6618cc70d070e0405385ff0ca114be173868d02d20d143488d27027e275c0b58c6d038631420f7c68d0d2207bc0b48345027e14ba0f7c4810c461b4414d820705560274346869105ce07bc1a28bfb027e275a0f7c6230da20a6c10382ab02aa1a4417381ef024a24b40a1805b18ea31c463d868f0d1a1a4412c85892732294451b8a0508fe4c1c34786831032280c52285890b0e2052496c18702f2254c34881430032016c49649538cda19cc198977318a230546608c9d01c60c2cae2492d8d9e1b140e2935303c211f460f855b08ce258a0f7c4810c461b4414d82070556018433982e705ca07bc6208c090c960244071977f18921c0461692bb188a116c4968c2b03721fac16182c1187230c40e2806d26d60782496d2bb06a2538a0f7c4810c461b4414d82070556027403881550d1a0b9c5f68bfb067a303caf0864b0902188c368829b040e0aac04e866f0cda1a4417382e5103a1714496895308f646dc0f782590496329a4a9c66f0cda17143488bfd12a633d467085af194d303e04e82e705ca5cf25fdc691182a333412c81a503de2fec6368c5d0382334a5f6c09d183e069463a8c6106a207040d194b519920af6367866d0ce61b143468671067a4a8419b8e8b235d0a6e24082bd0536303c1498d490c462fb462d868f0d22355c0b48c1301d611c40388c19008210ac9c98c1d0e02305c234840f184a108cbd993972852304460d81ed05724a5a60bc7970cde18146139575089e499460d4bed857a0a6c60782931a9231cc03881550d220b9c6b2843728e230ec0d28c5f19b652d4bac8bfa857b0a6c60782931a92) (q (ReplayFast.packedGroup 6 0x1cfe6d882bf1b720acc6da802b0e7e00949bd8dac8e7f36c41608dc908d236fc2368dbd06fa11bc6e2802519d2370415c8db3057e36e405f810506a236aca10872d227a32bc39f4ce9858237240fe846319d13c3e23485fb084531060df8c41063a36e275ad18d198d30362a18c0c903716ac160825304661d3c3dc881a9d6317bc6d94ea3889e116422a8dc11b7a36fc04f881c91cf093c4734ea182d2078a74ec2d71d3707f41b74e998596453a745c8111b6d397e18592ab046d395688194169c530fe46e34e0d84a6371a702c0eb1bc533261ea926483fb378c6e381fd1b62094c6d681c3038207146d48dab1b720c2c6648e0522e61c8483e800722061c1c70685a5046d388e12982c11809387e369865a9c2f03a46f142e3856e0b8a706c07500f603ac1f983e71b8236ec8288dbc9c0b070c0e08da9224236aa6f1c41b19ed376e3258dc083fb106c0fe4dd5992e36e20feccf7199207f2671c3fb1b8d07f66d681c51b72071c6e281fd19c6334a0fecdad038a07040fe81fb06b930c6618911a99c7370c6718dc5038e36b2671d7291b7a036411f845719c605946d44dcf839e5ac26cccdaf04b2371a671c1b301b2090411f97290b4a0c246de8dc702a20f8c66cc7230f420f02664cdad03864d9a631c00f1b660f0c2d2939a98bf5dcc04a8db298230c2411f480f80de008c06f9353055e0b4c1648db31b6236d40f68d9904661d3c407925d0bde318c6df481b8582094c223846b08be11946e28dc11b7e0fe40758c5f0e19123e6b28db487bf0c240388067089603ac1ef87010e0a1e5c88e848f103636a411a8db106364e6c6dc848d1b6508d61f382530b5a08d240dc07107be1c043cb848f08e20f9c1dc831f1b621034129970087bf0f8407581692f3201f4bcb8db504a636bc6d881f321ee0c7c1ef8da8891f112c67b85a523290f7e07582c707be008c036816908960c2418d8321062e09046dc85a503764abc6dd848f1b5e5e5c38087970e32206c009814a891f06ec6048ce700ba087c0828293053636ca246c1bb19e1106e0248dac849b03f48ef4049982201246de824d1b8e008c0348cc91b82413c6dd83791b6e473c830801f003a204420d848d2d32123c6e4448d847a5a5220dcdb720c2007c6e380491b7a33246e0904f239e106c0c5824d2ee6123412195ff19c530466db8c11009236f41268dc7004601a48e78daf04ae33646da8dc1058e5a52024c24d1b8e01246db818b239e36bc12b8db5091a0c849464c11849a32b48e240499b6e371c126806901ee01246e281c7004611ac06f82d5235e062c04684010ca901260248c1099a71b6c6e44c8b88025e8c8244049849a11b40249728982337241268dcf0db636e2126cdb11b8e03dc6088dc91baa36d466991eb011a446c6d783d300a209346454dd599a637546de8dc704a203dc046937307a60ffc6d78c8b883650c2608cdb11b8e03dc6088db51baa36f46458cd3011a4dcc1ff841b2b3a338a6eaccd31b8e09446e18cc91b82413c6dd837907c616b415993731b5e07a49214c119b62375418480691b8e008c16580f72176192c13d8dc1199236f42368c8b26f633f48ef8db31b7207046d481ed182137560348dc700460b2c8e28da92176192c13d8dc1199236f42368c8b26f633f46d98db9038207b41858c11982236aa6e7cdb705a60c6ca2090609a4f0f4c1f983d106fe36ea645c46d01ee01a404e93f905a236e406f91df057e07046d48dab061641b43909103191607a469382309b33008c2d685ab1b7a485c6e44c8b991636ba6bccdc9089e03b42d282af079630fc6d48063037636546d882cd1b664e3c3ef86330bde1b6c6df8dc51af2415a6cac1bb00c60c2c6c7913f225e1d2400882389b1f002c00691289af30f341308d731b92169404a82af0192132429985111b5236ac03181b51af236d4b4f960b1b8217ac07693c09b0f4aec6d64d79855e0b1c1648db11b7207b418582390e3e41b26b9cdc908b211546de8dbf2f6655d26b5cda9065236e238acd6b0e2a33da6b5c5c11b7a371c070803f07ce096403c87091aca1db46da8d69856209f41704d6581fa36b26b1cc09089611346de8c171b8935860b38da89aaf0ac413e82628b3f06f40dc8da91b5636b48f8859f19ed35563cb8c97205a40746de85a51a9b31141e04d499b6e45dc6d74d478b56371a699c013002a053438f82329a631e743cf907d2206053400882329a4f09346e34cfd80d203e406f4cf1812a0aec89f4ced830236da674c2b3057236d48dd8db299cf480c9a34ce59b6e0c7c6d4473f877a17962d68dc68b3f32bc6da80ed04aa00fc03c87010f2e167c6d88c810e7d167e6578db501da095401f80790e121db438087970b3e16942f2873f9b9211a4a258dbe8bcb36d412a80ed056e4e6c170827d1b65167e8cc8dbf08d217946e4421981ee46fc67b8caf04aa00fc66a4049805a07cc6d7871503f6007c0448dc703fe0ffc2cf841b19c646bc6dd80491b66079c672827b04321cfc3ab8dad038a52946dc4ce583e607ec00f87150112371c0ff83ff0b3e106c8f08ce39b6636bc6da82a304fa095c4f84cdd838a46d266cc259199233da66ac0eb00f1332607b83b908e23324202808d19a7062c6db4cc980a241846db4cc781da11da657c3dd1b8532b618f8db68bcb0f8422c83c0891f) (ReplayFast.packedGroup 6 0x1c223846b08ca117c6e28dbf1b8206f404b8e05225d001e00e871f000e370411c954b19ed08e611c8db51c2e04746e19367066a41f43838dc707f65e6211cc0071b8200cc38f83d1004a00ac0fe826302023a648db8d72800f00cc38f83d10b4a04741618e051b86106c67b872d066a4d9c1fb8db50e4241f42fe91030e0e36c403b800704711cb66e1811d066a41f49b383f70e0e30c238fc11d07a61c7c83e8707083633dc3968db10bfa36d49b38c3098931d1c6dd4c319c2e5e646e3478387fa4d9c6e3910b1b750e3608e80311812113c2268dc91b8a4d6479d82f918ba0e3409145fd806207f413182c70bf91cb620d8cf70e3e41f4383872122060f4c16187810e5a36d405c82628e5b0f4c1618e0d0e5a01e23c0c24f11ce1cb600382308e3f36b40248cf7066b04746d4810526ce053a131c11d1b52018c16181050066098c16582c705920b146e48db11b7236cc0dd8095066a44fc7028dc10e3e371c2d59417220610043908cf726ce4a9238fc3d10b4a505420cc71f282d098e012802b03fa098a0f8c02b03fa07c46da84191b620da4315cd65235d17f67518dc90b82090220cc369023a36a418581ed03e236d40dd809500c60b0c0828025005607f419a875b227e09a43158dc90596098e6b280de83e304746d481bb012a018c161810504c636fc0f88db106160cd489f844908a636b46e092bb1b8907c60f8836988d611b46698dc483e330240f88dab023e04843fc82631b7e0254019803107a230c41e9845506d23724184935884c707c46d58121023e02540198031181211941318db10ff20f4461883d30e5a0da608e8da903760b0c08294150e361c8483e912d0f061c1c1b48dad009233dc20c826904ce001c16e8078883317ac31593271b91098e08e8da903760b0c08281ed06160cd43ad878104c60da416e90ff0e9641f4a0a41f1823a36a40dd836104c204140f8819909ee17f46d884191b7e425c2f58c89211d1066082811d1b5206ec0f881990586025427b85fd1b620c2c0f6912f20da10648ad46f188d611946e284f91b7d17f604a82c3023a36a40dd8063032e1bc48e8907d271e1f7c01885fd1b9230c42d290571b7e17bc3194c31823a36a40dd873185860414018912f0e5b0c2412145fd85aa17042fe46f1823a00c4378935905f2540a378cdc908aa415c6df41f1823a36a40dd8261012a018c16180330e5a1cbc382871d23a207c46d886f105aa37242278dc10e6241448248dbb14bf33dc3a3d2b31b8d1cc616a8d728de3111c08e8da9004a00ac01881fd01be17f42e08dc9089e31ca2fec247061241b20f8c7310f061d74396874903da0c2ca52823105ba480208ec2c3020a00cc6048119023604746d580930bfa31240f88dc905960b546da8db11c2e01943788dbd0992371452f8dbf2842114c88b46f18bfa07c46e482d51b621bc41688db303da0b0c00e80c9059636d43a385e504651d1e1278c3119ed1bc62fe81f11b920b546d88065023236ac1688db303da0b2c6da8e171892037404982c3020a00cc3a38749225a1cac89f8269033211442f586f083e317f40f88db502320b24162811b06b91bc627b84291b7d07c608e811b006230240f88db10de236f43fc816304851bc60f88db11c2e388c67b91151b6e04646d5811b023a0b0c018831f0de2090a88ac25b1b8d388e2fe80c9003a30c20f8cc891c2e07c46e2845b1bc6312471191079b8e42761fd8dc29c47388c6e341f1a13a385c6f18c4900ca04646d58093058644fc2648dbd188a07c2624c5fd01ba032408c8dab0586009401580b5037206dc6e28dad1b7249a4024937b05a6372467b8db51b62093c2648dbd188a24a23acccaf125233da2fec1fd0bfa36e40b1836e8e7f3c3c6e345fd823236ac0828c49220e1cbc2fe846f08d244a46e245fda20e1cbc62490fb023236ac1b0873f1b62047408d802b006230243ac85a5253e36f46e38f0f222a17f46d95115836e0b0c082803303da323c3a2819908a21d1c27b8dbf225a10a42f582689e1f07f412882531b6a33f467b45fda11a17f4ab147598066312488a90fb023236ac39f8db102360474787864300ca30242f584cb0d0217f43ac5115989243ec08c8dab0e7e36c4019811b023a3c3c883872f020a371488a9129a84236fa88acdab084601942f585ff0eb31d646d94f0f981244546e2845708a636f46df8a5f9e1e297a88acc09099236f488a84511b7d4456a0884cb0d01441e62490fb023236ac0db873f1b62019404982c3004a00ac0fe91d1088e037c8838dc5222a112c2648dbca22b312408c8dab036e024c161873f1b62019487d91d1005600940fe844718e6037a883c44d18e543ee012802b03fa038470280df08c63702624c025005607f46e48c4901c2381406f8dc108c230ca624cdc9023236ac0db873f1b62019404982c3213a44fc89e8159187e36f461593891b760f4cb8c8c48a13b046c08c845b08b2371484e8dbca11b50d413c473f995a1cfa3fcc5bb0b861a02378cc091e46372422c85a50126371c1f387f90de1400e01882409e7700c49ac85fb2d191cfe018823e85871cfc1578031047e1cfc79d8dc9058637527f3c15320fe512a7f1c2f902320ca46744fb5906a36a279dc02b055e009439f8033003a00c460495cb093e0904791c5b92bad33a6a1a90ad06b9)))) (q (q (ReplayFast.packedGroup 6 0x207406f8dbd08ba054c1be8dbe8473018480e8ecd1b6636bc04a82bb007e449a114c7972895054e1f3933e823b07f403687090eda1c04030802301be46bc16a82d31b6a37246dc8e1704b64b141b382e28093040474c400fa82636e2003c0071b7a08e46d5800f08ae11442258dc51b7e3704288904d1b59003e012802b03fa003c6e2811d02a6372423780df18e636b40038dbd068e36c4657802b004a054c6e4800f1b8a3dcc6da8229009233dc2f290d48453054c6e483471b62003c6e28025005636b40248f7319ee093c6da41539b5a08a408e800f1b8a009411c8dab02a636d48f38dc1068e36c416180071b7a16bc015804926ee32bc67b846723564e241258dbf0f3e36bc3ef82931d6218ca114c11d001e371401282391b56054c6da91e71b82001c6de83471b6208a41618dad00921d620a9c0071b7a0d1c6d8800f1b8a0474012802b1b5a01248e38cf71902370208ec3471b62001c6de811d1b520b0c1c68153078637242d78d951b720b241678db51b66322464387451b821d3c3d0938b185636fc8228dba82a703741a38db1001e37140038dbd023a36a408280b51c0a385c6e08db505c20b2c16281531b9236cc39085af1ca90f0e1a38db1023a36a4161810505ae0b446dc8db303760c2c8e0438d868e36c40078dc5047236ac08e8da9058604142888dbf012e0e341e18dc905ae36e40dd91a287870e3411c8dab001e37142888dbf09ee0d1c6d880071b7a04746d482c30b5e36548dc8db90bde0b3c6d9438d81ba003c6e2811d1b52041405a8e051c2e37046da82e105960b140a98dc91b661c6c3d283c2868f36b40248cf7071a169408e8da900c60d1c1638db51c2e0b0c1668db3012a0b4c6dc81bb227e44f40038d4d1b790f0e11c8dab000e36f427b8511106e36fa1c6c347058e36d470b811d1b520b4c6dc81bb059a36cc04a8730868f0d1c0038dbd023a36a40828031083633dc1f090030b4a0f043ce907d047e0c24a0a8dd4868f003c6e2802500560d1c6e04229804a00ac0fe80e11c0a037c2308dc0801f00c41c68db1001e0b4c608838d1b62003c169811d1b5206f411c8dab05860414114912f012a098a114c0310451003e1c68db1006210640078e171b6a0b1c114c2290b4a0902007cdb90b7a001c6de8105023a36a420c905d0e461e8438e838d1b6206f411c8dab023e018c1618031225e33c40078db307860b342d29321048d16f60038dbd020a04746d4841920ba1c8c3d0871d071a36c40de8063058616f48978cf118c516f611c8dab0242302470b8db5058e5e542d2822888330e346d88309023a001c29382391b560484018947d04850e3608e8da9071a0c2c2fe8db8871b16f46da80071b7a0e346e485af083204746d481bd058604141148d8f225d17f62de8db5000e36f41c68dc90b5e10640fe9248883304746d48105058a0b246d98db90616106482e438d871a17f23c1c1690e5b46d46d6438d847236ac0198095012e36cc1c68dbe8bfb16f46da82cb21f604746d481bd05860414897830906163a746dc45bd8b7a378a19ac5af19120cd22dece17023a36a40de80071b7a0b0c12784298bca0cd21c6c4690bfe06842144335a58e5da41e14239823a065cb8180072e8d08a60038dbd023a36a40828025005607f40708e0501be3704230845d1b8a20d46df41f188be3702003c41b19ee08e42d28007023a36a41618025005607c46d8830b1b7208a405a81bd036a05246e28dad1b5611ac1a8937b1b6636d40f6824f04664474380838c845307c46d8841b19ee3834019802b004a007408e8da9000e0c2c6dc82c30472169419a841b19ee17f40fe82291b6a572c40e8dc11c0a323c6d983512a0508a611c82290b6e16f4019801d004a00ac0188c092a1508a61618e17066a08e42d2841b19ee093c6478db3023a36a4003830b1b7237241148093191917f616482cf1b6a36cc70b824f191d07c600383090062459cbb9823f1b6a36cc1698e1703e236e219acde3023a17f49b383348bfb111c0038309005600c40fe85fd0192371c12d82531b6a46bc6d845fd847e17f219ac33501720e36883807c866b02f408e8da9020a465a170c11d1b52009401581fd0e5908e608e8da9020a00cc11c83d105c237042008cf726ce0cd405e80b9029a44243c14335806608e41e882e11b82100467b83fd1b76010408e93671b8e0f4c6d48105004a00ac0fe838d1b8a06f40a6833520fa0384074870701be36d403d82c704a636c21c6c2e11b8208e4003811d1b52009401581fd071a36d4396d26b020236e48d7830b1b610e36019823907a20b846e0840119ee371c08e8da9004a00ac0fe8e1704b60cd40dd8dad1b7246fc934880f1b910b86019823907a204746d482c3004a00ac20d8cf726ce0e340dd81b51b5a36e46d5937b1b6a0d441708db28e3f10aca0c8dbe85c333dc70283d3180e371cbcc825b0e121db4bbc82e10c32481a1c6c0330472047420d8cf726ce38141e883d31b520b0c082814d066a4d5483e8dbf0e0e0e3403e85fd9c1a36c219ac03304720f441e9811d1b520b0c0828335029a444483e800311a50cd608e936684c70d446d94239800e0c2408e8da90586041401880dd0196111c235846508be091c6e28dbf1b8236c40de80971c0a0c2c6dc8db7222205a49b28dac800f04746d482c3020a) (q (ReplayFast.packedGroup 6 0x17fc014960a846b02dc08e8db10566106c67b824f1c2e0f8422585e50dd5047611a82d5016e56b411a80b7083633dc08e9115055e0b546e482cd1b660b4c6dc824707a6037470b841b19ee001c15382c10e0201f46db8dad10224d9a160c0951c2e106c67b806103fa1d5c3c987eb037e06dc6d68dc51b56154c29f8269203613dc00a88391b7d0a9e16a8dc908b6361c6e24247883633dc70b83d3012a018400385eb0bde36fcadb8dbb008201e43808db71b5a20446d481bb0fd61164aba8dbc823b08d41668db305aa372405b8e17083633dc6e3825b023a36bc9048d690bd617bc3b58dbf0e0a56dc9598dba823b02dc11a82d51b92371c20d8cf704b60b34036800703e60474ba28dbb07e6091c6d692bb035d091ebd9932d145e16a46de411d83e602dc20d8cf704b608d41668db305aa372415780dd019e01b40038dbf0bde04749598dbb00ba00dc1bf83851b7a182c1f38a30846b01b40fe82351b8244d46df82a7048e36f2153c2351b8201b40fe845f054d091e11a8dc100da07f41238dc508c20a9e63e80de848f08d46e0806d1b8e02dc20d8cf703fa008c06f84631b9216a415b883d045308a46db423580da02dc16c841b19ee07f46e3802304b60fe406f82350e4236f42b18dc90b3e11bc23482471b8a36fc184862b19ca3f9ca2580050f421c2c05c42359b8e02dc23882d9046a36f42e08654846b1694223841b19ee0fe405b8e1703fa158c6e484691b7e466489e87a10f6e1c2c66397990a823a846d640b79b6a02dc6e34229988206f46d441f1858a22e20a9d77321ee0aaa05cc3e119a902de20d8cf7004602dc2d287a5017236c42de93970f3e36bc01f81531b7a16a41f38dc900f211a438082291b7d054e20d8cf70bfa07c205cc0b7004607f42d585ad1b9236f416582a6816f106c67b80b900da36c4129888b017202dc0a981fd0e59054e354806f00da232c03583330b9236f420d8cf707be376a05bc0b9016e035474d40b7883633dc0368db104a601ac05b8db9057e0e3205cc023083633dc00381fd181208d405c825304b236c46d78db7235e43dc0f98321063e45dc2238317016e339c6dd81531b7a1e0c95741539b7237242358c32817308d46e48023083633dc0fe82c102a636c42e480b9236e037c6d982e105921d146dc911d0e0216fc20d909d19ed054e16082351b92008c20d8cf7000e07f48d783cf1b7a1eb41f383d51b8211742308dbf1b8a0df40a987a10e161db487b8daf007e0c5403d80b702d2059a3b6c41b19ee0df40a987a10e160f9c01181fd0d521db43c1807a87ab106c67b83e70046001c6048e05062a36bc87b81f30d52339c6dd83d500821e843858cd48583008c20d8cf703fa0b046d885bd058e4e5c6d7879f062a36f440e85fd1b811e7e20d8cf7000e02dc7458dac8e1b1bf41204315883633dc1f3803f088e0c52160c2351b92008c20d8cf703fa0b0405c91b701be36cc17082c90e8a36e488e87010e1a36f422c82c28e1b106c67b8d27083633dc2dfc07d187e4d9a05cc2c10046106c67b81fd01ba111c05c82c31b7a207423584651b8237146df83f90e1a206c0dc81bf03da36ac1318db885870f9c37540b9883633dc00381fd016e0b0c05c879f02d2440c92f8166846b008c20d8cf703fa01241658dc101be3814223846d08d211bc6de8dbf1b8a466404b879f227a440c2df87a5257200fc6d79397046a36c23d2c41b19ee094c12c8db1272e36ba2dfc1fd004601246e0841b19ee11a46df846d1b7a46643d0870b0f3e440c89e809708de371422383f91c0a0b2c11a8db10b7e1db43c180768edb106c67b800718120014020803f1b7636bc87b81f319ce0c241938fb4846b106c67b81fd270608d49248db88eb3014488d40bb81124cf405d473181f6322a1eac44b07aa489a2cfc2d91b9211a46df846f1b8a32bc1be809700ce381422381f303f636bc6d982b1223218ac2cf47219b6a385c23684651b9236fc12081f303f636bc6d9825726b918ae0de81bf1ad517f60a88dc5089a38149cb8daf007e371c1fc825900f21c2c3dc84770a86370a0a8c1fd08d605441638d65281505466e183f7181236d42648c171b524d9c61887010e32090c120830905a605440dd8db88b7b07f43154239800e08e46d488111b5908e638087570b7a36e438c81bb290603840648239048e358c63945bd81924e346d7831b048e40740f38d571b65106601f80e100f236b412a80fd1b690f0e12782b31c2e001c0fe87050e9201f43c0816926ce0c240b343bd9c2e11da1c6cda90376316a1a3c5710b4102e66d68ced0046385c6da8e051b8207f403882e1103a36f41f380e100d63a646e485a9239236b4126800702ce421c35584cf08f219ec2e289c2816f4d9c6d480231c2e36d47028dc103fa01c4170881d1b7a0f9c05c80b5016e0d1c6e291c908c201b46d88f0f0b5a34cc69883bc868f4d9c6d480231c2e36d47028dc103fa01c4170881d1b7a0f9c05c80b5068e0b0c1e0806d0b5a36c21a3c3e70f3a1e8483e870b02a23444184800519510b8667b8e171b6a0b2c16382c51b9236c46d985ab04a61d143a787a105c236f41f3938885c333dc70b8db5059637241648db9187e36a49b38e171b6a0b1c6d882c91b72094c1658dc90b5602d472f42c383fa03847028dc10046385c6da8e991b92) (ReplayFast.packedGroup 6 0x106c67b824f047e36c205bc029083633dc1618c728017000c0048da91b72106c67b8255001636c418588768017317c001cdb9005202dc6d88229020636ec6398007012a36cc0fd80971b7e00a406297451b5e002c0018309001236a408e8db502961c0438c94148297106c67b8255005203847148078820700a42478229001600246d481bb005231cc16c8309001236a4014841b19ee11c41f68103046a1c640a58169046e1c2c3dc8cc70a82077a11bc41b14bd08d620d8cf70e021d1a114c0091b5206ec01480e1083633dc03087eb0e0208d408e8229189236d211acc73005108a60048da90376106c67b802901c203140618007181204746da8db7062e0c840f68daf007e0954714919283db07cc673411d9aca00a205bc00904563422004c0291aca370c20d8cf719c600246de84c91b8a370c20d8cf71b6a02dc6d8802901c20f0c3db811d1b8211342a18476823b00a407f8dac801336d405b8db10566106c67b824f00121c043cb911d18b217941198015077d002620d8cf71b6a02dc6d8824f0052038400381fd0012059c0b48c5700f9002620d8cf71b6a02dc6d8824f0052038406280c3000e302418486ab001237142618dc307ca106403c807d1b5e0104153907119ce36ea004c2b3083633dc127802908ae36b48df8caf01721e0400492990e9d02de00381fd016e32b40b340b780520324604815f016e36f426284cd284502de0af81691b6a00a407080c9083633dc05b87012f0e328a05bc15f02d236d401480e10192106c67b80070f2e36dc4088c4d2596040ca258daf1b7e0954bc382390b4a0f04a4684591b763724adb87150bfe36ca014c0291b7a07b405b846b0452371205bc2c11b7207b411a80291b7a01bc20d8cf7016e04746d8824f03fa091c6d481b5037a36ac6e2809b24d208dc6e44247848e370411a80291b7a04746d880b7083633dc2648dc31b8a0fdc2a183c30f6e0ef2160c1ed00520b046de41ed848e370411a80291b7a01bc05b811d1b620acc20d8cf7049e385c00381fd03da36cc1668dbb00820fb416191930e02025c006911d1b7e08c4232830926a636e41858db71b5247e46d642cd83da36cc04e82471b8208d40148dbd00de02dc08e8db10566106c67b8e1700c207f41bf82cd227e025c6df846526a6037c6dc82d11b9235e408e8db11a8e06a2166c1ed1b6602741238dc1005236f403780b703fa0b3417083d126a6037c6dc82d11af10b863a4841b19ee018405b8e17046a04746d882b3005236f42328dbf012e1c3c395824f01ba07b46d981fd05c236e41b7830906a208c46d580110de20662170c02906d236f20f6c2471b8208d40148dbd016e04746d882b3083633dc1278e1700c202540f68c8f271e44fc2d2875d0e0a0b0c6dd837f059a4cb4a148dbf1b9217bc13442cd883633dc05b811d1b620f4c1e142c380820fb466a4247846a00a46de806f016e04746d882b3083633dc1278e1700c207f422f82471b8e008c06f82d11b660254161913f191e1c142d292b320a236ea161c247005236f4037845f03fa371c01180df05ae0b0a123cdc7048e36fc04b8dc9005236f422f8235016e04746d882b3083633dc1278e1700c207f42d5880f1b720b0c962884106c61d9c17142c39b720b060dd81bf18c1091e6e48235005236f405b811d1b620acc20d8cf7049e385c1238db905824cb41e98dc7071a301426481bf1b890b062d2811d005236f405b8dc9048e36e411a8db10566106c67b824f1c2e36546d484c91b8637140df8dc707f63012153c00703fa05a40b383191b6d091e0148dbd08be08d420d8cf7016e04746d8824f03fa08de4078dc6846b00a46de806f016e04746d882b3083633dc1278e1703fa111c11a838d26ce36e49a98db3046e370412382a71b9241446dd804100ea1c046e3911d0b561d1211bc2371b8a02dc08e8db10566385c20d8cf7049e08d41c68db9005236f4037844f089237246df809f24d10a9e0fe80291b7a01bc1238447016e04746d882b31c2e106c67b824f046a0e346dc93531ae5091e11b8dc5016e04746d882b31c2e106c67b824f046a0e346dc80291b7a01bc63f4237816e04746d882b31c2e106c67b824f046a0e346dc80291b7a01bc0fe844d08b6114c6e08dc91b7e0b5c89a4235805236f4037841b19ee02dc08e8db1049e001c0fe8c09046a059c18484c50992370c6e2844d08b6114c6e08dc91b7e371c63e8387226a0fec1688db321fe447438088e7256600e46dd96a115a2414211acdb7030236b2014c235017a00a20a4c309000e07f40b481491ac108d620d8cf7016e385c08e8db10566093c2f282c31b8d00a6014806b046e114411a8dbe846f02dc08e8db10566106c67b824f1c2e10a211ac2351b82106c67b81fd226a311405b811d1b620acc20d8cf7049e385c4948dc91b8e0b442d68db30e8a1d3c88e87a10e020efc00488e680530ee405b811d1b620acc20d8cf7049e385c6d480290b4a091c6e48dc700460f9c16184571b8a08dc6dc9269290a522211bc24f061608dc3a5911d20fa1c04a0a800511cd091e05b811d1b620acc70b8246805302dc08e8db10566385c0148dc9048f116419a4029846a370405b811d1b620acc20d8cf7049e385c0fe8dc70b5a0f9c0d4883d107636fc6e28dad005236cc3a2911d0e024d9c03e4029af5a))) (q (q (ReplayFast.packedGroup 6 0x1ba486388210f7e3b2c578851f0abd01f629c807d0a662bc203ec8d1126611f44668a5f236611fc56f89cf15d60e544ec975f160e01f429386e91d961ef4812915728ed297e49989cf15d611fc238975f14d22b7c1ca8b070d0a4fd24e7c6911266153424984b707265d7c58389330a9a11c434286e9139d2766499847f15be1534238975f160e1a1437484e115d6124c34884b70726273e9fa8bd514d124ce03e86e90ca211bc313975f160e1a1403e85270dd22334468853928ee210c32d91b32be2201a495d5f12a8924a6aa38ad280fb188457f86870c461b54369860d0a4e14cc03e8af0906f475432a407d95a6201c42194a31586481c35588cd11a20d8417a835506ae42b40cb833700fa046441b8aea845f08bc7ff4923a7f648da488c1330961239e09981aa91a71a9c26a488ba0f6059a05dc40108be03ec03482c72ed602ec655801b0d4e4dec8e3970d09a5220e2b686290b650a46054903105212106343868916f920f61af82ac907718644034839acde196a41bc6910d56124c95397b7096e08049064835a58251c240dc55b2bba157a408c4d50222599a407c6a52c291c36198833305a61c323efc68925f11f5e2499313096e016c1d88033070a0dfc26784d503a205f40b38f6928050c3e869830e8f4b1a643cfc68522c90d1e30e83468f27084c3c1c68b0f761b0c3f987792ff2163a3c0c06300c205d23b6c4eb25e91dae27595bc860b0e4c09283048ecf211c370474d89ce4bd23a5c0290b8d1d2624a963e8e8f0884112862323011d168fb92588e7f204c19e472da056554a322c6490c891c8633e82f905ee4fbca32471f854e1604858941a8e2b174434b91448e074ff49f9816326dd1bc6050827f1e551bae064929a8c574e543158395145918ae1cd93948c17182c09681331345182e4e7812b15d117f607880b08bcb415c2de84068b7f09642c4807b0e060e722dec45d0841167e0cb852709f214744ce456386be09ccbff92ce891f4764b6383548853044c0e081a288371ba4491441983be3baa1efc6190c2a2a721eac61915410f0e2349424877f013c04543bd8c3e09cc32c438f871e109a1c6c6e926650da630793ac866b1a2c821424b866a3dbc7a7824b1b4d0cd64998d5d04b23ca2190c321122224aa190cec51a82092c76743158c365ebcbd990572879056e0ad82f52a350b8e31a888285c318e493142cd8cc24be2161c6cb0dae5fb2160c579079a1712153c0331ed5098e096812b15c5091e4ec97da8473027c2339374800f001c6fb8de704fa37c211bce83046e38640b88d1c846f05bc0b68d0a846b5a643024233a02e3f6c36d9012846336846d286db1b0508be4ed83ed1b2508a630d930b2f12180a10cc06d03d907f630c952683d318942d041518cea19dc854414ba9265d920a4d07328d1047630e827727de49da081d04f23d6196a05fc61f04e6182203ec6892c3100a633e8675065d003e43096cc801b11340df87ea80170b5c9bc40098226068a003c0071eea0a0479c4007850609fc7984005a4260084ac840039b5a000c01480fd1b6a0ad46dc82b11b660adc6e482b31b6202fc20d8cf7000a35543804005805203f46da80051b7a000c15a8db9056636c410c8d48800b000c15a8db9056236cc15b8dc9056636c464b902c8007002401480e1083633dc001800b000a36b48df844d089e001c6e28dc91b620e340074005823a36d420d8cf7049e36c408e8db50006106c67b80050fad002e0148d6500060c240058db1017a00246d4802901c2106c67b8db5049e4d9c3a6400b805231cc003c0071b7a106c67b844d089e37146e485c102a1001e014844b18e500160f980290192106c67b8241000a44546da4005805203240fe81011d4637046e4844b0b8236f2001c003000e36c40028c97083633dc87c8d98800b001c6d88003000a05a46db831b06750016002807d0e021d5c0048da9036a36ac00180071b6204746da83511b6635240f58d56800b000c0038db1001a00246d4802901c2106c67b8061224e001401f91311b5e0c240a54007883633dc0038daf03d200a407080030016040c380911d046205243ab811d1b6a355c6d98233001236a40068351045e06d46d54149800e36bc0f4800b02061c0488e8231000600a4070841b19ee01840a4800d0fd5040e0038daf083633dc01f800b0052038403c8dad1c5246fa003c009083633dc9b3811d1b6a002c00180091b5200a420d8cf7001a040c0da81bd1b5637146d691bf00fa1c0488e80071b7a32046e49413061243fc1314007805200246d48dad237e06f46e281b51b560314061800718121304114871f1b7508a602e837f006e131c838407d805236b48df80e1083633dc714807c820704746da80091b52106c7f28cf6801b02540498c8d1b65002e01480cb0192030c39f40038052123c001841b19ee002c12a824f020636bc0f98db0801700a4070841b19ee01840048da91b7206ec005913f0e921c740068db1061607ec0089414801b000c20d8cf7001a00fc6d7814b83e600a405bc0c9047d003600180091b5236e40dd841b19ee018401480e100161fac38080c91b5a46fc965814b1b5d002e0018db9001236a401480c9018a001c04a8097001a36cc6df800b1b5e07d4ba28dbb020602dc380911d03f64b2c6d841fb861608c2081c0290192) (ReplayFast.packedGroup 6 0x386684883ff27ed385e2b281c70ab5383605f846925bd381602a82249bef121432b4df18c3e15fc13886049bcf0d7c139920e9bc74dfc1fa94da9bb7068c1ae4dd580da00dc120823f09464eaa6e4c4692d3250942518f229b8f1b2c8d64dc5813e5dcc9cd86a92d4250f42138fe30342128c0914dc3a0ca59a26e0c09d293d36fe04991e29b7b03a412d9137256536ee4f889ed073227aa2c8c569042616426dcc499204e55026dbcff91f0217bc7f54d1d9a3a41926dac4e109ba2a1a05bc0b7011106760ce853d25d536ce02883b49b63000c71e827f1c8136beae5932e9b5b41fc90e4dab812a0ac489f4a119422286426e8a0e99ef189467b90e527dd36a6139894e9b4f19e433e85c69b4b185430c8aae9b431b5c36586d5263116362e985690b1916462ea85908dc31a6c29486e0861f0c3c1b94d998302077a6c9c4931b25365634c92889b2712dcbe28d932f711e36050878c91871a144614d9386fe5b126c8c3451c49363e24993132f8a321c1bf84b69b0f03dc8eb4d639ac62b742f18a069b0b5a8401b857f280535e600d97909ae71a5c2ec86b29ad702840d64d69867a063a6b2c4690841358e2ec968a907b30fc41e4d61a0a254ca6aed46f0eed355e29c89629aab08f431e96689a9b0dcc8b4915e99ef33dc2cd4d49827e310409d4d479826341a699c0330042050a66ac019004a01a466a4d279a4e34c62ef85e31699349ea958a1e9a3b5b14a424d098da257ec2b783a32d022b4a67bd2ef043a168a676d0e52c2d3396356833c99c701bc20688ea9393033cb5089c899ab050c0c84cd3812613e422980c093af42946a749c98d56447c4eb426384c62724099899c88ab11548974cc98926414c0a2417782ee01cc521486f90de239a248c491025a04ac5764ca98d961b546544caf8cfa0be4b0b4cada8be0d12655cba50c1e2ea2654d1b30ca50afe5ac862916b50aee15f82bb1ea1328e1a2870c992f2184a2e4c8fa57e0a8a646c43b0361322e828948499130cf449c46bd8d7a2184a2c4c87826e04e401b4c819df242da495c5211255002e07f800a91071a6c44141fb857e07ea404c6911011092612a824898ff071c9404c7d8c36547a639c24f2709318e2258cc885831a9c1604c6181f232aa62fc17b21253176071977e98b700ecbd54c598d4e5d6a62bc16d2e6d313629092ec9893187493b4c458c365eba620c4932f6d30fe07a92be986701a49824c318dca4d82615c46f2109304634592d698131854b154c0782da5b52602c6ab2ce92c1e17b956c96071884ab742178bd6085a57fc5dd2ac12be6a3c8dd295e3036c0f04aeb81e24afa571c6850d162bca56fc3fd249d237e24988df03452b4e02c90d695a304ec09f805b29b12b0e0c489249477015c1c083b093b737641418ec0934b072c9a9492985a217fc96c48d18cee523a117c22f13b60f941ee83d71b1108be11788d107e20fa46c848d19fbe0fdc6c2422f845e3f822dac37f2245152627588d0886b28ec2ef8bae80fb517c583807d15f22b4c2da86950a9214a4578849b125255445618ad115d62b7c36986c925ee2694aa2812d21424bcc25884350a952b7e03e8af928be2c1c2da85490a522bc424d81af0a292b4603e8af928be2c1c2da85490a522bc4504c521035e4bb2494c07d15f215242948af10936517c58385b51252139c26e8adf15d655e42908b031a02174457f4549a8be15245834929a8be2c1c03e8af90d2a16d450486b71252208441485290e6a1fa457881af301e065c2a592dd087206b2504d45f160e16d4569807d15f213742758aeb134a5ee4561952f2fd524a6a2f8b0700fa2be4468d1610d6d23363eb90e88e27188499545b58a4e152634a807d15f2517c58386851252139c26e8adf15d61524353815116062bfc2e890f28a9315244d2945f160e24a403e8af909ce2b7c26e8aeb09261e142da8a9d1586124c348945f160e28243898b032e764f92389c49328be2c1c46688d10e260f2cb96815915fe489476d85df0c4e211254ed45f067916d62a489a528be2c1c494807d15f2139c56f84dd15d6124c0af97c50e260ee45818a090b6a533a3c2c139074e12ea2dac36105ea4a9c50495ef0ace1764115915f0f0a16d2494c07d15f2458497a454980fa2be456995b509d624a427592f51cb620a431387e90caa11c42a44a69a7360d52452d499114a45ba102c23b0409297e1cf84b693b30f2c3538493099d24aea6c95b725d9002e231800a92530b64aa3407daebe2c1c52f892b134a276456f807d0dd224a42708aeb2f72206e98a849310360512495c92b13b22b7c276892892575d7c58349298d2a24a44954a5f93b22b7c291851f15d62bc427083951d961f1441492f493b311fc03e86e913b21b4c2ad49d9a8be1ba423f807d0ab6147c578852315d6157490c865122f603f458386950aba233446886b5134a252406f89cf88da24ce206817f09ad24a6311835f12522bac1c6c691071924a603e81af0d2a24a4311893313b21adc41087bf139e3b2c9518af0939f1ba44e7847d0cb5276637488cd11a2486432d865315be121423e85d701be18f4581492985b224a2499c93315d6148c34886e926fe2f54af8493381b624cc4e7c3930dd20e541cd8adf15fe11fc31094b7230524ce34a89330382075ca2b89a50d6a2bc2499c69500fa)) (q (ReplayFast.packedGroup 6 0x16ec2e185c1016e0484aff822b00e208cc36986c90c9e0ab416c8651103a4c6c24d84c103aa065c12e825f146e289c51e85dd0c563c1212fc33904be27f45028a0b0bba138478d425f826638d471886db1c4d097636986c90ca257fcaaa85bd062a097412f87510eaa20ac8af872684bb5554363875104ba276c2f185df170a21c45ca49dbaaaa276c2f08c3c93b72f6c4388bc48d8f55543e886c70e4f5d0440346c78bc6177c5c2902f1729193e2e086c90da60ba43294233867208f433f9125215e062c0c485c1016e0484aff84bf1b9a1b1c11990ad05d20d5c958850f0822144c32786e90e4e276c60c8eb705ba2d2c6988bed1c71276e4ed8ebb1d861b6c76349db96f6276c76e4b7b983652bc10a94d5146d1c9e78f8f210db63bea327c6e90672062c3278f1b1e3e2decb798a908c9f0ce40c587270c9e2dee6da96a48e4f27b4b178a948c9f3b047808dbb04ae3b72119c6c7215e048425f867f0b76170405b95ff055a1ba43278dd50c0642342878b7b1e363b046e28f010b121c9c1f582329b8b000c73184371cad2deea578ded1bba2dec7628e331e0a18ac254821317492dee7058dc516f60fd47f886db1fa1382e3a08e4f0db639626f6cef51e3237767818f1f1b8a1d026eac4651d29373633886d917aa186c85644d189a237546e69773062e1fe26eac5c30d961fe485c8317067937362e084d1091a007c892807f003a060c2e187f9062e31842698317047e03641ac81a30a665a7c32a4dc587de18ac2548b7d0bbe2e0a268c48d003e4494368867306aa42bc36886730d9a123400f9125003a060c2e08dc5215a0d5c958885f09a1371636886cd016e029c156448d8b82022407d80f90ca9048605b805107fe0dfc09080890116032c0c481ef07a104861ff837f0242318424696be8af309f46f0448d891a0ffc0908c6100a202dc034837f075e170c2e097df092607bc09b86fd006e5b5c04e809900462404151800728a622b2246c3ff2e3107be1d793130da6521c1d8412180a20ffc044837f07fe0144bef80690186032cb5083d1047616ec0f640b780d2013c0f981ef0242022405b80c301924e3424685bb0af20dfcb56448d80d2013c0f981ef024202dc04480c301924e3424685b9044a15e46e286a91b930bd49494dc587465aca246c04f02420224064938d03e6123405b450d8a1a119cb694d5b86be0d52692c6ab09aa521433f81ec99b3025404880971bd932be311921895f3148c25f4959892e12f20f6d61d2d59048609081f303da25642bc81f3009e01a495b824102ae089406792ef2eed256609081f312b2100454cd4852eed256609081f3080a5ca432a8579272d128e64384ba873b12a4023839c8943128c250471da7861274a9b44a1894200da2bcc04f044a15bcbbb429b89ae126c29f41ed809e446c064938d024207cc0f685b92eed07b60f69771009e446c064848d271907b6027911b01924e3409081f30b765dda090c29b009e446c064938d03e61c74027829b223603249c6812100d207cc01197710af21aa40f7968d03d91c762b782248af30be471e429ba09e07cc14d8d252d32195214dc04f03e601a4090802305360ffc2468e2327de16e40f7968c891b07cc848822485370ffc14d81f300d2123214dc12100460ffc0f9804f00d215e411f92b705aa0a6c8ed4579844a055c9f7448da042234a090c04f03e608942468ddd024215e404d80990e3a386c73581a51b991c7602780c322360b540af92ca8af3123416a92cb03e6013c0f7806927de5a642dc968c891b013c0f781f300d212342bc8241019e08942cb968e891b07cc95b83ff009e089414dc5971db5053e2278476824337741ff904f07a607cc090977321ee08fcbb890f9256e0b540b4814f1e1a473c7db414f8b4a018c0a7844b15320f0489e829b1c7e390c2468e5085375fcc77d91cf1f45053e7328fdd20325fcc22c8cd8824337741ff904f07a6013c0f781f300d20c240908e65202a40040b694ef044a1c8c1d085990f42512c806809f2dae32bc6e28dc92122253c4ac824082430c241ff83d303e6013c03481211a4a4e6c12096c92d32033c06480dd223605a411283a1129e4fbc2118105029e40247ca8f851fae113c07681bb0535053e0a7844b00c61c8c38e87a128963e247cc8fd9091b03b4246412187a6169457c812115331c8c3d08a98824315e42dc83091bba013c0f781f300d241b46ad937302d20894a7781211c41356e7198f1b020e05b40a74af98af216e411e85a5061237741ff83d3009e07bc0f980691e1a401472e80f7239e05b411283a10b32356c0908eaf1baa06d489087230f423ff42248af89bab027c2348421195e375257cc107200a05b40348ffd15f2401c2378e41038e4b0c70c80e71c153906833842d1c152be60b68af882430e8404d93ef02425ad26adc3a102da1aa40a3809d228632bc9f796b51ffa0cc4090844924d23abc6ad900715f313e42a18af89c332a647c28fd71ffa112414d45798d5237741ff804f212238642e286d30cf615e425c83b49bbb463c6ee81891ddd37761ff918f1e1a413c78b844b009e07bc0f9806923d65dc488d91ff1dbe0c2406180c901c237749c680911c7a041417c81110226045c7398ea51e4606d479082b7225d38f69f782249c3338647114e29809e0892711c04f23b5) (ReplayFast.packedGroup 6 0x3a6e56c85dd15e9248e56b85dd15cd0b3624a8922825b04b41664e9982c6349223cc15f00464f0c1e5867b2a6a3d2c29c8537047a037c23c80832c090a4630c82909d1719ec2e34e83873e321a3a5c6a905920b2c3a54e7784763d2a491c691124539ce27586950eda551c414825b218139ae1d3928e9cc70f2cbe24e5f975a4bc457e4e5d86be5cba72cd5412202595a72bc49d1bad395620f80be9ca30e4c689481b8a46206a727c53317f9391e291855e9c87107c3014e418a524502320d7732cd118fe31f864101bd38fe17a81d1039a33a419b4e3d85ea188c1af8d5b286a5f049cd8e39aa620cda71ac2112b9138ce29096549c5b215c41c4e2795ba566c5454e2385da1c52710c393024a4c6a70dc5d9172538662498dd695a35ec45684e0b8192416a6ffc0cb01b6076a6fec20f04222b6a6fccdff1bfa10b42158df89bfb3e9c21b8dfc9bff37fc7dd84311f5137b683894fe8eab50e426a400f801e1d522e1c00f0b85256600789589b83003c6e04233801e08ca692c00f1a49128600784a083db003c0f644a3801e128a38ec00f0e3917c600785f09b1f003c6c74d85801e3612569c00f15a532a60078ca8990f003c6434d09801e342267bc00f19ed36860078da09393003c4e44daf801e36ba676c00f19d9002e007800a934b003c4d24839801e20e23a2c00f0e890476007811c8e43003c3904239801e08e26eec00f2449375e00796528e07003c38142e1801e0b826e6c00f2269339e0078ce69b8f003cba24049801e01226e2c00f300936ee00798029b6f003cb5a4d95801e60026a5c00f25dd34c6007950a99cb003cbee4ce3801e5e3a66ac00f2f5932b600795d4992f003cbe949cd801e2732630c00f1ee530f600796d69837003cb754c19801e5a82489c00f2b95243e00795ce9217003c91d4909801e5562475c00f27dd236e00793f8916b003c8db4899801e4dda43cc00f26a521ae007937a90cf003c8d94865801e4b3242bc00f238d214e00792689097003c935472d801e41a206fc00f01bd11e60078478806f003c01b4497801e125a376c00f204116ce099812d133116c68e18a308b5f185c3078a8c8b232084490443f8bbe174451740bb882e02ea178c273293a02fa124c3830a2907965c1839b172d035e00784a12e9200da06ac06f0d01034e0d0975680df003c8fb406d8dd2436a035c23b2cb101a608091ae80bf147c20d40258a4210fa007c025001e32b2013c4f708410066308879e801f006403780692cba003a00cc02510a60ce40f2955310f222d400c81e50426242410788990c4a081c475806d00d601a4124971b290e19f433a890b066e176434b8bb28033009442988b50672554c0f28879061200640138857121617646b986971042209c3f787710ff60c0433382eb05de0bc402f80d3043e035c2d880d50b65035e31386291b52243a06ac1e5121601b42d7872d06c257ba069c0d701aa01bc03680691e8e3c9ca4985af0c86092a02fc1e510f2176445a884b00de01b4035806900be00640138909044a16447a38d4b1e4e39dc020837901a61bb438d905c90af0794037806d0d523d2ca2385771212553c2ef962c90a7079442b885328be244a430c2ed1b2902d605a807690b7495c62e4857804a01bc034833d0d72103423f886090a7339401240c58c2a4eba012c857105e0314012885310d6216c46d85231a2651d4680839310ca219a46dc0c5004a214c64b885a90a701a40358857032601bc035806909ae4aec206402580d601a40128125032212944294025905e0314252806b004a33544354025a6be149c037806b290a129466a806f00da009400c81411c8e38eca44886701a716bc2d68844818b01ac0348c1501a60314914485790ae01ac03788db0d56516a46dcc1b00d6335442b806f2f89215e0f288db11d601ac0348c1910ae08dc0928d3f1169306e035806910ae515411b4c1983ca236c03580690322049441795530d3223ac0368069116a0bb494494fb2ce65a6a5bdc6e908fe195a4edc5230ab523ae00788eb00d211fc67149018a464552451c27706b5227624a902291370d4c34047ad8f5a226c5ec85e11735226e2ed85d5172d1eb65198a510ba62952393c67d0cf219fc2e596270f591b1eac783030cd25482327c627219917c634795b32a150b4e328865305a625a22e1c6912d0212cc56942d381920374243917a84bb15d40f9859c81774ffc98f85f080ff01fc32780fb017604860268088817701fc32780fb079e170c2e08121016e1b1c0bf80bb05a600b400d8099019e0972169c07f0d8e0f3c327872701f601a41698755847a4de4b8742d380fe193c07d8089003e1b1c0bf87272e9e170c269849f17fa5dcc11f80d905a6376a393c64f01f6071c93746c780fe193c07d83cf0b82022400d86c7099205748d787270ea3194c369855f249d1c9e37484868d8f01fc0c7464f8b86170432a8c6100d203e41e782c70112006c0ad80de89a352a4aca448d9bae0694716425f8d9a1b14328425dabfe01a40bf90812636097404e809f004624041518007115a228c44d889d073236da12ec03701be127c8e942338136537a03fc07f23fa0cf203fc4d10cfe123400f91250b8201fc119835480ff170403f82338daa0d7c6e3407f867208f42688489091a007c892807f003642bc0c1818b0312)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ec28a43278c3618d4328400f864e003c356832c88f30e9c23c840e89031a4424b8db688f3013425d432d80460f2c7318493068a234cabc816508f218ec31e80df0792581407b8901065911e624995790796234c73185ef1db61d2c23f85b8879311ec24180de864f003c11d8326862b0cbc0c1833684771aa401183cb02be11e4a9a93c3290a127c24d83151e96453411d81c70e3a0204af08d4f08150c9e00786a9064e11ec31d83c91d3a16e42e243278b76003c1e584810cfe0c9c4694481801e0f2c2dd84810b0a1aa4282862b0b8a232c35486ad068a0cc4a3d849b11a5232e11e802302ca130c06f88d101f25812315c5bb0a0a16e40074505801e16ec11e84810d521ab4011848301be05940e985048b771204354800f0d5a008c1e585c91e96232c31e8ea101be120cb2f83cb0046058ca598ddc8b7316ec2dc840d2966426c32a45c18daa3cda2dbc36b06da037a240c00f079616dca9984808b6f003c1e586a90b8216dc33f832709b116de2e0823b001e18ac2dc823d0b6d2346791883f8d9a1b1432d45b78796008cabc84d70ce205940f685b701bd18ae00783cb124d170600783cb2a663d2a2dbc483296516162c2800e8b6327ec2ef8ace8b0b11fc01183cb081a101464b94b31b6647a401a8c59093a34941938dd689fb5ed448444358dd21b4c2a6865086e31ba4011886501be469c32a431b8c2218545ca42c390ea06320eac12b1c4901fe1528e05055101a623e80de801f003c034862703aa396c29386ad2f720d14468841880d3003c35682c11d6201a41b897b880d3075497a882b0f22003c1608eb10d5a0dc435683451a4e077c27e8372801f003c29381d500d2189c72d406985ea003c35483150586057c034807e862b19ec26085c480d3234c1e785bb00d21a02169c6ad04630d1420c407f801e07543548314801f0bd400786350c4e0b4c0ea807f0b824fcc244849b25ea207c81288210f7e1a1440382310956561c2c28e9b2f7e2bba118c4351956183cbdf8b9e80ff003c31381d50d521ab403f85b1066d01fe0af8eaf068a332c752406984be008c36686c50ca62fec034400f8b6e0b0401182c302be5f3426b807f04620c6c7d2800f10d65d32118c2c302be0b042db84d700fe075416997cd1a4e0eb4118818d2272195416c917884634af411842c383aa0b0a2dbc1d51b86057c16142d385a6189c0ea82c302be18ac26b85c10b6d18ae2938e5a8b6f057c313974f2bde16c61b0902884633dc411893991e810b4e0ea86a905860b4c49185b102be0b04011875125ee135cbe68dc3091208f403f80df03ae5784092930e85a71aa416985b18a6e14e42d8823d062b17246d3883e85a71aa40af8e4f062a0b04011875109ae5f346e1823d00fe037c0eb818d024a54b4a72861108690b0e1d686ad068a3eac31585df0bc627045be834b15b507560ea82d31d36139c16142d385a61a44249957b1d610b4e0ea8879058727f42ef8ada83ab1ab401181d505861a4424982d306e2337c62c832d2f8a16dc75b914d1856071c17b8c190946321c02895e09d6f1a443d5813918350cb6348849319be0d141964cdf8b8216e44698165064e50048a6432d89260cb4a3d85210f5656ecbda893b82c604ea1b8c023058224ec0af97c5079e0dc411e823b00fe363c643818d11323aea1b8c15f09261aa401183712cd2074c2bd8d8f0a423fa249dc2c10926008c1a285ef0e96234c1e785bb12761b4c36485212df2194249dc6912f6a36da3a5c23b0582124c0118163006e5ed436986c90a423bdc32845ef8b92369c9a442d383aa0b0c24986910d521ab4bdc896309a6133c1a281630bde0b4c2db92a68bdf1aa419385bb0d010b4e1e78493004659a46ee85ef01be5ed436986c91d760b9c16945ef81921d2c927865485871ab443c97e70bbe337a0eac02303aa148c98a8c411a260ec49238d8f054d07563748d270d521a1401185ef02be393c18a81d50a4e14dc29c82c30c4e18f4a3b886501be210c812893b0cb60b9c70fced5100d0b0e29c85370a4e16c411e837106c20b0c87141d58bde057c01197cd03aa1d4426b974f0c7a037c2e0836d2bdd17be3568685068a17bc31386352cd623442939477300e210a49dc60d10610cb6354832f065a132446548d18c7a18ec011875101be05946ab84d70b8223423a8c6e9270e121470f97a68b631ba4011886501be19440ec86d30ac90dc66d395ee85870d8401188470f220dc416c865506d621920eac8790d52057c727831505821ba401192f71b86552426b97cd0912127c11e807f090a037c16181d712763e94af087510da60c6c95e8d4305d20754155819704c216c243cc5e30bba138451b45b18b622e542ef8a308b631a1443c85df0b6252f243cc871170917be35683450dd2008c2f7823d10f214e443286510caa1b4c3118d1ba176159243cc6ad068a17bc11e86e90d52008caa4848508fa023406f81651aae393c26b970d062a0d840e2966b0ea2305416c8eb70c220cd22f7c2c10dd21aa40118d1b2cd2369c2e4966b0cf600a41e793491aae108caa483ad090a023406f88790e9659f43158f771f4e17bc7d74ebb8da61b243294eb7936e17744d94eb198820ec4689483f8a4e132441f4eaf8cf613147a54ea5a53e4fca751cad309793a8629c853d18553a7631d83c90b91) (q (ReplayFast.packedGroup 6 0x1a3c011857118925a34676868107525aa48be8e9508d2181218ac7bf100e12c4af9423b8476221c00786210d5a0c54486895d0cf619d457f8c1726392bfe01187210d1e328a4d2c2412d3255da486c23b062a091c16944ff8c42008c2d196ff11d5091e12385d909fe3a84275897a89ff137427f4315910e003c31083150a130e945374315910e003c284823b001e221c01187210c421a3c355815f1a4a0c541d483a10b2e306c4868cf721ca3abc24f87032bde074c7f44315801e221c11d8d250c42008c3908aff02be1aac347859b189219ec2b9857520ca108c74d8cf706be08744d283152bde044cb6381d323de219c75d4e9b8d5620d4bce8ea49a4b057c01187210c42168c2ce9493191641948c18ca90d963a6c486450988f6036c06e80230c421a3c355815f078e2174a5995351a4a127c24d846f04061422757d38d27365a649cb80c90b82369a74dc2ad05563d5417388b499534afc07996f4934b5e544d280c9015d2696011979527365a649cb80d919520aa218ad2f702ae008c0918ea5039a020c8e680b7062a219c4d282a8921b3abc1d083a900461c8434786ab02be034c96088350b2e45f410c8c1b2bde16dc1b58483010624340c640d387521884011859d292619ec6a58c8b23063a6c36480d31fd13abe01186210d1e166cace867b0cea15cc960883518663a960af92f7081e4aec0c64ea1974e176451a4e9b81b24644b4e4941a5f612aa11dc23b001e221c31093f72bf6008c39086ad128139ce31093f7075257ec354821f04ba4f8a11dc887001e5cb411d4e1b87fe02dca224e17954e1374af94ddd8c2201f26d9c62107062f0426a946506fe2b726ccc6ab2e292dfe30c8a5c95bb1884a3292610b39221e44386ad001e188456e890716fe0d1424992f72d8a5f0a5bfc88716fe25e40ef8eeb09d613b45c64c17822204ec02c8cae96ff003c3108add120e221c0118a6f0756306457f4a4789ce291a56ec6ad182e0d1460b88872dbe003c6d98ddd178236640be8e170bb22dfca638adc9c2f27f4ac38a269c0b582c0d74ddd801e18841c194650b3a01741d7837f2f85370eb1090dc9b67178c2eb8a47140e4bc451c4da7a4720aa260bc8872dbe10640af800f110e188451794650b3a4294a388c169b433064a014cdf84f20b1406496a2992f188433e8c9694df241c011859b0cf615d42514a2f8cfa29ba514ca2f146221f45144caf8046168c2ce83ab1a95307e33e8c1e93070efcb8c85a292f325e42ec85e3138525e64bc85d71305325e2ba83372d324e5c3294a6f8cea29ba60fd6250b39305e0c88d87031d29be1998a6f06612f5e2ba8c86978315cc68e4affad9609748734af1858e5e52523c5e30bae291a537c25d2d9129a60658af0910f003ca5b95fb00ba15bc31092a7110d25062b786a90d1e008c9d5968d04323abcb2f490d838a510c92280ac910f1aa434783af0706316416083cd19be133a37bd3eb0dee103a43ec611082e565a3a5c0b7081518ae8b88bd68bdf42c4b4643718f563a0ca6c42db89d6431c415879110521fa457f41278c2a201a007c00f024e1a5416d88d10bde18ac1b8843f0bb21d2c23f86e90d0a008c1bb95470f1213945d689db120251cc41c474b85b20b746578aaa86e3003c16d85ef024e18ac468843f08fe1ba4011888709ca0dc451b45ef801e0b6c4688127087e1a142f781d910fa17640118da10dd21e041b0836b0b6e481c3a586370c222f5a443c6952a8e4dfc16c860d243121f6093800f087e17bc0ec82db11a21a140118da10dd21e041b0836b0b6e481c3a586370c22293a3c0c2f5121917be0118da108fe1ba417a890122aa15743698f550e5a020c0af9759031a47a46a7452d84e60d846ad42df8a3e1b6216dc00f087e049c16d85d10bbe28844c1847f0dd2008c16f84e514720dc629189db1202385c29b86eb107229bc1b842df8d2a551c16c8caf0bde551216dc5d1001e177c510843f024e0bd434280231b421854403878912820dca0bac0231781049e007887d124e0c24534862b0b7623443c085d903521db4415879110521fa4394854506ee39cc296852b04b60b6c16f8127225e05d23c0c00f14d216ec43e89270c562344443876d10521ca43c0882b0f221fa434a8aff8a8a55142a5954706e614b429580ed06ca186487e4a69801e21f449386950c2a55124a0c361121b29a4af7487d801e21f44688c170bb216ec34a843f0d56057c57f8941175a4a9c2498785106e1834308861917ae24345554c17801e21f42dd88d10d2a10fc355815f15fe250451b92a709261e1441b860d0c22186452789f1121b15fc11297e4906f1a1440390cf121a210c23882d9106d21f600786152a7217442ef8a2105ea1a140119207100e4dfc1b0878912121374af7887d06ee5ee4be28c1705b25a6475d8d8e97fb1844aa24bc18c46219c32d4aff8a4e14a45fe8a410bb22f02493c9270ba2177ca9c84eb1305249e31584eb0b75248e86388290fd2248c2a585ba9247152ca9c48cb89ba232cbb649098ba2177ca9c84dd147123465b785d9143d232e2ec8a368e9701b4369847f0ab6385c29b83708b7716ec522462b930217644ee45ef8ba2177c30b89f28b7717645e545b9848e17642e88c1f130110fe57f843f15fe386c5164585831e064c026954a8a0b18ec1e785c4865b) (ReplayFast.packedGroup 6 0x175c2f18a0f106e003c0118a290c46291c2918b1521ca241c4b1849714a6285468d86990c2225e42769544948f20dc52385d70bc6003c5298a150d322ff2514c837180a0fd41f78a28980b20dc60286990bae178c41b8a5313e6184cac24c058bae178c0078a14962f05645e04a0f906e2c5c50795e6962f20dc6b14a0f941e20dc60285d910f22c5c5184c05941e20dc0078b1b17322c5e17686111a552c5641b843e941f20dc6b188372bce20dc00785e30bae13848708a14882b2c6c7138b92802f105c20a801690f3003c50685d9163520de602883710f2008c3128e1a941303c41544837801e21e45078c05106e0c6c69348378c460d7c1c68b19163a2c5c3078b09106e149c2948a091629301643c8de318092a3630c8611151930165078b13180a349e34287f71a4d30160078b190bbe3012589c5af1512184c5ca4a0f90f2283c7508b129d4714e440d4ea18d22148c74dc6e917a92c4e507862310f2008c5898e1b8ade439448394e92d7a386a739c35f0c4632b415482e506dd38663488e189aeb5abc6ba83e71f6133b66439312962717742f18ced1a4e2c4c5224a0f941e21e46f1d4b707561884483856f00461a9c24985f09ab3066c6ac4a2ba582068a507ca2b0bba1a1476a8de307de0fd450793f514c9283e2ee8685141e1fdc53f4de39daa316634c95449457003c2ee8a73167e184c342937f1bc60fbc5154b1386c6139ca754a2ba7ea29ca513c6950dbd283e34293f507ea51824a0c13f000521e643c800f2bf6081c74d8941141e28ac5a48b1315ae289c75082ed1ce62ae2515c00f0bc6139c62c8a34941f003c50792f50bc620843b88ea0928321e474d95fb040e003c4a084e109ba316400786ad16da2d2ca578a2b05da2ae4a918e7384a227ee3b7877b214d250643c95fb040e52dc1c9800f13f6178c34a92f512822084334877106022b1caa88ab693f7003c4fd4c59a1ca57eca5b805d0c421ba47398c5893f71a5497a8941104219a43b8830113f655444fc4a0f93fe51ac5074e1babf652dc02e856f0d1e1a9c70d4e9b9d3621e2750cb132a462b5a62ccc59075d39ce87b951d047d386e9018d309b4f369c1524db3801e28326abc6e90ca52df634c82ed16f9325e06f819f28ad2df609784e527a121e664b8db3001e386c43c8b7d1aae2b6a70dcb1909c22c926d9c00f0bba177c4fe8a0d144e355e18d82ed1a55325e64b8d272aa233b60078a130bc62c6264bc00f0bba177c4fe8a0d144e28c4176860f1a5530160078a0d0bba284a57fc0f3252908ee9cd823a8e971d2ca22415789261a3c011856f160e5a340ab4957893e36620abc15700530e8c01441578ade57fc2cd97c702ad12862508514862b00d418a48878c4a33b2240c16311d50c56019802121e2189457f423b84820b1c15241578d1e008c2cd86d31d4500a62b783ab0901003e007823b0052008c0ab8cf7062a003c310823b005211fc9fb86a92bf6386cb02431588fe1ba4310849f1946058c9fe85372305055e0078621047600a403686e908fe45ec90c80230e420ba47399697110e524a014c23b0dd2003c31086ad0046055c291890712c6306460290e5092e346c18a865b0ca20d1464b838d27565a640144315801e08ec0ab8621062a255a014c6210046219c14c80290b39346e6439408992f148c237855a980b08ec374800f0c4230148bd865b02ae148c68d4963803a0eac4b18cae980b08ec00784710c42055c2918315180a0e4cace92c112c530163428a2927ea5ae44f54add9732184c5454963920e1a3c011859b0cf619d47514957920e148c24993151882364c282cd9902750c5623e8485004615bc6aa80df03e3124c6ab4157801e08ec3748621062a43941c1850512ae196c32882e715ba08740f88157214a48cc61e925b12c5055e18a800f0c4208ec374895715ba087432886ad0a0a43944d280230b36055c9918d4a95bb08ec374800f0c42255c32883150a0a0e0c2d194932466258e8c1846f27e5255e11d83150d5a003c28286210dd243944d283830046121423e89630ca620f410e923902ae48cc4ab8c0505c1255e8ec895682af1884011859b189219d46a596c72cfe325c0ab8344907b20f42d14963847611f418a800f0c420e0c347802310ce2b7414c855112c52b7611d847d00460c54433800f0a0a18841c185a320a23012014c029039e28ba282c00f0c420e0c374856f15ba36cc28292e09b67003ca5b837f212218ec0118c0510cd28a634285e30bae4fd44f946dd890a11f49424315801e188418a803514510c56007862104763a6c1c186e9062a1944a148add0ae2460c29b93f2862b003c11d8db30c421b74af583151453008410f8862862b1ab4007823b1b663a6c56e85712b224a8c36e85970cfa188437495eb134a0e4c0b28485004611f406f815f12f2260c3428ea10d4228a42eb84ed0c160c5236ec165090a008c23e80df0d2a003c74d815f0dd2188435686850b36312433e85730aea4a444d28ea10ca6189ca9985271cb61b74b35966d2256210a750c2c9068a41ea6d9c00f1d361aac6d94e9babf643c42b78adc8a0b15bc6aa86ab0a0a1884011848507062b7406f83cd18093496645865499471a3c2b8968c862b1a1418a882125e9305e30c8a7a846b4e6c11a4aff804623ac6a5859a921b18dca1248878d56))) (q (ReplayFast.packedGroup 6 0x120c08580d30c46369c15691d9187e4a5475d84be90f30accbb045bb8396466a20ac49709760e7c4898d59006d054e069800f082a0b9c1af80170046054c43c441581a610540858623002e5cac2dd88d1a55a188c32d86c906be003c0118e6b11a21d1c01a826f2472598465645bb81a6188c1af84150cb61b240858017054a09bc00780231cd6125c4408978882b034c00b800f0b760d7c24186230046369c13584150791234624b8881027600dc1cf8958910312e452f8c8690f3105443346ed85fa20da2ddc6a70796220220ac3cb10f21bb215ecaf509ba2b9a123c6990d2e2cf2085c10b01960324069801709060b9c32a8643107e003c123800f0d4e0f2c5074247a1ca08fc3be410b801e16ec06d80d30c46005c23d802302a6042c67b8415057a1ab4007801d01b6005c534824706be0f1c24f815909aa35a433c94c5265d105600780d3002e16ec20a82d902a61a54863882b0f224dfc1bb88d0882b005c0698023021633dc00e803321ca003c2dd80dd01b611ec1b792450caa11bc236974309ad042e00780d30c46005c2dd815301b611ec011810b11960af6374806d0e5a11b42ae95250819042e06980170b76003c0a98695218e20843df884d01a6188c00b810b00da189c6dc841482a711ec06e86230c763a7432a9301047e0af40a948d18c22288c2ec8b74906f219c149894c83370d7c019801d195a243c135819b01bd105641b84148fbb06bc28c45bb81a60d7c3118017001e008c3ee8cf7003a23442dd890913e527fe17e849f02c2066c09149f3801e1ab41a0862306be008c67b801d11a2091c20c4909802e034c01187dd19ee05641af800f0c46007446886ad05fa24240f0932f022635a2484c2fd02b2127c06c819b1eaa190c48490650caa4d5cafb48d1a1ca1df4bb9916726711f760698623002e1f744f9800f06be0f2c46886ed8dda1c9e33987268ddb1a9c7aa894d04de1bb426c81cf2db60d5a3eec0d306be188c00b800f0d5a0cf43ee89f38d2a042c2ddc47f0dd2460a085c84d001e232c863881f204a1dec2dd85d90ba2042c50945bb8b76232c72f85df140e561c51c47dd879623443ee815d093e1bb426b801f038e050c81f48d18c46008c43380df0c7a234243cc3cb0fba19fc43c48d19db617242bd977300fd21e60ae8f5509ad16c64759464888755d4adb840a81a7005c22180d30b6218ae374847f25c21884b6e806c8b63110c00b800f0d5a1a1419e884d0dee16c41b183731c3e1e22069c0d30886005c40b862a909b23442e885df144118ae76a80170dee003c3568685067a16c443c87f7072623442e8862a8b63294c2d8481792ba0e9498e8575102e5672315c6851daa1be4859862b25c6213243cc6851daa1be485994d92636049442685d90ba2293c43e8a40909b21342ef93c515f918ae342884d0bbe2aac31581fc909b281c526959b13e513fe011837109264c6c25183c5080a102c8d0817b290a59ea085c3632a8218a42d595df00f9034e0858443002e091c46580d3040e385c356800f09fe176450888790d0a213426e8a0289ff081c00789fe81a75674afb84ff0cf619d40ac885d01a5042e2218695021527fe4fa88792b8e2ba24facb3709ba2c9a085d37f021617645fe861913e92426832905328c9232e48486ad119616eea9c85ba92f31a9c1e5849310224c4a4b1c5c92aea145433b8e8a9103192cae885c48fbb1a9c1e587dc90f3548c3bc868528d6385c361484d8fee2b22221c0172296110a3bec6a727c5110e76a84430b621a1442685df14ca2ab453f980705da1df43c4882106c64572426c00f0b62005c4f282ed1a56432c4f6812b12c625ca2d8c00f14e6177c4f344438d5a003c19e80170d0a1bdc5298443029216c416e83631101110e00786ad067a005c37b8a530886281417690cb1a5604ac51b89791301110e00786ad067a005c43c86f714a60884342959b00fa213405487b11bc216242218411082e280453789ff12f2291a537c4dd25461342529c221001e29bc52c8a5294df27e4509821514a702a46f0487998b221e400b4a478d0a201cacd882112ea4104501847f12024c548c79604941f52cc393964924060ed24bcc00f12c71a44011849307961e149e1872702b2375a43cc221001e1bdc43c800f0bbe29646088abe90f327e450982150152379237bd47f0ded20de00788370bbe561c55f483793f2284c1cd8910882b003cb238b24862719cc1e58726821718643088ab0808b14cc40d4017906e358c4b18a0f106e005c3118b1510f20c4c308810b0a460112085c87905da1a645c6810b2cf225e2189c837146217645cc410b90f2241c872868500461be48598a6f2a460eac1038037162e5c6a00bca47141e005c2918a5312c62a34022c6850df25954859867b2bf2548a00bc963082a1764518896314a60bb45468a0f148e188448384150d2e129441b8685100e1be4865903b0efa42cc092810b09120c4ca9187ab097212ec1038045084e1b241c993eb2bee32bc2ba8cdf19b2005c0958b171315005e34288330f62082c00b960f2a25294e4b184150bb236ca523c4150ba2258c507800f0d0a2c4c5ca8b1905da40ec43e84891c662e1220ac963141e20dc007868516362e645458add05da105431090cb024a04ac3d589c3170e29bc20b8a29872607f24b1c8371ac6) (q (ReplayFast.packedGroup 6 0x4cb4a1486069df7408ca9884d29deb02a44fb4edfa39a48bc0c64edb99fa06324a6c94d03453b3e5bc841716c93b1e838929c93eb27d4ae94ec58c225cfa4fac9f50f3d0b3e31180c905ca0b3c6d342118422378a062c39b01893b0e08084869d6f4aec41c45b19a9616c2758cc49002d387e1cd8baa9b0709cc6c141e59c3e0792757c68724293aae0548a9a9d4b491c90185809d471814303857d084102e65208053077900fe01f80b89d3b0b843024e3f9c7e38ca3a2c037083e1d12721ccaf013a01bc72180368cbf197c6f149f58d2e1a644fa4e8ba2b243aa741c6150d8539ce31a85772bf910feb4b843e979f2f3c5a08b73178a14a42204e6b8d0e4eba6c1c35b1b06002272fcb510fee2c7a13cc0d904f2360a72bcb9d082e2e22729d6db265e073c1ab4e4f86aa0dbc6c1c35503960d6a4c6c98d03c13606242865a9aff35fc6c08d829aff3f3c6bf83e51fa536061f883d71b01379669a8de51dc50e4633b8675072138fe6d284e11c37185470d4e338c2a18645444e27ae6a0a9270fc397072a2ec270dc619152937de28b851d0da65644a7384229bcb0f6c7724de38d0e559a53bca771a6937860d1932e9baf5b6c91083569b07360c1ed8fd49b8b06f47554dbb873e0f142054db9883a4aa26dac38909a936ce26283329b47027c04c8df89b4348cc2e64d9f9a26480c7584d9d9a260dfc7584d97879a1c9a6cad5752f664cb26c6d69f09ad362e22b8a4c9b1315cca144d7782022b7a6bac0a92d0935be1bf90829ab3173492583ed9ab20fb41fd83ef07ea3622594d6c11e163f145944d638c36196a40ccf351cae00da09ac107026a374a3a0c7411032394a404c577101135661f68d5907e20fa46cf4d599b1a0fdc7f74d2dacda2a6c27189929a5712dc36985a09a4f32b4672c98709ce25fa656c4ed09d2292a1f6ccad19ca0fac1f68da299cb36741f9901499c7588440e46418c6a1904bd94cdf80ba0ec266ccf6102de39e250bcd6f142d16a62d485ab0b5a3ee22d4cf5b0b523d9a657c6050c0e027c0374cad9fea3fb41fc8d8a8767016c1d94ca98ab2482a53bca771dd12cfe1499600967300f401d800296533c2c6cb4b279aea35ec7e183e11f6d2c7620b8a42942f285c7d54a7787da3b8a52dcfb91ece16b47e64a179aee0f6c7d948e5ad920cca3d2c6ab02be393a25fcd4b1b4110be25f8b6b0c1a1e945fe807d002e457c41087710f7e2cfc47286ad0c3229dc1af838d067a2ca409995872b1213842178a5b163912fe5fe87a5002e12fc53b861929b512fe5fe87a5097e2ce459f807d25e22ca44728a1719522c9c58e4ca989ce578c855901e967f2ff43d28017167e2f0630a94da97331384ac34b6b802e536a5a7d0af05591e965e087a517321a6400b807d05da4a240928133262a2d6a3d2cb9916d61e9434c801700fa1acc17692f1251220a45ad81250fd24c745a784e72bc51e965cc8b710c2a1e9263fc4dd0a95316604e80990555304640d85272945301631193cc96870d7c1c64b2799ee04dc98e4b1381d601da4d7c35f105a26bc64349b986be26be17d826f06b6253400444bf964e2ff44dc89af09da13942758b1d16522ce42918d13097e34041c98b432b162cfa4dccbfd162626e45e0c699002e2f02589cbfd0d32005c58986b297fb005c5c647a5802e1e925e6cadd10412f06359882b0f224fb25ccc0170c221e925c6c61129b52e1e4cd84dd133d2dd6b8e807c969309bc4bc4b1390421dc45894b378ade2022593c6ad0686005c7e34a5b99ee3efc0198e0490f3093c43c49e993d2245c1088a5a962b42341ae4b13a78e01f20cdc02b03352ba62b78bc095bb1a2cc0347ad86da38fa21fc6e91bed053e21f87ac81db03b40a741f183e23a8a1b8c8bd06e101ae2bd806a85e30d7c1784ab18a7225224f9c0cb13e52ab607f8c7e94df1a2c81b4a5f80c2449a466c6a3119916fe01f85be8b3f10442cf4a5381323712526c3e72f09047604e811c8de30b643784a479a5a3652520c61f2fc9273601189cc8de7025c3794a399df25d0a511c61d2d5125664ac96a49443185cb214a0f9a5e36ea4f9c0d119c926d6bfe8ce292f33be46564959ad5636d42738a92924f249c27284e11365249e4da84ed16912426311838c91a3005cae9488180b60ed2376c681240612ccb90450987961a9c2498811263513fe1d28d12825b1a140969762897f148c4bc44798efa581cb044415a18e551c41082d90e6a560415641538a423402085cbaf25e22f32069c1950222064a00bc0d3097e042c311801702a60e942848923082a47ac20744158cb61b24680415382a6034c25f86ad001e0cf40858623002e008c1af838d0dda0b94173849308f202bc4688415044a0a4c01a82fb129a39ca20ac0af09260d7c01182ab04de105444084ff06de07841cf84b52e86063a468c92708311bb60a980d30c46042c1af84bf002e196c36488d1055a32a494744bf897e005c23d810b01a6008c48488370dda0bec67b8225074e016498d490981a60d7c00b848302a611ec08586231b4e47641378ebb1a0212fc00b810b1cd6089225fc01708f6034c01184bf10ce005c085890912470e94ace490982a61a5400b848308fe11c408580d30c4610544938922882b124c1af80230f0a02bc155826f09fe3a0c20a44bf81a60d7c0a9801708f6) (ReplayFast.packedGroup 6 0x4b60968b6b025a3f3c4688ddd0c222ebc099801722be208439a87710f7e169a096c32d1fa204b419688d11f9e04a415e8fbb082904b619688d11f9e04a40968fd108350cb64688129065a13ec486800f22be20ac3c882f51fa913ee196861909f6003c468915f10421cd43b887bf0d6214d470d46b18266169e646958889f723447e7853514c9106ea6d802308263eec374861b0d0a2c94ac3813309c21b0c37c8b190ef21f0423f806d24325624558917b0c6e33f437f44139f762afa196c1291f9e234430c832d121a104c15e84150d323a4417182d91196551a20acb2525e22cd2209c2bd08264bc409988611669104ebf78b24857b2afc15e9550865b0cb43068fcf11a21ab47ca8a65152a29cc3b787710dd2561c81287891c7e11fc72c432d86be04c6748832d014e017a096cfcf11a21ab4a06813f0262003c19f812d082a104a096c00f025a5394b0186af164a5d8c4d6412d95ce04b44d0441591a23f3ca06813f0d5a04c4007833f186e04a43068619082a106c1af805f065b0cb4520867d00423eaa20dc991152a2df4539441595ce268455f8a6509ca1a641af8414826323447e7813f281a1ab4098820b83be3642098c20b29b6186429a81308827077c712420b827e23447e7940d0d5a0cfc726413191a23f3c3588a64825323447e78129002e2e345b8412991f63ebc4688fcf08362d9c4db8acf11f629fc30c94db001e2c3cb018acf001e2c3c1768699015218640b488f90d0a0494098812926361eac1c98b610df21b0c9ef81fd21661dfc39e8b4d0826548c0d6820b1ce613ec92885a716dd106e4688fcf159e23ec34893150a46049420d49b791a23f3c56788fb136e30745b384eb147e18647d78a7e983b23447e78acf136e04ac47d86910a46106e20d8fd691f723447e78acf11f6005c5b886111f722d5a47dc8d11f9e2d5c567813311f654b460e8fd714820ef430f8e91065a0084055867d1f563834b728c969faf23447e78a7f0c32230c0079603161d35ae1cd84ae94a70d7c34a915f1a9a53e4410836105b21cd4a1a82ad032e35aa20dc35f083514d617a832d877a290498892db1d22294c00e81cb03465ef47068535083a0cb27ead2db2b863a422c5c133060e162cac44fd38aee36da7e8c00f29b53f3e7e7800f17813f3e30a8fcf0bbe536a7e7c8d1085e18545e085dd1f8a174450acfbb14293f164268e73143528565068e7314293eee34287f692a7186455149278152105c70846b1924e254c3588e1a9f7304cc46149578066255a462c6e9118908162bd82049a133424a5b483d8c4a20f27dac6910ff1334e0dc8cd282af1a9c0ab4b178ade2c5a06bcd0f01ad16fe1f985be94a703cc5294ad18a422b443d5495392a6185ca064fb189c23dd27d7c27314823d3c05c801d004200947d5867d129a4c427d5c0bf1c1a10827d3c6271cb9197e32f879e8c8315dc3204f95952a2994b8e8a729ed303ecb514e238426388a4f8c61513e1385e20e81ae9a1f026c04f8518984319546b19696924f386c27289118c2a3082462c47f0a3e2312486c6151c36186455192f114c92346afd8230894330f425048598d56058c24f8fe88def058c38645058c4e5cc211dd6bb028908c628282310476248c7b48f9510b23664ace45058476248c2828f68846308ec4918f690d5a14147ca82308dbb124c25145058a46364c282462b8ae21874304890d129d120616e94f885a70e4cace423b847618aca4996ff05a618947b486ad0dba0d144e5959d0ea6120451746dd86be1aac312815f12223e24afb959d0752322c33d867d20ca389c42e81d3013a3cda11dd6ff0c560d7c312823b05a63da43558f270d5a1bdc1a288cf05ea1d4c1b0833302c633dc6a6892685a7385c169862b06be1894b7f8e17292608ec35683451e4e536c468868f06be189479a86e91ed21aac79382f50ea638e4199836106d61b7468782d90cae3ca6313902a9c2f3c9cae98f690c56524c79386b710561e44488836106e62342488c35f0f012346308807d1eea2d6a37bcf6902be524c31586251f561ba4afb847f00da521423691828c5718aca498f271c2e2342315d4932dfe18ac79386ad12223c2c37b95c1068a3e9a488c8d11e52536a468cfaf11a118aeace83930c56524c7938e17122118ae7d594930c55385e34a8e170f3d3ebeaf98f752be1244635b88210f7e574caf989112be13eaeafb8f851ed13ea60a181949f4f04fc9ed89531c99366624983a31b323e661d583a3097d3e5624997b92f8a057cb628ae9074634aa7c4cae92bed081617b82048a0b4c546208493054e1412517ca2f0b393e160af8ae89f031a3c60d4f7788c647627bac1330d634eeca5d86b09ee704cc9dc971c9ee303e41564f6f89ce298a7b5c62505593da6a49842e9e9f290402b83bc9e8f073406f4f418d4e34c279dc1d703b20b8279cc61913d93cde24788670ca938e671c94349e6b1ba416f4f31a7365842096c4e502593ca654684e12be53b2e2708eca9e4f524c00b4f238c3618d403649f18c3227c2790c6350aee1b2c2e0889112d20c9a78fca4b130e137c51e41ff83fe352c0678240800f02740118099000d3c6e36497569e335b445504f17a31e1032003c0070d425ce2787c02d005e1602785c621243117f68ff91eb055115962fe947f0ac93c0e20b89d49e03)))) (q (q (ReplayFast.packedGroup 6 0x147c288876b29e90ace31080f50dd21944a08846928ca50941c09143056623144a342b38c421ba4328846922f64b8404f82b301fa20e411988fe85671ba497086210b3a1a3c79a82990a3e53d42888275926a0d7207ac6212b3215c462480f508fe1ba424287e7112207c46e640f58c42566462480f507fa1174a12827529e203d424186212b3215c462483fd29261174a128275013e0acc0fa8e9d2e66072426b42b387fa19dc22e9425013e371ca8385170d9222441e4816109ad03d631095991892524c02e838108ba50942b8809f17d203d47c092ca81eb1884acc949308ba3124a12857101ea1a3c02e809f0702306a07ac6212b3231241c0845d0d1e15c4a4994250fce125413a88ff067e420c243810101f603d407091390bd61a8c27e81e703ea0cf449c82b31dde3bb415d81bf0ed2359c7c68d8b1ea51da6742876908ae26d404887a921f926d66f48a4d19fd1ea613f8ed08ed33de43b48dfa85673e846b68f9b1f163d5c7d18457056513f631095990ae2312422e94250fce125413a88ff0a4213f219fc68120e2047c6e3427588ba027c2b88e9f04ea1ea424380fb1892524c02e868f08ba509404f83810ae23a7c3d48c1b04ea2fa431087e70f56170c33c8b371d9a15c404f8e9f067e1ea6374889110c90cfe22e8c49284a18842b882750fce1eac7658381013e524c2e18693024a517c74f89b50a22017410385ed0726149c34791391836132c3d4833f0c4e191c968835f19ca3cc472d8a6a99cb3cc47b78a6a867f15c431086050406321c19f8c151272339477547a9921e11c420885c10c4e501499b87a89d9731241c086210ae209d43f3809f2926170c349812528be3a7c22e94250a22081c2f683930a4e104476586270c8e4b441af8efd1e630c1c99b876e9dfb2b8452e868503f93b2e6248381292626d402e85c1121d09d674f8571013e188424183c904ea3a7274fc45d189214f4a124917973618a45ce4409922e51942b985712b22102248bcc492ae924464888917159e083c53f4e7189aa135c24d908a9ac7358cb4e4dab94ae295458e90c89a8f003c32f49538c2a254a69bd42925221942594c3ed25222ca268ccd3707b20fcc69c4d17a62219f405f42238736088a408c49307460eac2f8472f8d16526a263c3cb0d4e2042261c4c3099641c2260c4c7098241c220dc821103e1f44812841a81cb03946d542b381d20acc52646f38de61cbca104d118e321e5c22b8d171a21301e7388c131a8e301c68c4d379dfa0f9c69b4d29adee50d213cc2790346556a5f4c0c924e51236694848d07c22fa2610c6e9184107564e381d515c13a1603080671ae139a67ad84571ec5399e007902a9cb3008c04f809d28a625c272aca8f1c7f0b7414849c987520e844e488ea891b123474f4e1ba7365b241aa4dc58d1e19ec2b986f78d56306437b80369393058c52089c9048128265048da69b3f41c44db4d0d9a1a223268ed7c5078a321a686d0d1276d29063558a40992f4b6c762460b827e399c8028f6d1a1a182a44ec89d00125022646c2f92a0930de1d28144983b58c45e34bd78c42257498e890717ad3046314861323512f0623a90ce971b125434893fb29592e1e0f9823483db166c2ce805d03d92df62948b8496e30e4c757490d83e624325b7c57d1caa360a5b3c1e5075a3d0a5a1c61b05c21942093c687024d2c1e0998bb695a704cc5da4ab1826628f2551c13315352a5644486cb11c529962498b071b1d26b64d6897304262622529c12b1325290617c9710947f50bc6b54a15876212ea503c2f525b527a62be8d1c936f080471349ad842a58d2034c10100d124462c189e8853b0a74094490dad324e5c32b48fba55a51c2461c0d901b6190a430c67f03d92026320814e8ed703f4119463f8aee18fcafe46ffa0e200da358c6b11b8a39a2358c1b503723a12357c5f515a513965c384e509d62b922fac03529ed084630b82108a6b1a1c30b82152065141618382eb09f7081c7ea44158c4e0b6420a443384e6393a20dd7bf0a0a4fc220acdf100fd104e3139688857b160c15e432d87323b2a15ec129040e0af419686150bea1774ae497c9142a10ba196cbc10bbe185409482072b9210bc3208a06857b2f0400b85df0bba3f12096c41104c21822094c12d16d604a4096842f11a2183476a801705ea294a096c12d057a0cb42098fd11f5e04a47e788d10d0a10543fb8a72882b02a424986850d2a1b0c39e8415240e4f7c3b587f729e606c41b08b19135a065c092878526364c4c1cf86d7121d105634287f71669104e094812d065a23447e782bd0c32104c7d7800f0c322a8c8af8d4d104220a41b087350ee21f443f482f5101210540d583030362065c334843308720d5c9f885470dae5bbc1ef441585ea0494095891126264c0caf786d71e61104e7e788d11f5e2a8c5398d3f0882049429487ab07bd0cb6094832d1f9e234409686191f5e299215ec12d262a049409482bd065a104c00788c288274c5409288c300464c540928c411a261a1430d86e9008a206c293978d1d6e539448086af0452189c8d4432d91a23f3ca6d800f08250af609688d11f9e04a430c82bd065a1aac30686910dd20e341af93cf05ea367c8fa890108fe20e2196c60d262a04947e788d1065a4f143b790250dd23042196cb4314e50af63068b4314c9) (q (ReplayFast.packedGroup 6 0x199662486350bea50a2155c6e90ab61b4c3a8917b078602ec094855d055631249d385b28557157437489db0ab6147c05d86d3025248c42c682ab0786196c36b874128e210a408a935687871634155855d0dd2156c05d812924621b4c0ba851f13b6275c02e83c3075e000c017837f22f61d442d980171cc210b473245b38c6e477c26b458d8aba1ba40ba80bb0252361c4ed858d00ba35622c6c1750aba02ec0948d8707d90aae0ba86e913b60aac45b813312050aae37489db02ea02ec2ae82ab096317ac5fe40bbaebe02ea155c2ab15ae01f479d85b2855704cc5c0812b1e7626f2134cda107d902ee15586e913b605d4134858303ca538405d82070b1a04cc30a8b8320ea12c22c9c1331655163630a92fd0b1a35ac33287f50b2516365c193c909634db42c68bb70c6a2ed2155c2690176081c0ba86e90ab6147c4ed8af315da2b84155848b1ad628fc3e1807d0fe618d42c68b0484d302ec0ba86e90ab6147c4ed855d04d22c045798aed15c2122c1ca82ab280e252453542ab8dd2276c576817515c20e542ad851f15e6122c46b94e10aba124479d807d0c22105c4388833034a534a134c6e913b6538405d820702ea156c28f855d055612c41c994b7139e09a42488ad3026624c479d887d160d09a605d820702ea1ba44ed855d136a1ba44ed855b0a3e05d425889cf072652dc05d820716722e6c499880b04d204fc18387770e7606c421b83451c9109a648a855d1e762e7420b826896730e5425849cf97460e545c444b1817605d4374855b0a3e276c4e78ba3171204cc49987c7096212bc271848913aa4bdc5998d3f16c9273e37489db017605d42ae89cf026612445f694e1040e189c4988f3b160e105c43e90cd03fa2b4c5958a9b296e439410e8028939f081c49987c71e9a26d65c183070eee1cec0d88eab129308746c38d589267081ca2642ab83ca2f145d8848b0266532a05dc1750dd2156c28f86d70da6276c31389332ebe079405d8b01178a2ec42458133218612bca0380a10f862abc155880104c240e40988bda8177157437489db0ab605d4499975f1292079428f8627139e235c5058af30bc202ec03e8f3b068a26d24e7c6e913b6156c0ba89332ebe25240f2851f0dae1b4c31389cf0bc2084c5b349cf947a290c099848b218635ac0508ef50f860ef415588012c76295a4a4cae1172e28cc5c186150426569a499c6e902ea156c36995fb2b3a1674919953282eb1ba42ad855d126607643698b390aba1ba42ad8ce515d624cc4a481750dae1b4c62c82ad139e219a672c55d12662524374855b02ea1b5c369840503b211b46728c5910ce037c1688a0899cb076459cd27524312ade00d802b11ae24c40a181330e8124ce374855b0a3e276c0ba8933080a415c09f8129081e473440984910e8124ce374855b0da64864374855d13b604fc0ba8129270e59941ff8813092246d40e18345046e38dc7268d0b04b2261a0bac6e90ab6147c36b855d19ca4e1c69c805d078605d48f5840d06fe0b2c236823319ba243a0bac9490aba34e467293870dd2276c2a08169221e0b2c85d893308da0ffc11980df02ea00aca388b39000638447098e151a0a112455b4b399a2a2ce473281a51d652ce6216900f2022366c59c89d09a2b00ec0218d149a7333949c386e9221e0b2c2ae8405081e11b48f5804f20c206141198949217605d47268ead034a380a672c6e90ab61b4c90c4b39889a114c8064ab7807a2742526c5112ea5283e00f979287c3283c1f08d3b07ba34f21f0c3e107ca3c4a507cf071a720fdc78449b5827e0eb409481e5092239124b1caa314d52316bd088c52f3e55745354935802e40aa462ca512f3e2aba373c02f1b2e20622e7c94f2616415c2e746bb8dce1aea292c6c30a4a1e7a45cc58b26951ea67a78346895b1dc43df84ac8b171efc3b8858b2f4912b6181866909591dae1b08a068ed30bd46ad45cd801e598a289c12b2b1a0dda014c6a90d1e00a46e4450d802e534227ec6870d162b6a134c611264902b61af82730159052e31080f52a1a052c21384211892524c06e80cb08d218ac45c8654829703d40a586550c425434a08859d28ca450c922805d12f1052e310950d0566027c347814b2036144c28584fd04d252dc2b7805d1b6e43dc28686352cd11436211846912c50cee10e821b006d09a627e86212a1a09a410e8a0e84d3173427e9397221e081c0a5850b0a260acc80d82d90c42543404f868f2b26067ca3881af042e24d470b857118925b9406f8cfd0d02251c02e8c3d2176038408e8caf03ce19242868269031a0a4619d86a5068909a60c78d351fe60f4c3b587010eae1c64a2f82910ed20aec1348e251ef63df462b8e7a8a1b15c404f868f0a191dae59c80768b9b13f4103814b0a16144c159901b032e1884a8680f5013e10449fd9593141e352c01b946512ba06bc0fa887f1e02181431384b9072604942e6876b1dfa2b1c9369205156d1dae6ae830689fb524c0a582b3203606ba0a5c6210ed616743b584fd0d961b5c0a592ea8ed71884a86867b0ae2582c78d8df68523261c14889728ed335b47ab82531f450a4634282908e7f0ffc26b450d8a0e306c39f81948a0f306c0b344fd8c425434a32805d121d052e288850d0a0e052c07a86210ca24b4414c892909f919de489835c89fb0a643108274867f) (ReplayFast.packedGroup 6 0x1abc3e5870718ba079c6a946af807e327427884f30a8604a42608f6288b3079c206406f856e01bc7b08f5f094a0034b32800d257e37a41e9803f07fe354c62e87070f9613c42a18ec920aa3d8a037cf5f1eb25364202905700dd0ade15b84591eba3d6445d8507886237a222cc00d08ba121c15b94d920ae102c1bed18f1d910ade00684b315be0adc1e98f6506fa4114adb845d087214f447f81c920a510e62f580231eb6003406f82e1055e3d9c2d48459171d0df615b84031aa6003456f8f5b1ec2016c7ae803f02e249346f4432b9f1e13ca15bc00d15be3d6c7b0805b007e58845f48dcd1eba49346f481710112354a158d21d1d4d079e0c28ec882e30f94046c37d08a2461c62e403f801a05a4764803f1aa633640e181dd007e354c66c8f6102e238ec0b481111a9100fe01f8f5f1d92079c2a98f631ec205a48238f59011a10047b28f5b0e2e1e643ca918f26e638ecb928f2483cf3b240f3918f1c75099e1688f50822f04fc09d8117096d079e7b08ec902da418c73c403f9d9205a400681db007e05a48ff8ec90386099a01fc03f03ce099e66c8d52807f00fc7ac8169001a1d620f3cec9038605a400681da81e7016c84a40eda74e1aba046c16901190396227844d1ece31847b1408d801a023203cc4290a2201be2158f5c807f10dc6f4400d8fea030c065800d01923b2444c8f531206354c04880610a4e20f43d88f5f01c2326c2168439086e3d747ac83812eaa5e3452685eb1d4e00fc7b3844f056e01bc62e87010f461fac31981b72c6d01be4818d531ec2030c64e816919b205c471d805b00f20444037403f801a1ec47af842d1eba10dc7ac97550bd6030c06580c91d9222647a989031aa620f40768f51056209fc133803f0eb501e606380c300b60444283403f8e0a22da006c00d0f623d7c00acf630a863d82006c7b11ebe3d8c03c8f5b0e8a37a4764800d085a3d72006c00d01fa3d4c07b8d530122019c3d88f5f089a20f407080cb018e030c64e843701da50447ac8f510702509415884230bd600543ad912d0eba1c14387941f18ba00fc0dc8e7902d2017475381190a0d005613f82b100ce09949a081e7002a3c946e38d2301ca06e40de8ea7023239e2076c43722860e047ac400d9ece24c404880670f623d7c226883d01c2032c0638c9d05b20adc07687b70f6a3b2438287eb001a36fc07b803f037a3d5c7538d53113e39e462e8f5d023205a421b81671eb20cac74a90711b8d00fe6a99449007e3c9203ccf6300f203cc7ae8931070e0adc1588f6722863d42079c7b11ebe113407987b70e0a2454498cf5301fa3b2248ac83d0e8a37a445b8d53120703dc76448b798e6316a079c83d0f623d7c2168de901e6331c7a9407980f21fd66f4874581e23b2203cc7b11ebe3d8c22680e1012201e473c8063037a1fd203cc7b11ebe3d8c226883d01c2032c06480c31d9203dc1268d531ea600ec3a28eb500f11d163a28d52913f1ec42168f5e8feb030427b842d0fe920f63d88f5f1ec2202e1fa8f648feb415c7ae47c387e63d923dec3fb1ec91ec607f8ec88e8b31cc7a9474184ba581a371cc470db116362c6882a8ccb081c793458d8f2245ba231cdff0dd608cc8ef8122887b2ddc231843d176a1a245828ad30cca1632363d64d286d199658286c708c61b8c3d482070436087433246e38c222f72363cbd9087a2ed434486150df21f041118b048b1b481cb01886f06c22d1427fc197286d10f62318b77072a2f4c311858d087a2f6430a86c3240e1fdc39e8361168a50dc17a8a07032e0dd45ee81ad04c252f41b4842d0db6433a21ec58d072a118c4b584ff040e086c10e8b050cca1b0c3bc843d060e2e6c0958bd713c110f65e984752b6210f44f0466588c62ddc4b586110cca2f7431382732ffe43343a28b4505ea158a21ecb7708c60d7c90387f706c210f227fc58d16ee0e545e984631f5e248c5ee8b9b0c2211d4ad887f7219e278444f8b44872b0e54231ca5516ee2acc16e837715662c141078b7705ba1e243af8d74887b1e045a243958c462ddc374839506c21d04313835f071a2ed43448363168a281c17a943717ba0d540cb82610c220da44188bd9217a1a3caf682df178d0e563a08ea1176a0e54313896b087a149c23781d328261b8cb63886705ea210c6f393110e6a02840cb92e5160910f61ca843d17b202ec23184850c9620f4b6392391bcd10f675080bb0c9611c423f861508790ece34486c6872b1ba431183950f622ed21cac4ff17361d042528b0502660e543478cc1187234cc09f8189076650a46bf439586be04cc374862305be2f1c24583951ee63d345a287bd140e50dc85e961b17b91ec6348852325d113fe27f8bd90d0e2ddc311921905b2185482144ff89fe2ed4344896b19ee3c2c16c87410c4e2ddca2890430d3a18445a28ca317b91d06311835f071a2ed43448b770e820b64332941c8e83188c1af838d0dd2195c238847f0cca10f65da8b9b072a1a2441984450f62028421e8de708222f749518c1c8ccb18543088bd91b522f722d9c26b055116363458b04860b4c541828d1287871a3c34042aba81a0af4248417586c628320aad39b02a902ee3a886e90ab61b4c8bd851f0aba02ec04f905708d216cc8a340bb85561ba42ad86d30786163405d812902ea19943a094b71b12166a3a0c31b16d5))) (q (ReplayFast.packedGroup 6 0x56dc3d5847f28ce1f9c2b883ac81eb11746a98001020a41143d580f4820b15047b080011c7600f401f8f5907e212a4bc140f5870211fca3387e7075a165c4b640f387023bcc82b40c1801a4afa046c091000238ec01f800d020e06f488882af04663b2203cc38100a2100c8c24013a5c24164afb4001802600040468d1300f239e408880131eb23d8409e8d5307e20302046c0791cf2004c7ac8f610002150401f87070f96344c09e8d5307e213d400980791cf20004689811128e204a203cc0131eb200fc04681131d4e03cc1be8d530082495c03c40f380263d647b083ef1ec902360098f591ec2003404683d307e20482046cec9011a3a9c7b080010a8200fc006921d0e4641f43e6870709e21294060918b1aa5030601f80f2811b018c0098f5901ea3d8c0de8ec9011a1d147af408d802610a4a6c813f030a354c27b808d1eb6003422f823302860abc0008541007e014c02c8de91e4a024462e80e30e0203043ab845b268a099c7b340f590be3d7476480131eb200042a9842b1ebd0236000808d0026344a046c00d252a37a40468f5f077200040dc8e7901ea041473441b9811a3d7c7b080131eb20f5c000803f027a354c62e87010f2e1c5c7b181058aa63b2207acf6100263d641eb80010a8200fc932879d20fa1f2c90e84f51d4e04a40899470811b004c3a28f58802700042a0803f001a016c08292bf096a147c6f480f51eb602340dc8f5d208a17b47af855d1cd2039c214905f0d6239e400991b0811b03d47ad8f6107ba0f940468f5e81eb041425a80f51a9d06e600681b9001a4afc6f481a79ec200fc0b84105820a3d7c0d38f5b1ec2413c6a983e5020a3d7c8278d53187e37a402d803f18ba1c0438387190f96070425281430222044c1588e7883833d840008541007e13c20dcc1c11aa504160d381b9020a11c41be840d2e4107060f39188820b0e047ae810503b906e600681b907023d7495f81dc837312cc2528f5b1ec20f7423880010a8200fc27887c90f2e512c7ae81b90a665d4a0dcc8bf0ab9069e0d381b91aa5069e0e08f5f01ea353c25990510d4e016c00085b50dd24b440d38d08838304146f4803b1ec200042a0803f085a3d7482b89d1089a14cc7b141b980b600341ff808881eb003407a86ae820b003494a40f5822239e40898ea7007e03d41e983ff10b6354a07ac1111cf2044c75381b5020a3d8401f814d20fa1c1c76490811aa61ef462e408da09e354a037d057099d0006006929500020df46a940019bd200040898ea7056e0f4c01f8c5d0e021c640888458800301c4037800128e225b2000c0011eb20adc03794711eca0f4c6f48f250b1204a447440799aa600fc03d8c5d07d1000600082b707a601bc01f805b08060ff46a98f5b011a01e47ae408d9eca56dc1c0845d076a03d46e7843880f330fc0468de8800301bc03c8f5900b63b2482f8000834f008c7b240019cf2000415b8f171d9100067af80011d9211cc0e0400183723d8c03c8f591ebe0adc037800d1d92069c73c8001089e112c2248f671eb63d741ff809f04723d940728939105e18e400b8a4a834f016c82f40019d9201e47ac805b00de07047ad8001036a069a0eec42d1bd107060dc8f63038e01e47ac8f5f056e00fc00683ff08d63d946a9802301d6037c157870e80033d847af82b707a600fc00080130e020df45898d5280271e5c38c83bb002605320dccf5f089a3d842a1852700f23d6402d82b700de3b2482f8e79038206e439f8d5283730f4c0dc41c1837a00fc38c87d9243a14c475384f7085106e6075844d0a8646c203ccec91ebe01e47b1844d1ec2150c01f800d0f3239e40dc81bd1d4e10a40e084f703ba14c40c287db1aa61c14bf841b980f23d8c7b08f5f0f3239e4226854307260adc1e9806f007e06e490e875d0e4641f47ad87cd0fc21c1c27a85312fe213dc27c8d531eba061484b8f652c9231242dc4799801a05e482540799d92463c00682b707263b243cc8e791ebe00fc6a997f10e021c6403c82b08f3302149ee475d9b5a318a3a2c00d086e1abe94a8de887d337a449c910f12d90ade7b0806f105e04945a582b716da52bc17689fb27890ade037882f1ec25bec4e541218242354a0d3d4c51d4d03ce62e8d431bd101be092803f094a0adc7af8f6100de1abc73c83e90eba354c07580f315b213c43e487cb0e321c1c90e8c5d2f2e42d40d340f381e63d6c3a2837f096a12cc15b8f5f0eba354c0758f6100de1abc73c83e9007e003464e85431d923d8c23581c72d8a420c3cc8ea7243a41f43838c5d2f2e37a47928099098233b40ee479980b6026c089890a8e8b1d746a982b71ebe1abc73c803f1eb25364bf887010e321d123aec06f0f310fa600683e907ee3d646a9805b01111abe7b082b71ebe202c7b082b71ebe03cc7ad806f007e13247b18543137e05e476440f39ec20adc7af800d01e61abc2a18ec91ec6071c0bc81dc81e703cc15b8f5f00de39e43ae8d530f334204764475d807e50fc83e87459d9248742148ea681e70adc7af844b077201bc01f800d117a03cc73c84d70a7a14ec06f82af1d9242046a980eb0e1f444ca5a8ea681e753640798ec88d5f3d8415b8f5f07ba01bc252803f137e13c40bd87cb287e354a22cd21d1cf101be1e98f61056e3d7c252803f001a3d94011806f252a37a422c83c5190e) (q (ReplayFast.packedGroup 6 0x4dcc08180c701963084364968d068659840a5804909ae044408c892c809314fc0d091ee808f010c1ff83a50806127c019802b016e1df4a2f815901065f0c26b9747008e0124b8197ff106901260e68a4d05c24c2a023c599085e10f419e80b700ce524452d846f0c8647648c182cb0d96369c9604043893e00cc0158031016e1df4a2f8c490086290402386dd02b2020c217843d28ca19f433a948520ca2174024818f106a02dc52080671dde16ac7789413033501262008621093e00ac8c7883902461554a5a404780863124019804f2236032c07d842323fe37e2021cc49093e00cc0158031016e1df4027945f00860f1c20080470d56058c60c8703066e074c03c83450106037c1648654808f517c02381590681011e8e7945f06865bc46b440438062013c20280fb2236056454c403f8b4616741d487590186352a01ec17d26b5003606482cb2a11000676480011eb2011c00a83fd1ebe010c0588f5c8003000471d8f61095200fc0338d5300863d741bd8f650b7e3c940068431247237a200ac0671aa600547ac87c3002a3d6403380471d92010c7ae80011c7600fc0068f61263612a44de8191099a10c46f4803d0856493c7af403d8d762e0c9188128802b019c6a9800d1eca00547af803d1cf24afc6f48061000238ec08380671aa63b2401f800d18ba1c0438c814d037a02347b1403d808e414422f8f650046000471d80671aa600f476480431eba025c01f800d0386132403091df1ec60abc229804b1eae06fc03a80491ea624e40748a5e80eb3d5c7b186db1ecd012e023845f1eca008c0338ec9008600348fd88db10d659a49f389390aee28c200acf65000238ec0338d53007a011c0218f5d007e112407583f900ee1c2c3dc804b1cf2132400a8476809700fc0338d531eca0fe40008e3b007a03ac03b87010e321c142388023008e0dfc764800d1ba648740de8ea71ec611acb62804b0465019e023806700ea3d7c0218f5d08563d6203ad04f1eb2010c7ae8047080242bc2834047808e01d47af4047808e3d6c76480431eba000471d803f016a15042a985571ec23d8c05e80c102fe354c0b883e51bd2512c61f879d1eb21f2c9a640c180863d740008e3b2db64c4c9518ea709f2098a05ecec9001a011c0e181db02be011a05acec9008e010c7ae8f5b000238ec01f800d20c6354c7b0817107ca37a4a258c3f0f3a3d643e584a909e648e409440b1885a2bac6f4407988de5b1a023c0011c7639e40218f5d1eb6114401f80791eb210c46f491cd1aa64fa402392650f3a1e8483e870b016a374a03cc0751ebe3d6c764800d018237a403c8d530806135c046c5532d3d01e602181a71eb901d60218f5d1d9210b42158de915d63d62030c3fb1ec1012e06c8f5f1aa603ac030800d00963d5c0dd970701ca22d46788f5080970b5c43586548087010c6f480750096039a03ac0791ec6010c6f48f610822354c03a808d01d23d7c7a980f5221e3d6c1f280011c7600fc61f81291eb212a4195871680f3010c6f4800d0162000471d80bd1eb2011c03c8ea70212024c0218de91ec200fc006827b020a008402580552c16354c79285eb00c20fc47648239055e09b47a881eb04ca1d6c38286ef2fe201dc1bc8f5f01ea3d6a082c0431bd2039e00680ae817b010c0608de880f3010c6f4800d00f23d8c42f801d015d01e60218de9082201e47af91cd011b354c075807480f3010c6f48411001a327422e80791ec64734057947f1aa601d401080e908463d4c764861f053e1564a5a40798a223e7a021cec90822010c0908f63038e003404f800100f23a9c2889023034650e408f819108c501e600081a51c75010e0068c9d008601e4200810480f3010c23280011c763d7c0d28ea720d639e403c94191ec501e6073844d0119019e0068c9280873d840008f5b00863d6403c8f5f07ba04f2021cf5b1ec2019c05e8e7907ae10dc0218f64817b3d840008e3b007e00340bf808700a23d6498d891e80cf3d6c7b080011c7600fc1e9813d08e201e47ac8f650952010c73c817f00ce3d8c38b879d0f9606942798ea7001e5b6a033c55320c5010e7ad8379000238ec25480670086024401f800d1936041c0c28f63038e06cca19948d017a16a46e9813524a6370438d872305de3d443ca87cd03d60e7438a84f2836712a43ce87cb09e210ec867418598ae41fc38b413d9eb63d840008e3b007e3d7c07381a51d4e41ac73c818503663d8c2a1813c836714442339078830b00fc2a0813d1ec6144442f80332ea504f62258d11236104866a980e300e904161c3846521064cb4aba9057090e37542bb8d951136515a07acf611d92000471d800d193a55d482b87ab01ea0ff42008f591eca31246a984a901d23d4c8878f2512b6162451b40f5a0ae0e1c232848712861ba4a338f3506be159203acf611eba000471d8d53007a00fc03a8c0d1ebd01d62938f61000238ec6a9803d007e003422e8075090e0f4c03b87010e0e1e5c38c87a30f96315c73c80f52b6e2b7c7ad8e691eca10e41e081b3039e16a43888f570bfe0aea07ac45d001a121c1e98f61000238ec7ac840909521c5c7ad957520ae1eac7648f650bd6027c01f800d23be0abc31c8f6708b618cc2d288cb09e501d62a08f61000238ec6a9803d007e03d403a87070f9604149a78f58820b11740008381208a) (ReplayFast.packedGroup 6 0x6e40ee81e7aa1a10820eec5712ffa1884347805f28ae067c1a68e9c83731ba49e9857118fa06e20e4c51f0a6615820dcc0c9037107062b881bb817e288a0dcc4851ac506de8d58c7c83673a2c82141a7840e04a20cec6ab2dd9066e34d8c10830b306cb30417f8d1e55920b8c1f5299105260238000827b29644fc89e7042a284a091d661250501964d6806482431b643398354823f0a3464841198002011c21e410f89222502084c571017e086c10e97ff083e00da082c3931d61040e245841a81eb081c6a340eb90fa01f2073c19706c250da072d45f134d038e116800080d70d841b18a071329012e05a842f00fa012cafd89a1002e1ab41a28f3f135a183c2b5915f1042200c40f90250182189c34a88a712ea0824342885100d60d84a368527042e3efca2983511d5a167c3798489021e19aa035c35f05ea189c03588550d523e8c467943706621b6c11e82c103923f2c51c84c91f6e3f1c1eb8999079252ca060ca270be602f61b082610ed1012e05a807d040e012c4d0860f0ad61432025c6ad016a005c1a28ccd085e1aa442a856f296e01748af881f204a012c3138a2706c2233c17a81f31031012ea5b805d0ade3554354806b0b8a171c10f837f0096127c19d40b5af6602d40fa80bd296e0174171821e817b02d41718220816b1ab41a289752bf626842ef8f3f05c626b2058c67b0b2e12f2037ce9500dd01de1c484ce80eb01d4372881300eb01d40588ba480eb2eac03a8a93146a01dc00b85d905c62e9a03bcbab11a2081c03b8b23273e2b92058cbab057a01de17a807515260d7c03b8ba91756003c8af94db104e183465587fb01622e9c31488831cce08ac1b086ab0f020d1419740b18d1e0bd403a8a93123657ec2b7821b03d901de5d580751526003c503836129b6399c3138da90c2a2e9203acb550c3228d403a8b2315ca1a2c0a44075a8be2eac007915f10561e44b22837680cb26444d0820f130100e603a877d008600fca2f868f07a60c24520800100ca02f403b800f062a10f42d680c101c6282c05a8deb19fe37ec87f80b1223a00dc380803900b201ec98e8003025e28f2071c07700ea0004a2f877d001e10f42d685ab00ca00fc021868f1272094c6b88d7d01622724325840e818301d4520804300ca1df403b831506761aac0fa89c91892427c46740b580ea00fc03b800f00020c242c183d3016a357c87f874f0ffe17a205ac077001e160c1e988e881631aac0fb8db320e101de05e807500020c2401f83d31af602c405a8e0300ee3dfa05ec03f00ea010c0328a410d561a3c02a8d4b110e43c410f8c1920e20ccc262840d2d4e102a05ac03f00ea1df4021806503ea45fc4e48e031f5a10c42048fbe816302c40b2815f00ea00fc49c806514821c844458cdd1ddd02c603a80650d561c84199406580ea0004184803f013602740478099013e008c7018d7b1efe3efc75680e3057201940588e871f9a06d4086845480ef48d462d406582be00fc03a877d00ee000404e80231efe0ae46bd80991c06038c04d8ead013e3efcbfe806528be02c40238e5928a613244348fc71f9613ac66940b1affa034406780750efa190a03bc09f00463efc04c8e032ffa027444789671272514c325842d1f8501d6021803f07a607cc03a85a5079611e41848e8500ee026c04e8099013e008c7018d7b1efe3efc7db8ead01c65e04228879d227a41f48368e8706523e8c0db8cf080ef1a3c03a856f008607cc23c968d11d652da03ac043256e4e3406781f31392519402181f3272e19f4b4c85c11c35010e01f959d2bee57ec31083a9008601d403b896d145e058c0ff407780ea010cafb85752bf6567401f80770d425a6418f8d2480ef010ca2f88d12bf610f4afb867b292600fc3478af100ee033c06889710c8618a41254077abf657dc33d868f15e201d401f959d0752010c33a867d1a96058c19b807710d60c8203bd5f70cf601d433a816310b901d601f80432bee15d4afd8243153a25b2033c1330765010ea2f88d1007e524cace95fb0c420ea403389f72bee22546a580750906322c23d816110ce4afc021407586be295c3088895081a0f1c8c186c900ea19544338161033a41942938daa80eb19248ec82a480cf2344a2f8923147a1a24ace83a92bee22546a5949314ae57ec21e86290d36184443e90ed2352290c1b0852702960684c07404b9b6e508a021c35f1ed500fe02188d128be1a3cace95f72bf6248c1ff83a90cf619d4a42803f1a965c5c0ac81112e760d0488d80f909223e447858f1f1c9500fe021959d2bee0ffca42862111a2517c04e802b0132008c32c803f1162060c9ed4043816e1df40258043019e0344bfe864280c3008c04f833d085e3efc49f841712e1010e021804f1a96519420185b103ea00d402580b70efa1a3c03380f9248a0184b4b8c1b0c55019e021804f1a9651941ff84030b6207dc01a8887009602dc347911b24ea3c2c9228061183630aca9a406183ea07dc85185bb06a9012e021804f0096352c44385b128ca00d40fa84030caa4c0407c928312f1012e02780c322364ecc1af804b07fe0182025c62100da012c328904f00c31e9ca32404b81a2033c066809f01361b248f784d72a6a3b4c77c4049805600c474c4047a922296a021c68f00860ffc2cb8599080602dc3be804f28be011c8ff911b23d6))))) (q (q (q (ReplayFast.packedGroup 6 0x7f60fe8c490491092e1258af5057a092c2688a03001e298c57a86170d2a457c3e9882100fa1d7cbd9826105162b32125c1fd296d09261248a6283fb298c0fe8249808e01f20fec39314c61a1430e857111a2081c096cbd1025a07f211ec35f05ca16ca0ffc05b2b39072608487a882e35b944b44151801e457a08bcce107b6336a081c34511c903ae7868f0507b63502072c56b1d5d037e2b8895c816b0e94758404ba8be037c4cd89a700962684005899f016a266423a8975203e20a43f48c7e81bf02d406f899f00161ba429189a1009623344d340df81be03944cc869512ca578a06fc0b51332039402584e71342002c4cf40b5a8be269c342804b1342002c05a84e52e5a0e940a989a3189203ac4ce40b5a8be269c02589a10c4202d44cd8493074a241c0a881531d6231244ce906f00fa105c80740b5a8be269c02589a10016267c310868f10aa4bd4410881f0f7e1dec4cb80df016a15c46248103134607ac1c983a1133a12ac60d8669132a59dc4ba40df934e012c4d0842f068a00e2035c6b905221afa025c6ad00961ab406f899700d6045c6a640c18f1a06b2025c9a70182012c4d140c180fa15ac30789a7057a2484410881f1006409406f86290181045e2e880b51345037e4d382bd001e457c410903d131101a61d2852312c2016408b400d892a0e0a005c68f0c42003479a800b00d21ba40e492a306be11f4b7340bb8b6e10ba006d75f001600342ae80bb0dd2002c0068e468177002c00680bb02e207fc11e8069047604fc24880df0492124409f8e2e849306ec60995311c6213e470e40df82e207fc248813f01be002c683423d8c4201a4acc81ff02e2003400586e91c8e04fc2488e2a84773c0c4f141ff82e201a400b834500163bba0ddc9d51746138c5c441718c4206ec0f5800d01761ba4010817083d75b842ce41bb81761884374800d0016157c29180df0d1e06ec2cd975f075e275c0c68195067a0c8c18c9202837702ec374800d0c4215cc0b8c56f1a6e54ca06fc0bb001a002c310868f0dd2037c2ce959d0cfa19d40288e472525037e05d86210dd24164027865b090a022205dc00d08fe188405d40478c262daa00ac2f51c71003629b8015008e037c03486210dd200348c140df802a011c23f8069001a14dc31086e901be2ba4a9881710ca65b1ca4b41718c42037c23f8ae92a6201a400a80470dd215d4a64867d090a4a0c1ae40df890a0054023853900d2003429b86210dd2167406f8653250605c206fc6210b3a5b1c0b8400d8a6e14e431086e90ade1a9c06f88650c7a003432940df8d4e52dc2b795fb0a721884374872d0cb603e4b0290ef262a241c2e140478a6e14e431086e910ce360429b853910ce0d7c310868f0dd2037c6d392e905a2153432b4015802a01a421285270c421a3c00d802f0132008cbaf804703760d7c1c68551075e211455b41bb80d25d7c00d802d0136201410f88d112d625c446b868b03fd011e034862100da11fc01f96050381005600a86270c421ba432986270c421a3c3748ff706be10d436c40158c4e1ba431086510c4e06ec0f5975f08fa1214425823d116a46bc4338015067a0bd40ce40158476188412480152bf607740238394847b1534347864d06be464211dc62100d907ae0f585390a6e219a0f5c6e900d2464446886210ca2212c0b841bb8c4e18846ab410f8b262b12005c1bb0c421a3c374800b0aa6153c41c865b0ca2191414c8ff6801701a431080bb08fe155cacc81eb0476043c11e862700160d840dd82a12ebe01a41af80232056008c4588971124e24fa11ec621017608ec08781bb0ea21ba43298299250508ee310868f0ab102ee37480bb0ca1043e11e810f04765c3a0b8c171049108f608781d70c4201a436b86e90ab611fc0f581bb047a194c59f8299049328ac13a423d821e5d7c31080690dae1ba42ad847f03d6075c11d82b30ea206ec66a864b085e18848eb87411272286452b8b1d1d0254c41af8274821f06ec37486d70ab611fc3a89371047611f4150975f00d218843478bd50dd6076c0b8823303860d7481a867f213210bca0482372efa043a11dd75f068a06ec31080690dae1ba42ad847f03d6075c0c0835f2e9e419466481712db2376a0f5c92b03d506ee3748621126e06ea0eed29120a208ea0ddc6210dd206ec32881dd037602ea0eec1bb2bf601a431086e903ba070441c41dd83761ba40ee423b8716168211cc917235106ee310806904724a8c0dd4239ab2256dc115c5730b4107aeacc8248837718840dd81eb03ae11fc44e81a3003a218a104c0eb15e507ae03481bb03b2075c23e85530aae2344afd839503d6033c310822b23420824579807d10fa105c31494e119d608ec1d583a319aa002c33b422b8aae154c3ee420988fa11fc2a9855704122de41159687168d08ae69f812526262c1a104c68b072a07fe314856d0d36184443e90eb27460d84ab98261206907ae6e6823301be146446b8971127e079e345887c837706ecafd86210aa616746b0959c83771ba40dd81dd8c4219420ddc1bb2bf601a446191b48383033c068864283771ba431086532bf601a4310843f1186076a0dcc6190df101a62b881bb0ae218840dc96e52ffa070428f9457033e36e4034833e83835ff437481c10196036c23e8b42838318840f341b98c4215c43748c7d0382) (q (ReplayFast.packedGroup 6 0x1aac1af86910e1a5b2c0b181ff0a4614841c783390dee3e641c6805301150e361af82f52806124c0bf86910d561c340b181ff0a460ce47cc931a8673189406180d118b2121c2cb8da283ff1a4435582f5092605fc3868163280618941af81ff097a02c462c8f9883ff1a4435582f5092605fc3868163280615d4b65813b00b207fa199c2f50d56124c34883b3071a057c54a833906661bf46c7438d87664c4c24997b5071a0ed61c0813a87671aac3a143958b023b1c00f89b6871b1aac1c6438394ee37945f48ce28413432c10442cf8c0a359430440ed90ce0ab2015c2f50055021ea168f71010d03561cf931a805700ac3d580d52a624c4206ac02b09264c6ca0185710d560d7c34882cf05f20e9c60280d480571aaca01857f0afa00ac2b8861f06be124c34880ed18b2321c06a805b00a65ed462086590d92180485c808b83be0d147718ee708623742015d4030ae2058c019802b0062124c355808b05f2128c9e186b90205022e355838301160e363a1928e81170074018802b00660e0c36e808b1a26077c956869102060d141ca8ee31bca3bbc75c858900310e0e019801d09260e0450a42f982c6127c1c08c8d0d56134c0e682f9262a1eac42c42f9a3d20e34021410382c60be401886ab020635421c0c3830702058c3558031093e4f0c17c83b30d72040a1d9c6ab02c60be49469320873b481c512438387065dea1cac49f05f21fe452043838d1e058c17c86ab15d21bb21c0c033005600c464390a507020e0c1c6c68f0b2e5a321c1c031003a08941c0c02b006200cc643804323d10df69da804286f715bc2ba821d068a3712150c1df09223892024c6ab0d1e0f2c150877d0ade582402482bb007223ac18b831f019a50048a684d6842315a42ea821086f3294c535435d83ee07d44a690a2869b143cbda955709710cfe018801d216234c219ac133157d0cc630a8127240e1e2436d83772b5e433a195ccb520850c9e3bc97f8864355545e2887d17b5086e34c90b31046548c33286b282e30c844e28171138e26cc18a821b13520d8cbf585d90c82270a10dc9b302e2271c00783150642271434a94f91a9a0b741954171864227140b8801929263124193898b04360922193c9b3062a012c19089c502e20064a4982070dca0b7455c89a90d4a42e20b8c9b30662271c19089c5064e262c0b889c3114a0c52193c3270642271417189c30ad218546f185d506290cc619a8331064f0c9c02543358bbe0c52198c695064227140259663273e262c4d48a0706c24b9a195c76b13150ca6294960c8643517c190432784260c52191c60f16d50c8625889c686373054a248315a8be261c18a898101eb185415e80f502510c5600582efa8be25fc4c382ef062a349c14888d1016a4c74680815300b21b5c4be8529130e04ec153946d02260d844874315930e23444c392f51042012c1038771109e4dfca9189770c322b744b9810913090bbe4c3897b12fe4bc402540eb9a3203aa16fc4db149105c631a817083935ff40e44049803a0122167c57713d10b0630c9330811b03fc04642bb8af639da15cc3a51b31031634380c4856f12746da42b39a1e1282158c6112c610abe1e98d2c85431d2caff428585060a14106429f825606aa14cc56f0d1e189487281eb1e82206417a86e68523517c0baca3302ea28c400b86110252081c14589fc82eb28cc0d389fd146621ec0ba939f141a1bd400c88d1051618644f5810985ea04242b141759466003c50695230ee21e24519800f143605d41b98a1a85171a1429242758d925b8c75d41b38032517c5848a0d163e0cf434a842f2926190458d92b70bb20004a7c8eef049e361c6bd4019969a06cc58c8363003238cc27e920683672d3400c8a8903662e5c51682dd0dca22244e08adb1bfa144a0d9c00f22be208c342801903722a2200ccb4d003206cc5cb842f163204a4103826d0cfa4b7c3278ada84db0d7c13282cf25b506ce00c8b1906c6188c0d98adb04ea0cd416c826c83670c6c1af98090dca006458c83630d3a188c1458b8b071a21040d9428b86c6481c22088410a422df213ac019163228b41b1862305da0c6c1718b932cee1dfc136878b21bd09b6139835f1d2201fc103864f1be100665a682f506be09d45c9869b00321b94352828b04da2e54314856d05220d841aa8e3d04c221049d1429189fa43aa136c35f00320a2c13a8b930d360bd4311827325b60d8427e8adb066a1054875401985ea2e5c00c852d04d90a2e13a8b9305ea0d7c311868d0dca0a2c5c582df063604c413993112ad64ab40d1428b86be602417a8623063609cc96d931106c20a2c1ba884685174df43708627170a142c303427585c647f400ccb97172a1a54007801884db003c6a68b4c84cf0a4c3298f770cb509262b880bf2ffe371a0fecfb100e902f60fe80bd15ee0b8c03e861104922dac57d4249ab7202f605e82490bb2280a05ecacd28be2bec8af881f204a02f455e95410c4e07f42178da9057a2bd205ec0bd1bba517c57d869b159a099c97340bd83fa517c57d915f10561e444108803159a02f403e82671cce189c0fe82f51b522bd427d95c8817b15b431485f3017a40aa133c76b03f909961af8432849718449de41718aee1b9430d832702e2194a0fec1fd0493517c57d41fd84962bdc34b8a6303fa2bd42e886170f3d) (ReplayFast.packedGroup 6 0x8e20a2c099011600941af8493262a1eac98d81452ef6491c02b80c72cc2422c01b81a306fe133c0e7c67906ad07165a88b1f1a7e2b820b6ce6b064105961af849300425ed436e86d329b9051695f931a81db081c75740b9a3020ab2045c35f121202e4030802501160e9c1cf83a506be30140768145085e3b1458089df168204acb014145922609b2076c0b901da051404583a506be30140308025068655541d3839f03be3bac0b284b51c4a077c1af89130686394c736816d137626c430a87f682cb0184012834301da022c1d2835f2aaa0e9c1cf931302760454089932f01b650947738d83121e3b3c30a964c828b022c1af8061004a0e9c29087ab15a204ec1a6853d022a4cba076c025057902e603080250d4630c2045c0ed2636022c03088250172103c94786c90e2648aa05cc06101164c6c4128059027604441538025251e1b249b183431a26077ca6c85bd01be02e460a80fb245503b698d94d900c2022c14991eb00b24a3c36480251a26077c9b18343054e04ec2f28111182a02e492d80ec81730d0c0ef842f04763b9a045d28f0d920184012936300c24c6c05c8d1329b20a9c04590572ea610840a285e481172bfc04540b986be4a3c369931b0d9200940308509054a0ab480e91cd252a3e74063921f06364d8c1a14077867a37e2030c165078a02e403b931b251e1b24a6c8025102601844dc86dc82cb01dc98d816502f6102a0b2c49300ee4c6ca6c80b902ca135433c8391135d05968d09057084a451c203814589ae032c04240b9892601dca6c931b0f0a021c06f82250171021e01a808680ef01dc0a2809b013e345a0a2d45f073e01dc0a28521010e12d42498785004a00dc0ac8d69073e124c3c28077028a1484043803702b2148c534942504e6187c1af92591d4628246309064810f187c2bf8086828b01dc30f839f074a124c3c2802506be301467682711be2389c31c81f704c903b630f822503f2021e13882ce80ef01dc1cf84930f0a0d7c5a48077073e0d7c24980871df2346a043c39f074a0d7c0438c0519d9021e0a2839f074a124c012835f0d221b4c25a8c59010e05649e1833f01da1a8c5348d6881db05641af8c5909261e144ff8edf01d9051603b839f074a124c3c2835f298625e206ac03712265f2a03bc39f00ee03540a283a506be30146e7839f004a321c13796612cb6323a0a2c4930f0a0d7c98986d318b2389c1a8834f04de5bf401b40d580ee373c1cf83a509261e1434880d50d4e4f0c4ec907102b20dc483b853f262a26e41124119905a0d7401b40d5874a03543d584930f0a0d7c11292ad06b903560a2882f00ee009487a80d50106021426b8079085e046206ac077028a103422180d509ae4aec0c940d5874a124c3c28225274e04dc03b8dcf073e00941af8691098603520a2c077028a373c1cf83a509261e14012835f262a1eac0b284d72a624e946d74165aa9a14fa0a2c3a5092601dc3c2835f0312422420693a5123a135c425874681ab237c6d74077804a01dc06a80cf06dd035603b83c707960e9424987850b6a0d7c1cf89131e6d01de1ff9575073e07140e981cf189a5d3c4d7818c804b0094348802b05ea051403b80d502ca1aac2498dec82cb4c6c02c94030e3e124c49d93c281d7555419085d3171221f45ce40d58d22124c355802b05ea051401280d50bea3b1a06ac49305ea1a449a18025028a337c0a2802500ee209498d4077804a051417a807701aa5f141e686ab09261a4483893a7255a339c36e40d5af725f14235869128760f4203bd7c502be00940a282f500561aac249869127860f147634025828a0bd401586ab06be124c348802502be059407593c301aa1e1403b8d1d0c4626da0b2c02502be0bd4355835f09261a4498d84b702721b4c62c8e27056e080464340eb804a5ee4be2846b02be051417a835f0926491cbbd8d7906fe363c64380372d8a1b4c7da805700a257bc156886b031901de7878680804b009406a849300ee12dcbda83b480ef009406a814505ea00ac35584930d22148c29084b5280626e4075858100420e2c15b80771dee422ca8a40eb89264f0c1e589d91dee317c20340d5828a0bd401586ab06be124c348931301aa4c6ca0186d3074e0be462c8e190729021e1af931326361b4c1d38c59006d00960b2931b004a0bd40b293150666124c348934303be04a40f78051068a3bac0ea8eef07f634d2012c35f05ea059498a8145066600ac35584930d22188c18e802528060e54117802107165884654808701d500960128018863b051417a802b0d561a447529402804b00940948b9d1cae245c67c422f82ca051417a802b0d560d7c249869128063a9425e822f0da60e241ca422f85ea500c0b2814500561aac1af84930d2212f411786d3010e00841ca41658c4605940a282f500561aac249869128060c7419c86fd0b021fe426a433985ea500c0b28333068a23d218ec2f502ca1aac34882b682cb05940ffc05b07690596689816506be31640a2833300565364004893b00a60134aaa82ad286e1e6c1b0831d02523b14903838316a1051617a9403028a3e140ff8333068905160ff82f5280615d424983330d564c741d2814502a60ce48448fe9019a34741bd4339a63a07fc17a94030aea1894199835f18b234741a241ff80720bd4a0185730aea124c0bf83330056))) (q (ReplayFast.packedGroup 6 0x3d1413e8f828473114c22b844d1d1e3ffc262900b099a3f047898cef02365044340411b8632046c8fc42358b4a18d400b85e6845f192c2268e8f0c961134229900b013e0b2c223824d1e250806b6d8319280107be353944483b7124400782aa83ab02e471441659562282a084c4611e8d038e1c98f4c810f26ec04389e301c6277c30781ef00961a2c0ed40e3810e278c0ea89d5082e002c025868b0c221b0c3c881df02ca0d141b0814b1dcd021e0ea804b0d16021cbd98c450c6a0b8c130905713261864361876501c6277c510898681c752dc8228b02810f186c0ea886d087a080430a861913be264c2b887a90212021c11a8315068a038c4d8420180961a2c37c90b30fe207bc02583150402277c104c5d5266908060b6804a83df012c3458993062a083c71f40adaad64c247ea92ad015906a61a281a883ab012c34581d513261864361879122de261a0eac1d500961a2c0e489e30c221b0c3c8800b27da0d144d8802503510756025868b13be18540ea899303b71be43e082230076274a0eac9df009608540ea83070096085430a868b092206e4290874883ab012c0e2c68b216606e20d4c13f054105c696d827306c20dd43b3416586e626ea04ac0a914d5024e09f859700b204ec3489681074a1a9c4ab8340811f024c0b2882102a2025443b808f06c605949a5808e812b0594410809482db1ea4103830105d6059e0e4856282cb1cd496a409581261a540a88094828b0c5cb09409581261acc6b980170c8206a2048c62d1c09023e049808f11ee002c07a88f8811f024c0488897011e23bc26e95871165023e0498129040e023c41088b3012a139c04588ec812b024ca3581448123024c09482070d0a02545e8408f812604a41038685012202543af8771300e23f40478905112d023e0498129040e023c459952311b2003c08486f511f1051635b800f11b104063438e82812f09cc30f931125b6142c1b093d50c0d024e04986e51026024e04980970202254496a8733217a051497f893c828b4b5439c88010e7a025c04a816512be18840b3896f0c2205120b3c7390f5e1d8404b8091012a07242b888af0c320a3ca9482c082cb4b5439d86870c2a20ca080c00b12be1a1c04a88d5020233ec4574101820224bc3488165127a147c74d410182ca24f4005895f0126024446a8e970202185c45741658dd2024c04887cf0126025c96485010a0624bc29384890a46391c0f8881b2f4e4bdc0ed41458bee1974361410783a61af2080c09301223a5c308861512de07244af40eb8d5a00ea044c1a7057a003c30b865e80a7002c01dcea1004a03ac01d910d00a6124c045810109aa1a4c33c84d72576149c4698ac121020d7c0ef81872aaa2c9c00c8b6f057a185411c4053811603ac01d812500a600946898dc303be04e40c394d9020e0af400c80891bf100ee012833d0075041eaaa8bcf020e05140e24107817a041c59d4145828a14a4b418b331a7e2bca0a2c6151781041e30a960281f7021c1124089a0ae285c0bd84d72116022201dc0eb01160094635803b01f6006415e86151cbd03ee0458ddf1dc6344c083845d090e03ec69a83f31ddd041e0838ee88077014c6e88ee700760512083c1071dca0f7477541079dd2040477183eb1ddd04061bf8ac08077014c075808b004a0d7c13d803b1dca367492781012cc203ec3118ed9055a3b8469a82b500b216d47718dbd1ddd00ee77380531ba203ac045802506be09ec1dc8ea1020e00ec0b28d34820f0ee4b108be906de3b840838165924a05ec07d8d8c820f1a4469a8107096a10c477141078c9a3b6477782b507ce096cbb040e19cda3bb40de8e25020e37440488ee708a6059492780e10202598407d8ed91dc23fcc15a911082cb3b9c6e88145885a3ba2075c08b004a124c98d87ab028a059426b80eb039d0596045931b2ef61eac249802500a605140ea81a306be05940758171099d03aeaa6839306fe0f3c82b83b100ba04a421e82f11d8a03ac0b64165804a0cf498d87ab01165dec249802500a64c540a281d502ce068c9238d7906be07bc705824d02ca28541bf84cf0cf234a20f7c08b26365dec3d581a31259075606d81cf02ba5b6c0e183431259073e26b8d6f09a505163d5931b262a014c0458025211605140e881c7039a24b41618342828b022c98a87ab09264c6cbbd802506be068c0a28fe902e319e499741458f564c5429f846b004a453484581e101164c6cbbd81a32d3e124c25c85ed0a4e1b4c9238d7900a60d7c93e81450762017402881650252459c0b8867d265d05c630197412a76123421e8b9d1cae43220a2c3850c0610bc4968183091a01be58f844116a1014e8e6808b004a05140928f9d252a22ec06381d500a6487c0b88a7700dd05c65608c1506fe2c9c0b84053828a075445d8125239a022c012805315820dfc593806f80320af430a8b1f2c062b82029c025028a04dc94a96610196031c02981250132022c1af84930d22344c25b94d90da6002484581cf099e367c0378037079a0e2c0f780bf085d07beaaa843d07a20e241c582eb017e3b1410441d5804a4a54b3080c706be0d0c0be81d51a265364004908b2e9e0d5a0eac025068655540be929511763e748e6808b158228ec25a838506fe1f5c33c869309ae149c24988d30196022c012835f017e123c217974107c2) (q (ReplayFast.packedGroup 6 0xd0206dd3cb274e0a7462c407780ee1b04184800114160cf453582dd197e048c19540778002282c03e928714d5015e0058a4b1432282c69f8441024a059429487ab148500be9f68a6c803b17642f18a8a80034394312868f06be00bc00e80010cfe19e433e82f505fa5dd40f58cf71022492cb33400180020d7c7aa801d0d1e002c872802f0c4a0a6470d805708c22ab429f8867091e126c75d95990a3625540d0834519ee260c49c82ef052232b47754057a1ca0d7c3478001005e0a647aa805708de1ecc000846f08d643941af868f001600bc14c8e1b003a149c1a28149087a005c21780250072272c305405786be3cda00ec00100ae007434790e506be00bc03b867d0ade386a03bc35f21ca18942ce82992736090498492b6805f027400d802f019e238c1604057801623cc95d81c70016015c84581e080af071c005853b10ce078432a82992d2d0076000835f0c4a517c00e803f215e0a3c02b8077064a0aa419e846b09920a648ec85850ca901de0f7800128be0d7c312803f215e0a3c02b82ad085e0cf48eb843d2d2e052200ec01d28be00041af90e50c4a015c19e896d1272064c0ca821d05ca01dc4838d3280af4394312868f00ad0076a2f80010a4e4394312868f003a0cf402bc75305ea1aac3d695ef03da0a6403c836b02be19ec574885d00860f2441b8654803b5bec0c9842f1432051c50583111449000687286250d1e00043a982f503da19ec2b9801d0676058c9fe401da1ca1a3c312800105ea1d4c0f6856f0ae619ec01288d12a66010c0058d370dca4bdc0d4400186be4394000935104863be414c4001835e0d7c8728625000257ec021971b0b46316433d867d0cea15cc02b82e705ca393c14a80e1003a54cc69b83d10d92036c9548de081c315cc33a867d0cf6002c6a5807709b234dc1e886e501b60cf499794b50226038202bc35f054a0ab4b5f826b00ae136403bced3147100063128001019248e411e4001885e0a4c1928299040e06bc312827504ce0a5c36486e5067a10f40d1833b0002165c03b864702925afc1e4816120c90006217843d067a00041169775057e00fc49c8a1905564f5a15fc33d000210bc21e96bf2922052415f969710ea24e20d1c33d085e10f410e800b0c4a00cc2b98907093a33dcbba924b0a2a0524a3881a311865a5c0f0892c84eb0c9414c821d06be439400586250d1e393c160867f0cf219f417e89072eea33dc925827509b20acc769953106b10a4e10e835f21ca1a3c17282931c9e19fc33c867d2eea0b041bf84ce8583393c33e86791a6223244bc42bf9432282c8668a24834700cc79781a28567564c159422d958a08b4505423386be382c534823303c234a41b683568557184452b428b8c4a15c4bff827324b6221c4a34239801e0a2a04bc2150471011ea2f8b5d012e0b0402385710c4229ec34282c30556305c4688207107604b4410839302a23ac44fa4047812e29eca2f8b5d008e2d6a04bd45f16ba0b0c03a82ab16b20afc2948b530596081c04b8b57159228746b9882103922b745ad42cba8be04a45ae42bfa8be2d741558b59143a1764422946d0c4e0afc1b08e5c812f0aac5ac80970baa287204bcac905562d642b48097161658b45ad8de30c2e29eca9187750ede1fec3bd8a1d0d3e4314b1983611f4d025e1558b590ad2025c5ad860f21b2454c5ae40978d0e0aac5ac8a1d012e29ec30b90752931025e1558b5905962d7450e85d50dca1a342b482c300ea18542c787ed204a0bd45038bd506c21a6c370809716a50b2e1558b590ad21a5c2e88918858728740058b570586084c56442c3aebe2d741618b0b02a220843f7800b16ae0aac5ac85d10ad218542c742c3aebe2d740058b5705562d647118ac885832d5c53d861705562d6471a8a1c855723c41558b5b0c365ecc622857723fa2d74171827714f602245ab868f0c5a07ac7a042ab8bd60aac53d861328be2dac5ae42ab8bd62b2416082c316ae15aca2f82ab0a1a2d72161c8f105310b06478860f05322d5a155c21314390a9e86586690fbd0a8694196a2851f416443f85a2802718842ce800b20b23da4009427f89ce01d213ec21d11a109c6838964f217e12ea047c08f05b509be047919284db023c8884265811e43f2126c6a70b9d08ee2088a228473185c3c1422fa83a2d92100ca9101122e7a0d2c2210251046e5de92f1174103cea128c48814304cca87405d825e12b201ecf2b0de20a047994005889a116c0029017000a116c02e8fc9007a3c7202ec00508b63a4a002c45308ae09ec1178239000a39fc7468e89047639f413f827d1b965eec73a4005847208bc2298457000a09ec7d98fbd04763804bdd8f3c800b08e41178453088e00147cb805d1f0e027416880a101fe3c42050d1df1e21017613d827f04fa383cbdd8f48800b001476e803d81fe467a002c45708a6001401e95750bf609ec11d9057014209f402e80f31bb203fc8f940f38302376202ec27b24265eec00e8c9100ba3b02050ccb11bde484c00e8ed700bb046ca0091f8807b115c2298005070e08ec04f8447014237d4aba85fb0bf2415c01e83fd00ba1f9c84185c301e500f60508df504fe53640d28db1022200f20d2ccb1034a3aa410081811dad08ee1c39142800b09ec7fd8f93000a3824141827f1e8a24a47c1400584f6484c00280550bfe) (ReplayFast.packedGroup 6 0x314cbfa80e900e205bc0118ebf193e0b547168c70800f00bc36686c50ca6001c65e801104b2094c64182ff1931004603280f900b6019c0178007189e05bc367800508d6120c23f86cd0d8a194c0428cb700820f4c03d87010e32447404c8c99254a00440fd4099805e32f401186cd0d8a194c00282d51c5a31a2003c6cf000a11ac02d80f9090611fc01786cd0d8a194c0428071000d021616b810680e3096c08b400780ca03e40338007005e1b34362805b0ca60b541fe95e509060014235940b000a19cc3688f54800f1b343628005000e329c0118eb718cd001e339866d066e010402d83d3005e1a3c43c827b010a01c4016801b044e001a042c16902de48b4628407181d219cc33683370d9a1b1400280711d7e3adc62540718d1a0cf46604067805e1b34362865300b6120c0028cbb18aa33cc074802304b6214c6688c7710ae2ab416a81691d7e3292032c4c90009016e02d806500cd016e042801900ce03e41fd805a80cf021407c806717c604841468be102fa2fc2033c019028e019c5fa80711805019e042868f0cda1a44338828d09aa019c5f0408597fe1a3c3488085075a335a042cd450031019600c868f0d220eb403240058282001400c816b013202120b5c00517ed045e1278255194e0bfc64a40058cda19c4267866d0ce2134c01786cd0d8a03e4329847f090605ac08b800524e231e208bd7d723f5001607c816b090611fc002927118dd001607c814102d6120c23f802f028e0f4c0df81710082045c65d8cf301d2096c15a9761000a09ba08bc0f908fe120c0b5811724e231ea08bc141005e1b3436280f90ca611fc24183d302d6045c9388c68822f01040df814701d2096c15a92b304de1c243fe823502ea0a3408b41758d1e1a3434885b90a56387c2f4417187fa49c4638416b98da03e40a0816b199605c400c83e507f6016c6624171838603fc23f81e302f214ba0b5c66d181d0506336867102d6134a090c02f17de1b4434686910d9a0a345f081112c524d6c5ef82ad17ce0a0c4c782af08fe006208bc117030e05f46254117985a060461440f9805e20fa056c335164901c61f783f317fd016e36786d10d8a1b3400c809900e2016c14686e2814f00bc129825117dd01c6347869107fa4842032c07100ca045a04cc3fb07e2336a042cd4519ad01960328e6f17f101961ec83e717e900be01780a717f61a3419e868f04423214488813d2cb60d8c660402f97f619b4339868d005e0b2416396ec805f029c8d590bb1fee33f45f280a712d242ec0328671005e057c9e180190d1e088416c868d18ca31d4462891107ee45e2032c68d1a3d00be347866f014e00bc04e8099004613bc9d38c951966309414081c1115a22a43148cf4805f019407c86cf0da21b143668bfb005e021467e88b505920482042c0dd13e602b4424402f80ca03e40428bfb00ca03e4017866d0ce61a3433897e30e62133c42596ed0d0501be4628c2e80cb00bc032806e815b2074236825e80df1a34053868f044232841a288c500de03f4636406f8cde19b433986cd05d24a0cb72832f085d019603286cf0da21b1436680ad00de05040b882c9058a04820b8c66d0ce61b4433883c902ba3d54269414180ca1a3c346814f094d01be33784ef085e01ba056c065014e1b14366917b0d1e1a343488221094e0cf485d8c852e3e23144658c0080df029c347868d00464e9cbcd8c9480cf016c9084065814e19cc01795ef059225a4347815f0d8a1a4436686712f8606546998d371102103a017c0a72b524e5c16380a70d1e1a441228241003e00c4017831f2176019c0a08c0700ca3192033c691058e00bc85d831f128900be33986910a5e05047d2928b26050066a2f8067005e0064342806f02a22084546880680df019c017842e803301bc00c802f000101be01780670d0a0af40a8882110461be42d7860f00fa162c0128b80805f00bc00c8067057a019c017868502a2208c37c8615003100be0338685005e054441181b900ce00bc007806f14ba2b1c3b58d4c80df002c033802f0ae201bc54392f1254e2a12037c067005e054441087710c3a15c4bfe868f21ca57dc103830105d607b2017c58300ce06cc03780ad02e2086c3c581e1005d05c60f08a5c815b2b1c03388d1040e01bc2c181b3273e07841488641003901be033858303661a140378ac7043606e2037c583036609ec342806f2a2e2dfc903406f84361e2c9f6406795c21a2c0b8800b0032019c5478617042a56ac361872f17061de409283010cce2dc457c406782ea05c41af89091706002c00c806f16a22b842c58789015a2e7430781e500cd02b61af800b05ea09cc056417180de2d44570868b05ea05d45c48b9103de082400c852902e22e7430786c71066065c3ea841725fd05c631182e302e21a6c21e420980de059e17a8167000107be5478b5115c21a2c148820f1ca901be5708b1f05da01bc00c8b5106c60a44109877280df002c5c88175171214a403741e1a1ca00040d1c7a9049231220bacae116a205d45478291041e1a2c71f417595c205d45ce80010032184434586f90f82088c01d8b8282eb072400c861505c610f41db87f3041205d20cad191235642ec7fb8eda8217042c03e416383fa02f20b0c2fb1145048e270827e822704ac05e403d9e5600f42bc8df281c3034c7d440838106)))) (q (q (ReplayFast.packedGroup 6 0x9453e405b80c602f45df805b085e2ef45e6815080b7018c5df80bd00ce01b400c869500b62344103806f02a21acc59685d7219a2eec313824c80df018c05e8bbf00ce016c2b888d1040e20843b89523254e2cb2036c0df00b5019e03a958709c200647398bbb00ce2ee42c5859080cf524c10388a10141018e0318af300ce01b42b8806f174604cc69f8b33194601c400c9465023a18aa038cba302660b7a037c06700da15c4031807115e601bc1b987890ee205b41ea406f8ae201ba038cae3240e01be953957280db019c0318ae317920004550861300d9019e571806300ce2f145e4860f045e0b6478c8ae30c1e481c1b08af3100e1f9436187790e7a15ac03d8261274652f4ab986db0d8e151c0cb842d0359019e0318bc500ce01bc01d8aa080df018c571861700db5b44117406795e62e8c03395ab1541019e579813300ce34fc5994067940e0d8445c406380de01b4031807f00b60544415879125e20dcc3b5820080b7016c03f406380da15c40378ae300c6037c4688019040e139c3a6946b10421dc40b692a700cd018e036806f0ae22b8c978806303c22c849ce920680c73f44031939c80db01b4000842f02a2208457184b110762a7a036c42f02a220840378ae3100e01e4036807080f310bc041860f00f1020e21792f1004a2e7a037cae3010610bc03e81511042201c037860f00022bba041cae3010601fc55d81e114c218643fb408382a2003c41587911a9a0ddc1b08a0714c20b74500407f80a20af4597407b86be356c1ac82eb032e03041804079804a046a038ca9f0b9a2f0a037c07d0c262982036c3232a31019e00588dd165a29c403384e709d600645eb89aa80cf186403395d3016a0062033c61908ea4fd408295d280cb188c90c806d025218ec41b406386be281c1398fab06da0dac77f405b800a1ab4094803b09261aac138405186120af42178129040e0104567952321661a149cf81b914fe0b8c4264041861210bc02097ef27da0d8c34c87872c3e1e2c41184990f120c2415e86ad0d0a186c028814f00da2f2c465883b0eda2aac03089dc80a30c24320404186c60c24217804100b60b6430d86e900a2455c815405b861201041b1842f0d321bec028c61b0b4a1ab40a7806d0c4e175c00c83630d32514416c861b2431010634c82bd2fde0d8c2ec8129040e554422093ed0f121e2c3c387350ee21dfc81295230dbe16ac318862f061e0c341798063037a291404784dd0a5209b40a6871b0e5606640d681ab014604d2017cb0f085e284c017835f14e616346b98f21167900be509842f0c361a545878161005e29cc171827300fe2cf41ac82d90bb22eca017c27b034900461cd8eae800f1a2c50540058082001436686d1000e00443478221009e4ad4338802f0172452433684d3000a001c36686d100221a3c110804f256a07d42fe8189005e02e48a480ef274e473c05b866d0ce6214c19b8064802301441468cf300a200440038005005e1a34348805b1976324412b8a3d141604bc043818b18ed016e14680518d22014409f86cd005e1b4402d82ad00221a3c346806e80b701448ff800480a301440088007000a00bc367868f0cda1b44362868d0d9a19c40c18189185e30d4371825714a21624bfb8c3a80a3001401786d10d9a016c5a7805080b7486c0024051800a42bc002800700b606240c1801100a2019c08f80110d1e1a344624067805e30bc61a82830005014600c80050d1e19b434686910ce22abc54d8963073230ec028921109a9016e0088007000a00bc34786d10d1a1a4436683bf285a0ab4248805b00dd004600380050022062c3468344802320540084065800a001c0c1868d1ad1004600380050d9e1b4436286cd00220064032818918861384371868f0d22005c2ee85d70c6a2eb2032c005077e04a2008c011000e1b3c36886c50d9a016c621806700ca1b8c0e880050d1a008c00b800f139a020c31f406580ce001c02d8c430ce201949e189cc80cf001c02d80050d1a060c032800f1ad10196003805b0d9e1b4436286cd0dc50046002866d0ce2004488280f880b700143488189027d00460088691000a1a3c33686710032048c02d806519ae014490884ce80cb1a440918cef29820fac0b1405b8d2200640918007000a19b43388ac300b6060c269405b8d1e1a343488cf303b6310a008c6cf0d8a157a003c00700220014017866d0d8a1b34338852f02f6479432d4011800a00bc33686910ce214bcbb7811109aa100441f4007999a00640038cc507c6332a003c019000e330c1f78cca800f001434786912fc10016003805b000a00bc36786c50d9a196c32989f32432120c04240078ce6001c3688356800f001400880070cda19c43aa40118022026c02d8005005e1b14366865b0ca6120c168810880230014003866f0cda00442e586730da21b34304804100f20d52020c02f0d8a1b34329401180b603e423f8483000a1184003802f0d9e19b436286cd0ce213540e897050d79001e0178007000a11ac02d86cf0cda19cc362868d0d221b3432d8653180648642418065010a2ffc5f18bf300222fac19b80a706162842008c0071806008c02d802f0d8a1b3432d86530022579416a81550791004602d802f07fa20fa003c00508d6016c01786cf0d8a1b3403280f9090611fc1fe865300ce02140038ccf1972) (q (ReplayFast.packedGroup 6 0x279202ec0f111a203fc00b8eb100ba18aa07fc04100b614a407e93cf01e2457c2a48829062a1fa45eb8f3909ba151207ec0f111a2081c02086950d0a536c5b5937f27be3ac430e857109ba00641c983a5025a27b2078c0f50d2a287c0288a13001e536c97389f10c2203c206bc88d00b5010606b804102a220843b8800f001602f407e81fd00ea00640998307040e010a07ec04105ea035c59b80d70016010405e815110421dc40948207060e049444282b9263503c63b58a4e81af03d45228a050082054441087710252081c110830702663a8451b404181ae078402040d7885e01042b8861d0d0a002ca49946513de02ee10383930259010607a8a1f0082284a047c8ff00b5019e47d812880c3019c030854f0aaa04a406b822080c3018403387a503ae1aac77d815f2e9e5ee4a9a81d902a220ac3c888210f7e003c0d2805b06be036c988943501760d841e383730032011c19684e11eea2b3a033c067027a01840af86ab001e023c0ad8a6902463f1a047c1a500c20bd403386ab02be062c09e823301fe39c41e58019075a0fb2033c06102a220ac3c8881f204a057c355800f0d5a06941af8a6900ce0bd4047878101e203f41b08de706e6041c2c080e900b654045b48c2280cf0694030801f006200d417b812903f203a4033413d80c2057c35580252f72124c0e38fe9059a04a2030c06103ae076415e8051161e10bc0228a13027a39cc59e413d91c235cc2ec882b1a9a1e441b0916f14e60b8472e4061827a011403081a4827b0af40288b25166a4bc455f4123824600649e183cb053504d619e856f02ae492c7a5412182422dca097c12f14de0832090c13506c62d0417a8361160204845d88133027a04bc64b8aae827b21bcad38197286e2312090c13506c62d04aaa8025155e20ec3c48120826b0dcc3c487350ee21efcaaa8b01240e369401d81350b4e2ec209ac13300762ec2097c28703621cdc39d90b30f1e0c1c1428376824345bc5284005800a0b0208fc0050985046e00284c0823300145324117800a07b2086c0051fa504260028f3480bf001402f4107800a0ada082c0051d35040600285ee81f3001432240f7800a0862077c005186503ae002961c81d30014a0040e7800a4e4206bc00517a90306002890a8173001437e40b7800a480a053c00520e1028e002868081431cbcb01813c8133001433d8860811f0d7c3a985b70f0102260028159099a1bfa041c083010b19042174083808a1ab40418231085e18842b88c4903d645f43158a2302961884005833d2cc20034150408383c2011615e8008805f001499492368013014400c808514e61a140048b350e9a20ec410400981064c54374804503e20024017408581d6020e00c8051157e2e64592407f8016053a01cc5710c3a07aca4990f114464b040a180052926107462485710c3a07ac1d78b872ffa052c01c8185250500e62b8889118925ff430e87130cb64a14201807e801b5ff40068c49292618742b880390c0a07d447583a12ffa15c430e81eb0d961b2462482b30342244c7aa8ca3265d00e6041800d0d961b242b8861d03d63124a4980390b76504c85182b28107312400683a10d9615c430e81eb2926052c92d81f5148d01fe49c823703220c52006c07f21ca288c0a580050d92187400680830a2e01fc101894f006a15c40f597fd03960b5c60d836e810701fca4990e514461b2c28890a280ff001430e800d00fe0064a2f86cb0d9215c40f58c492ffa00dc61e80d71c860e8c92d851b0c8e073400582e106a202fc1a988ab099609a407b8143031e272c20c407fa926072496040798d161fda038c2ed06c61dca035c4e9003101a630a80639d5e0c9c080405d875245f202dc05b0016018c02e945f1789017602d806b00d20174031868700e22bccb9387f7157501c6031807128be290a038c06900c6084c0388079087a15a403dc5d51bc501e60318071042601a402d807900323c8c5e495a70ad62e8c7288eae80f301a42f0879280e31a1c035806900ba016cb9391fd00e21fdc598407180d217543c9406b80c6517c5b2406980c6517c038861517890176031805d00b65d7c043406380d63f44038806b001e01a40318129040e028430a8b9e80df0a240d8406b80b6002c03f406980b603d4037406381ea016c037805b0016016c291806280cf0d7c08c4063800a01fc02d8129040e08e474d83de80bb016c0b4805d0032018c03580670252081c034807f15de1d8c0a8406780f201ac02d806700c501e6035805b00df002c577406b81ea018e02d806302d201aa036d20701ce5202031c05b00c6002c5e2406395e62d94095957f16662b8c08086150e7a481cabe81ab06c213fc550405d80b6018c02e805300c601b40388bc500de04ac5508215060e1ddc39d957c80e3002c02d406d80de04ac036406f80ba01bc092931500b501be031806e80bb018c0b4826300ba01be5658af30d2a13b486388211052554439a8729035605cc0da810d00dd019e005806680df48f40cc405d82d2098c03183d300de06ec5d1805d0e4a05da037c16904c601b634a84ed034e557a033c34b173d018ebaf805ba8be2b8c02d8acb16be2d94978804700ce01b45b0807f0112018a036cacb25e2011c2b880df11a2006410384e728d64a9c586406795964bc4023842f16c60544410912b00c7) (ReplayFast.packedGroup 6 0x4c60cf805a824b107c02d41098a16016a077c1a100b503b6290805a81d3147c02d40918936016a028c47b00a100060008090816302c431380ef00223972058c0b1017a0784090812906be03bc171890901fa04c4074856901d902c6084805b016a0784aaa8129065220c41b083632c8213fc0584109827a003c08480b503c255540908129024e0492084c6230252198434e869b016203f47398c4506be009400c8411021202b4afa80bc827b17ac0774125824a43aa094c1290c320112096d16f007104a630a81e10241046608c8d92824b210c09240ef801e000409095550c1e15ac3dd880101de0984094824b00b504a60008121001e03bc13083690c4e555405a862306be042419880bc81df5554090860f10661cec40388430df215ac05a862300220d7c1ac8355032e0bac17a80b10d3a0d8ca51880d0a4e085c094805b189a03bc103894b035904a61af8e41091602f448480ac824b0d84aa08a07016103161cb8018814703ec757409984d2006203ec057005500560229603009500460088015002200ec87281a28023004405187a90242185404c80a32f6603f400887a906c20484a7080ff0baa031403e40a386be188c04c8011054a0b641b0800101c2028a091c4750031004604c836102460044bfe828a8023048430a97b301fa04842b4820729c204940088046824b5ecc07e869b0c461b0c875862725be19f41ba4123840e0d84007800101c203be09094e1181201f204cc2730002038404c82d906c2028eaaa81210df2410c3e080b5044600ec023409984e6003c1a8826100020484042805b06d252f431384111d7647b2042c2730002048400782611a4101f6903804680a318ec3284015800200ea007c00f0002003c01d8014801f01f40518051017e1a2c403878922de003a00ac015017e0004070801581321a243618779002a2dd40424015802a014404c8689014601f4077806c802b01f400a820f001d000e00197e88243000c09040078006001a03bc00300ed047600181a880af000c02b409580060252087c00306f1042e001810e8203000c0b240878006021a07fc003073903f6001843c81f7000c46240f580065ada079c00314a503c60018aa281df000c58340eb80065572074c0032d8503860018ec481bf000c6d240db8006124206bc00317d902fe00195a28177000c46b40b580062b52058c003158902b60018aec8147000c5bc409980062eda042c003168d020e0018b1080cf000c59540658006292a030c0031125017e0018a9a80bb000c554405580062a0a028c0031569013e00188b08097000c53c4045800629aa020c00313ed00e60018a0a8057000c512401d8006286200bc0031479005600195a7176d003e0018a56801b2634070400985ea028a001c0030012020a001c003001a003c00a40098006003400a97fd01be0a2a001c003001a005c00a804101ea0074123800900a22c3c59e802b0bb2208441592890ee21e44282402b802e010407a8d731679002607a800d003a0024045805101590076006835f01b6000c00a80f502a200ac35588210ee200740948067040e4ab42fa8307281a017404080ef093603ea00ec017002a0034015835f0c3e04a41d685f5008a42bc82c81d48007003400a80f5003a054441088290f7e1fa401c88c702524ab42fa802b06be1aac5738067009e126c02f80a701de02f411284dd00aa0174573804b281a152cbae84370005013e00a800d003a00e407a802b00ce2b9c094801715fa1a5c02d80fb0d6a013c025805d82be01840c64039802a003400e800fa9263124872827d2ffa003c651802b013233dc6e3924b27e6104c114401d801a078407a8051157d00360d288d1002a186c2b8800d03d60212006c015001a186c00b804101ea1a142ec8afd14ce23442b880bb1d6100360d28015003a00342b892a70082083c0a888210ee20c043318307001e04cc2408046801b1ab419e80150ae2005c041812928ca037c960811d0c56003401c401d802e01040058065001e176400e80b500b90196094801521e201940589261189102c600a857128ca0ea4042ca2322fa052c4a783611e510196103801522be20843b8830105d615c406f94030105017653a8a81154a2a5c1b194ec802f021417a80150aee03a435480a309120174032801700b6054400a85770c363f4420d895280cb00542bb80e901d63eaa02ec0150aee03a40758fab002a15dc07486a9014600542bb8c450dd206dcb694017802a18742bb95fb2f6607ac8be86351b5100565b58017002a000402e95f125e22a9a02ec42f05ea00540008b6b02a220843b888d12be257cc1038307024a500c96086750aea02c45c686d704f101165948018802f002c00ac015002e3b54a6d401581ea12c400a8baf004a10ba00ac4b101ea0054252810a802b12c402280150031011607a801707a6011403e8fb1004a2eba00ac42f0d560bd43a981050252188c1af81090dd211fc032890d020200541b0836d126a5ef4313935716f50106078804100ba0724000405d81e2010400085711c1a03cc05f40418d2a03c4020868501fa2344103805d0032020c2738151104220a407f87e925e2557c79c92e301ad017607880fd00ba048c0a98f388247048c8af882100821a1497880fe824703f407880410d0a02d479c84dd25e24bd441080ff9076))) (q (q (ReplayFast.packedGroup 6 0x24a2f80070032165c0098d370036063426b808d038e510c32d401b802a000498a8621120e0eac98986c901da0024a2f80070032165c0ac815d00360094bfe8036804b1b248c18be91d86190c75d401b81da5e2c31089070dae0eac851907680331884afd95f71a6e15d458b8ae92a6641dc0ae8140800f0d0c0034001802a517c00484930036000400c800b096e024c003c1df1dde3bac003815100490066000801b251e0e8c09b801528be002419e801901a20374065833b25960ba443a8939007d0066004945f067a002c000801b251e0e8c02c801509260064886817b0052121c0178089190e047c016402f80463bba016c01528be0024249953d01fa4adc04c8148805300240ae800100364a3c1d1813700b2030cb308c870296047c0fa88df0ced0066004945f067a002c000801b251e0e8c00a8493039e00640148c87019259840fb81f503e6052c59b925b023603f43218148805321d48b681928003000400a8f88804b0d0c0ef8ee88003524c00480250272044400d945f001e00042ba8d4b013600a2000c01b0012009494783a302ba04e40888493005a026c2f884cb0002237a016d45f001e006c0048025251e0e8c09c817b022200542498029005a0becad980d502fe132c26693eb01fa023c09f802f082e02a47078d0302a6381a017d45f03ce0112014d28f0746517c2498ced187a027402d84170052013c312835f1c4d00a605d868b1451009608896db2442487c06c8a0f02760eac1a38b150cfa16840f486d51901007e07a80a48037124c36986d7096a006c00f8d2b045619f42ba80091bae20b436e401f8036044425a86d70da601642cd867d105a352a00dc01515d212d4369859a802b022c40b849300364f0c4ec81d1002a4c5498986d30d9203b40288140802b006c4ec84932786074473983cb0d4e0024a2f81210d0e022c06f84c7221a317c3c289012c0a36ec205847108f656dc1c984b5002a47bc00c80288037517c07e80090116037c09080fb0036018c71080a0803703ec090856901be01ec01c40198136027c00c4009a8be002200cc0cd23dd00260178009003e006c01083ab18821b740438025009a01640ef803100320d1407a80731a6900c60178009004a0164491401983be0eac31094b7068a3b8c7748d3503ba00647724025801200bc1d5931a801300cc98a8009010e00c401281df016600d4024810f02261864035805710e501260048033262a082a01ac1df010e36440918112806700bc35584930066045401a856f078500d60198009020500ce09d80098d56124c018802f02be2ba40044031805e124c61b931d1a0203b401897b92f8a04dc23583c50282033425f4031892600bc61b8049263a040c09d402f805e1b244098061005e03b429186d70d5600942498033003e00c401a82f70172361403297b92f8a57bc23581d30281019606f955510661cec034819701cd00ce017802501be555407686d700ca065c419873b05ea01a4bdc80331eaa5e2a019c06100661b7417c977a80d3021c0d681ab02560252032c02501f600bc01280df02421b5c03280450e5e38840314065aaaa0bd41ad826117a1018601786d711c500be989802f251e203c0ff402f82420094249815b0ace00bc689839301be028a017c0252aaa04849898493005e4a3cbda8393073e0e040ff8e632f7203f4293806101d601a2030c025017601146c2819b001d00beaaa802f025202ec05e8119010e01ac030402fa6260094aaa849300ca013c08c81ff00e21aac017812103be03ac75e4071818a0482032c1210926185cb284061817a048c4394037806e09dc657860908d2009a029c081081500f62fa8026805702b402f820f002d00a607780c0802b009c622800f0f761ebc15840078726001c0148053074e0e7c1fe802b08fe413c61f803d0242008c00a82bb092e043400780e101c900f60908213016203ea00ac023067a018401b822512da08fc8b397731c165ecc151803d01a6038402280f300290186393802300623862015c12108fe019423880610055014e0148121028e01c4238839300a60292038c121005611c41c9806100c900a600380292bf6081c0158157003a19041b1807100ed00a600580072e5a2fa4afd83ab209e00a403e8d77026a24e203ec5c90c9601f2014c3ab000e008c0f98029259501f62b78f4b1911001ea2f80fd00fa001c03f83a502421754032407f800e517c07e807d029a0192003d45f01fa001c03f814d0055029602088c1007101fe1d2800728be03f409085d50055015e34580951815001e02b945f01fa11c41c9807f029e053400e800727ea059c020407fa8be03f42388393074a04842ea80618c2a018434380ff27ea0d9c1b28445024e433c05287890a5609941bb40578612517c07e807f029e053402b407fa8be0e94aaa8121025a01e42c3807080fb11fca2f807e807f517c03e400d8ae202440ad81550c4215c40f5859b007e0e94afb945f0122056c0f0800b144620d40a5833d023a5984006415b8d5600220aac1e10c4215c42cd81eb2bee288c10f8c1f22fa57ac4a7814b0c72393ca098349011d04b605880450252201c3c4812c80330f6c00c415387ca00620a8c3f5003101ce0398018829b176c00c41478bc200620a1c4db0031050627b853e827f13dc213405b8a36016a09ec51d00b5) (ReplayFast.packedGroup 5 0x3c307868700121b0c3bc873d10624094058800d008e035c5a584df010e00543f180fd07965f0c9e28082802b149c009c1af11ce065c09e400d801e183c34386c30e7a02c42b58079001a149c0d7813d032e239c14f806725ee021a006c6c30e7a20c481280b100220d7c3f190cf01fa002c099814311ce01b40cb831306ad002e361873d00ce0bd4a1b8d5b032e09840d6842d262d00260748104800f004400382f5010a356a003c009032e07840908005001e183c0588001000e183c34386c30ef252e44384009800207840908005001e183c008943701620d7c1ab82eb0d0e1b0c3bc8303000f042c03c80d6800b00440f0835f04e60bc472e83590c6e001c002803d0261001672e86371a5e0b8443380051bcd001e31b827306be488c1de82e701f204240578021004d00161398d5b05fa0d7c1ac82f1018e02acbc581251225000e00080050006001c0858083025e012a003c00500020bb400380f101ae0d8c6138100800f00149e287710f1207149f680548007001400180070002002c08e800900260c1c3bb873b0f8a1fa400a8019002e0034007861300ba25642a581b1086e5332006c34701c6003200cc05f025e011a00bc0050006001c000800b023a057c004801515d200149da92c10006004c18387710f121ddc3e280070c420bd4355800102b6166c244839301ee12bc0ce801700be3cb4023401582be188417a86ab06fa010c05f8107258215c400681eb006d004e0028003000e081c02180050006001c10395fb000200ac35582f5001604740af800900260e4c05b97130912024425787c70e7a01bc4ac8d0d00b9004e103959c80131a2c000883321961cbc3e28669040e00ac16984ae800f1a2c07d83072166037c37c4003800a000407880db01ae04040af820f05ba000c09082210422185c04b853501fa018c011814704c2081438e83cb0726014a001c2f5000a000407880d70202001c1b0819d01b64c0c3108003028a33a4365809b04ba26942b7811680070014000800b000603c406b81010ae2056c244809122de1e243e8823b27e1001e34586191e29001605a800129c204b2000c01328be00040908015000a051c0048041003a202400780c500720bb4182801e800b517c0008121002a0314009800728be000409080050b29004ea2f80010075001ea2f800101f50016000945f0076037a000c00126360eac310890700024c5400a945f00124c4c36480ed000e00642cb801300361a9cb8580050282071cb674005802a000498a8621120e4c4c36480ed0032124c05386d70012134c2678089013a033c002401b80024c4c3648015262a188448383ab01da)) (q (ReplayFast.packedGroup 1 0x1be43e080b10002002c111807480170484007860f0d0e20cc3f486c30e7a02c42b58011001a005403c854510e6149c009800a802b011c06b82a6801b) (ReplayFast.packedGroup 0 0x517c0018007012207840908005001e183c34380070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42857 : (runProg 6 (evenMask 217) (s42857,get4 s42857 0) p42857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h38 h63 h64 h78 h84 h90 h93 h96 h102 h107 h108 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u38 (R u14 Z2368 14) 38) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3801,(R Z7825 u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R Z5080 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1851,Z6018,Z1851,Z1851⟩,⟨Z2764,(R (R Z6997 u28 28) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z182,(R Z4160 u84 84),Z182,Z182⟩,⟨Z1082,(R Z5242 u96 96),Z1082,Z1082⟩,⟨Z2074,Z6354,Z2074,Z2074⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7251 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4464 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5406 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6724,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3351,(R (R Z7464 u16 16) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z578,(R Z4762 u84 84),Z578,Z578⟩,⟨(R u65 Z1692 65),Z5668,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z6849,Z2556,Z2556⟩,⟨Z3609,(R Z7665 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5122 u84 84) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1919 u102 102),(R Z6086 u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7066 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z247,Z4231,Z247,Z247⟩,⟨Z1119,Z5290,Z1119,Z1119⟩,⟨(R u121 Z2126 121),Z6422,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),(R (R Z7303 u16 16) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4570,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,Z5465,Z1376,Z1376⟩,⟨(R u126 Z2380 126),Z6758,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R (R Z7488 u16 16) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u93 Z644 93),(R Z4793 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1741,Z5764,Z1741,Z1741⟩,⟨Z2611,(R Z6878 u108 108),Z2611,Z2611⟩,⟨Z3651,(R Z7738 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z5166 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u38 Z1948 38) u46 46),Z6150,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2864,(R Z7124 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z317 7),(R Z4284 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5322 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2226 107),(R Z6534 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3188 62),(R (R Z7407 u16 16) u108 108),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z490 u90 90),Z4650,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5497,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2454,(R (R Z6791 u16 16) u116 116),Z2454,Z2454⟩,⟨Z3489,(R Z7535 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z733 71),Z4843,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1790 u43 43),Z5823,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2658,Z6896,Z2658,Z2658⟩,⟨Z3710,(R (R Z7759 u28 28) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4022,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5200 u90 90),Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z6274,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),(R Z7161 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4348,Z334,Z334⟩,⟨(R Z1205 u56 56),(R Z5361 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2256,(R Z6646 u116 116),Z2256,Z2256⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7444 u16 16) u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z532 107),Z4688,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1553,(R Z5626 u96 96),Z1553,Z1553⟩,⟨Z2504,Z6822,Z2504,Z2504⟩,⟨Z3531,(R (R Z7593 u28 28) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4896,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1825,Z5958,Z1825,Z1825⟩,⟨Z2682,(R Z6949 u28 28),Z2682,Z2682⟩,⟨Z3757,(R Z7799 u108 108),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3808,(R Z7832 u116 116),(R u1 Z7 1)⟩,⟨Z868,(R (R Z5084 u84 84) u90 90),Z868,Z868⟩,⟨(R Z1867 u116 116),Z6030,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2770 u125 125),(R Z7018 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4168 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1095,Z5252,Z1095,Z1095⟩,⟨Z2083,Z6370,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7274 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4490,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5431 u96 96),Z1341,Z1341⟩,⟨Z2326,Z6735,Z2326,Z2326⟩,⟨Z3357,(R (R Z7470 u16 16) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z586,(R Z4768 u90 90),Z586,Z586⟩,⟨(R u65 Z1700 65),Z5685,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6858,Z2576,Z2576⟩,⟨Z3615,(R Z7676 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5130 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1923,Z6102,Z1923,Z1923⟩,⟨(R u63 Z2836 63),(R Z7075 u16 16),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4236,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1126,Z5296,Z1126,Z1126⟩,⟨Z2151,Z6446,Z2151,Z2151⟩,⟨(R u121 Z3059 121),(R Z7339 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z446 14),Z4575,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1384,Z5469,Z1384,Z1384⟩,⟨(R u63 Z2404 63),(R Z6764 u16 16),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3437,Z7500,Z3437,Z3437⟩⟩,⟨⟨(R (R (R u14 Z674 14) u16 16) u46 46),Z4801,(R (R (R u14 Z674 14) u16 16) u46 46),(R (R (R u14 Z674 14) u16 16) u46 46)⟩,⟨Z1754,Z5770,Z1754,Z1754⟩,⟨Z2619,Z6884,Z2619,Z2619⟩,⟨Z3671,(R Z7743 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3895,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R Z5174 u84 84),Z971,Z971⟩,⟨(R u7 Z1981 7),Z6166,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2913 120),(R Z7132 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4295 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5342 u90 90) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2233 107),(R Z6550 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3202 126),(R (R Z7413 u16 16) u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z499,Z4656,Z499,Z499⟩,⟨(R u93 Z1476 93),(R Z5588 u96 96),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6799,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3501,(R Z7553 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),Z4860,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1797,Z5833,Z1797,Z1797⟩,⟨(R Z2662 u116 116),Z6900,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3725,(R (R Z7765 u28 28) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4036,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u29 29),(R Z5204 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2019 71),(R Z6306 u16 16),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R Z7178 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4364,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5377 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2260,(R Z6666 u116 116),Z2260,Z2260⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7448 u16 16) u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z546,Z4703,Z546,Z546⟩,⟨(R Z1574 u29 29),(R Z5633 u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2509 57),Z6832,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R Z7614 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5060 u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z5977,Z1829,Z1829⟩,⟨(R Z2692 u56 56),(R Z6961 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3762,(R Z7804 u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R Z7840 u116 116),(R u1 Z15 1)⟩,⟨Z877,(R Z5095 u84 84),Z877,Z877⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7025 u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),Z5269,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2105 u43 43),(R Z6386 u108 108),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7288 u108 108) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4500,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5441 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z6744 u108 108),Z2336,Z2336⟩,⟨Z3385,(R (R Z7475 u16 16) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z596 u108 108),Z4778,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1706,Z5691,Z1706,Z1706⟩,⟨Z2584,Z6864,Z2584,Z2584⟩,⟨Z3619,(R (R Z7695 u28 28) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R Z5134 u84 84),Z938,Z938⟩,⟨(R u38 Z1931 38),Z6118,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2843 63),(R Z7079 u16 16),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4248,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u7 Z1132 7),Z5303,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u46 46),(R Z6478 u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3092 u64 64),Z7383,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u14 Z457 14),Z4584,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1390,Z5483,Z1390,Z1390⟩,⟨(R Z2423 u43 43),(R Z6779 u16 16),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3447,(R Z7510 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),Z4811,(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1761 u102 102),Z5777,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2634,Z6888,Z2634,Z2634⟩,⟨Z3677,(R Z7749 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3985 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z977,(R Z5181 u84 84),Z977,Z977⟩,⟨(R u7 Z1990 7),(R Z6194 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z7143 u116 116),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4300 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R Z5347 u90 90) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6586 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3206 126),(R (R Z7424 u16 16) u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4667,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u93 Z1487 93),(R Z5596 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2488,Z6807,Z2488,Z2488⟩,⟨Z3509,(R Z7568 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z749 71),Z4864,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,Z5843,Z1814,Z1814⟩,⟨Z2668,(R (R Z6936 u16 16) u28 28),Z2668,Z2668⟩,⟨Z3735,Z7771,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R Z4124 u84 84),Z141,Z141⟩,⟨Z1056,Z5214,Z1056,Z1056⟩,⟨Z2030,(R Z6318 u16 16),Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R (R Z7198 u16 16) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4432 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),(R Z5393 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2264 u43 43),(R Z6682 u116 116),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3322,(R (R Z7452 u16 16) u28 28),Z3322,Z3322⟩⟩,⟨⟨Z561,Z4716,Z561,Z561⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5639 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z6841 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,(R Z7633 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z827 1),(R Z5067 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1833,(R Z5990 u28 28),Z1833,Z1833⟩,⟨(R Z2740 u61 61),(R Z6980 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3778,Z7811,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R Z7848 u116 116),(R u65 Z19 65)⟩,⟨Z887,(R Z5100 u84 84),Z887,Z887⟩,⟨Z1885,Z6070,Z1885,Z1885⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7043 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4206,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,Z5273,Z1113,Z1113⟩,⟨(R u121 Z2119 121),Z6406,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R (R Z7297 u16 16) u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4562,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,Z5448,Z1370,Z1370⟩,⟨(R Z2345 u125 125),(R Z6749 u16 16),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,(R Z7482 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R Z625 u29 29),(R Z4787 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1726,Z5698,Z1726,Z1726⟩,⟨Z2605,Z6869,Z2605,Z2605⟩,⟨Z3644,(R Z7721 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨Z943,(R Z5152 u84 84),Z943,Z943⟩,⟨(R u38 Z1940 38),Z6134,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 Z2855 120),(R Z7091 u108 108),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4274 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5317 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u108 108),Z6502,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7401 u16 16) u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z481,Z4632,Z481,Z481⟩,⟨Z1430,Z5490,Z1430,Z1430⟩,⟨(R u107 Z2434 107),(R Z6786 u16 16),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3455,(R Z7520 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z720 7),(R Z4834 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z5817,Z1765,Z1765⟩,⟨Z2652,Z6892,Z2652,Z2652⟩,⟨Z3696,(R Z7753 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,(R Z5193 u90 90),Z986,Z986⟩,⟨(R u7 Z1996 7),(R Z6234 u16 16),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R Z2929 u116 116) 120),Z7151,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4319 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5356 u90 90),Z1182,Z1182⟩,⟨(R u107 Z2241 107),Z6618,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7434 u16 16) u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4679,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5612 u96 96),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2500,Z6815,Z2500,Z2500⟩,⟨Z3519,(R Z7589 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z802,Z4884,Z802,Z802⟩,⟨Z1821,Z5855,Z1821,Z1821⟩,⟨Z2675,(R (R Z6942 u16 16) u108 108),Z2675,Z2675⟩,⟨Z3750,(R Z7785 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z164,(R Z4142 u84 84),Z164,Z164⟩,⟨Z1072,Z5220,Z1072,Z1072⟩,⟨Z2061,(R Z6338 u16 16),Z2061,Z2061⟩,⟨(R u121 Z2957 121),(R Z7217 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4447 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z5399 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z6714,Z2310,Z2310⟩,⟨Z3327,(R Z7458 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z573,(R Z4756 u84 84),Z573,Z573⟩,⟨(R u1 Z1663 1),(R Z5648 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R Z6845 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R Z7645 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5073 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,Z6002,Z1837,Z1837⟩,⟨Z2748,(R Z6993 u28 28),Z2748,Z2748⟩,⟨Z3784,(R Z7817 u116 116),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R Z7827 u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z5081 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,(R Z6022 u116 116),Z1857,Z1857⟩,⟨(R Z2766 u125 125),(R (R Z6999 u28 28) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z185,(R Z4162 u84 84),Z185,Z185⟩,⟨Z1088,(R Z5245 u96 96),Z1088,Z1088⟩,⟨(R u120 Z2075 120),Z6358,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2965,(R (R Z7253 u28 28) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z386,Z4476,Z386,Z386⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5408 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6725,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,(R Z7465 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z580,(R Z4763 u84 84),Z580,Z580⟩,⟨(R u65 Z1694 65),Z5670,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6852 u108 108),Z2560,Z2560⟩,⟨Z3611,(R Z7669 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),(R (R Z5123 u84 84) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u102 102),Z6090,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7070 u16 16),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u14 Z258 14),Z4232,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1123,Z5292,Z1123,Z1123⟩,⟨(R u121 Z2128 121),Z6430,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7304 u16 16),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z436,Z4571,Z436,Z436⟩,⟨Z1377,Z5466,Z1377,Z1377⟩,⟨(R u126 Z2386 126),Z6759,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,Z7490,Z3430,Z3430⟩⟩,⟨⟨(R Z647 u78 78),(R Z4794 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1746,Z5766,Z1746,Z1746⟩,⟨(R Z2612 u116 116),(R (R Z6879 u108 108) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3661,(R (R Z7739 u28 28) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z5170 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6154 u108 108),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R Z2877 u127 127),(R Z7126 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4286 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z5323 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2228 107),(R Z6538 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7408 u16 16),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4652,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5499,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2459,Z6793,Z2459,Z2459⟩,⟨Z3491,(R Z7544 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z736 71),Z4844,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1791 u43 43),Z5824,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2659,(R Z6897 u108 108),Z2659,Z2659⟩,⟨Z3712,(R (R Z7761 u28 28) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4024,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5201 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2013 71),(R Z6278 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),(R Z7163 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4352,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u56 56),(R Z5374 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2257,Z6650,Z2257,Z2257⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7445 u16 16) u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4694,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u63 Z1560 63),(R Z5628 u96 96),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2505 u108 108),Z6823,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3533,(R Z7594 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R Z809 u96 96),Z4899,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1826,Z5962,Z1826,Z1826⟩,⟨Z2686,Z6953,Z2686,Z2686⟩,⟨Z3758,Z7800,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R Z7833 u108 108),(R u1 Z12 1)⟩,⟨Z869,(R (R Z5086 u84 84) u90 90),Z869,Z869⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6041 u16 16),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2771 u125 125),(R Z7020 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4170 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1098 u30 30),Z5253,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),Z6374,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7276 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4494,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1358,(R Z5433 u96 96),Z1358,Z1358⟩,⟨Z2330,(R Z6738 u28 28),Z2330,Z2330⟩,⟨Z3359,(R Z7471 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z589,Z4772,Z589,Z589⟩,⟨(R u65 Z1701 65),Z5687,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2579,(R Z6859 u108 108),Z2579,Z2579⟩,⟨Z3616,(R Z7688 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5131 u84 84),Z917,Z917⟩,⟨(R u38 Z1925 38),Z6106,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2839 63),(R Z7076 u16 16),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z285,Z4239,Z285,Z285⟩,⟨Z1127,Z5298,Z1127,Z1127⟩,⟨(R Z2157 u46 46),Z6462,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7359 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u14 Z452 14),Z4576,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1386,Z5471,Z1386,Z1386⟩,⟨(R u63 Z2409 63),Z6766,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3443,(R Z7502 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),Z4805,(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1758,Z5772,Z1758,Z1758⟩,⟨Z2620,Z6885,Z2620,Z2620⟩,⟨Z3672,(R (R Z7744 u28 28) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3927,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R Z5176 u84 84),Z973,Z973⟩,⟨(R u7 Z1984 7),(R Z6174 u16 16),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2914 120),(R (R Z7133 u28 28) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4296 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R Z5344 u90 90) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2234 107),(R (R Z6554 u28 28) u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3203 126),(R Z7416 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z514,Z4658,Z514,Z514⟩,⟨(R u93 Z1479 93),(R Z5591 u96 96),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6804 u116 116),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3503,(R Z7561 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),Z4861,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1799 107),Z5838,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2663 u116 116),(R Z6913 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3729,(R (R Z7766 u28 28) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4042,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1051 93),(R Z5206 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2021 71),(R (R Z6309 u16 16) u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7186 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4422 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R Z5378 u90 90),Z1235,Z1235⟩,⟨Z2261,Z6669,Z2261,Z2261⟩,⟨Z3318,(R (R (R Z7449 u16 16) u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z548,Z4704,Z548,Z548⟩,⟨(R u93 Z1590 93),(R Z5634 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2512 57),(R Z6837 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R Z7616 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z817 1),(R Z5061 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z5978,Z1830,Z1830⟩,⟨Z2719,(R Z6972 u28 28),Z2719,Z2719⟩,⟨Z3763,(R Z7806 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R Z7843 u108 108),(R u1 Z16 1)⟩,⟨Z879,(R Z5096 u84 84),Z879,Z879⟩,⟨(R u38 Z1876 38),Z6054,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u62 Z2781 62),(R Z7029 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4181 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5270,Z1103,Z1103⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6390,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3018,(R Z7289 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),Z4506,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),Z5444,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,Z6745,Z2339,Z2339⟩,⟨Z3386,(R (R Z7479 u16 16) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R Z597 u108 108),Z4782,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1712,Z5693,Z1712,Z1712⟩,⟨Z2585,(R Z6865 u108 108),Z2585,Z2585⟩,⟨Z3620,(R Z7714 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R Z5136 u84 84),Z940,Z940⟩,⟨(R u38 Z1934 38),Z6122,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2848 u56 56),(R (R Z7080 u16 16) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4263 u90 90) u96 96),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u7 Z1135 7),Z5305,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,(R Z6486 u116 116),Z2171,Z2171⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7390 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z459 14),Z4624,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1391,Z5486,Z1391,Z1391⟩,⟨(R u107 Z2428 107),(R Z6780 u16 16),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3451,(R Z7512 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z705,(R Z4826 u96 96),Z705,Z705⟩,⟨Z1762,Z5779,Z1762,Z1762⟩,⟨Z2635,Z6889,Z2635,Z2635⟩,⟨Z3679,(R (R Z7750 u28 28) u108 108),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3986 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5183 u84 84),Z980,Z980⟩,⟨(R u7 Z1992 7),Z6202,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z7146,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4306 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R (R Z5348 u90 90) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6602,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 Z3207 126),(R Z7427 u16 16),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4668,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1490 93),(R Z5609 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2489,(R Z6808 u28 28),Z2489,Z2489⟩,⟨Z3512,(R Z7578 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z751 71),Z4866,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z5845,Z1818,Z1818⟩,⟨Z2669,(R Z6939 u16 16),Z2669,Z2669⟩,⟨Z3737,(R Z7772 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4126 u84 84) u90 90),Z161,Z161⟩,⟨(R u93 Z1058 93),Z5216,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u38 Z2032 38),(R Z6326 u16 16),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u121 Z2953 121),(R (R Z7200 u16 16) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4440 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1251 57),(R Z5395 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2266 u43 43),(R (R Z6694 u108 108) u116 116),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3323,(R Z7454 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4751 u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5641 u96 96),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6842 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7639 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),(R Z5068 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,Z5994,Z1834,Z1834⟩,⟨(R Z2741 u61 61),(R Z6982 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3780,(R Z7812 u108 108),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R (R Z7849 u108 108) u116 116),(R u65 Z20 65)⟩,⟨Z897,(R (R Z5115 u84 84) u96 96),Z897,Z897⟩,⟨Z1897,Z6074,Z1897,Z1897⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7051 u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4208,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5275,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6409 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7300 u16 16),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4564,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z5449,Z1372,Z1372⟩,⟨(R Z2346 u125 125),Z6752,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,(R (R (R Z7484 u16 16) u108 108) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u93 Z637 93),(R Z4789 u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u38 Z1729 38),Z5700,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2607 u116 116),(R Z6872 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3645,(R Z7734 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z5153 u84 84),Z958,Z958⟩,⟨(R u38 Z1943 38),Z6138,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 Z2857 120),(R Z7097 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4275 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R Z5319 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2186 u108 108),(R Z6518 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3120 u108 108),(R Z7402 u16 16),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4636,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5492,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2438 107),(R Z6788 u16 16),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3456,(R Z7525 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R Z4836 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1787 u43 43),Z5818,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2655,Z6893,Z2655,Z2655⟩,⟨Z3706,(R Z7754 u28 28),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,(R (R Z5195 u90 90) u96 96),Z989,Z989⟩,⟨(R u7 Z1997 7),Z6238,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R Z2930 u116 116) 120),(R Z7154 u108 108),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4322,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1187,(R Z5357 u90 90),Z1187,Z1187⟩,⟨Z2253,(R Z6622 u116 116),Z2253,Z2253⟩,⟨(R u63 Z3231 63),(R Z7437 u16 16),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z525,Z4680,Z525,Z525⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5613 u96 96),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2501 u108 108),(R Z6816 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3521,(R Z7590 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4887,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1822,Z5858,Z1822,Z1822⟩,⟨Z2676,(R Z6943 u16 16),Z2676,Z2676⟩,⟨Z3753,(R Z7787 u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z165,(R Z4144 u84 84),Z165,Z165⟩,⟨Z1076,(R Z5237 u96 96),Z1076,Z1076⟩,⟨(R u120 Z2062 120),(R (R Z6342 u16 16) u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2961 121),(R Z7228 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4448 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5401 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2313,(R Z6716 u16 16),Z2313,Z2313⟩,⟨Z3333,(R (R Z7459 u16 16) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z574,(R Z4758 u84 84),Z574,Z574⟩,⟨(R u1 Z1666 1),Z5665,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R (R Z7648 u28 28) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,Z6006,Z1838,Z1838⟩,⟨Z2757,(R Z6994 u28 28),Z2757,Z2757⟩,⟨Z3789,(R Z7819 u108 108),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,(R (R Z7828 u108 108) u116 116),(R u1 Z5 1)⟩,⟨Z859,(R (R Z5082 u84 84) u90 90),Z859,Z859⟩,⟨(R (R Z1865 u108 108) u116 116),Z6026,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2767 u125 125),(R Z7012 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4164 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1089,Z5248,Z1089,Z1089⟩,⟨(R u120 Z2076 120),(R Z6362 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,Z4484,Z387,Z387⟩,⟨(R Z1312 u28 28),(R Z5410 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2322,(R Z6729 u116 116),Z2322,Z2322⟩,⟨Z3353,(R (R Z7466 u16 16) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z583,(R Z4764 u84 84),Z583,Z583⟩,⟨(R u65 Z1695 65),Z5681,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2572,Z6856,Z2572,Z2572⟩,⟨Z3613,(R Z7671 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5125 u84 84) u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1921 u102 102),(R Z6094 u116 116),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u126 Z2816 126),(R (R Z7072 u16 16) u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z4233,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1124,Z5293,Z1124,Z1124⟩,⟨Z2136,(R Z6434 u108 108),Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R (R Z7305 u16 16) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,Z4572,Z440,Z440⟩,⟨Z1378,Z5467,Z1378,Z1378⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6760 u108 108),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3433,(R Z7491 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u14 Z657 14),(R Z4795 u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1752,Z5768,Z1752,Z1752⟩,⟨Z2613,(R Z6880 u108 108),Z2613,Z2613⟩,⟨Z3663,(R Z7741 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R Z5172 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R u38 Z1950 38) u46 46),Z6158,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u120 Z2908 120),(R Z7129 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4291 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5325 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2230 107),(R Z6542 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3200 126),(R (R Z7409 u16 16) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4654,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5501,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6795,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3498,(R Z7548 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),Z4845,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1793 107),Z5826,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2660 u116 116),Z6898,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3713,(R (R Z7763 u28 28) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4026,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5202 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z6294 u16 16),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z7165 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4356,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1212 120),(R Z5375 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2258,Z6654,Z2258,Z2258⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7446 u16 16) u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4695,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u63 Z1562 63),(R Z5630 u96 96),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2506 u108 108),Z6826,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3534,(R (R Z7595 u28 28) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5057 u84 84) u90 90),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1827,(R Z5970 u16 16),Z1827,Z1827⟩,⟨(R Z2689 u56 56),(R Z6955 u108 108),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3759,(R Z7801 u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3818,(R Z7835 u116 116),(R u1 Z13 1)⟩,⟨Z873,(R Z5090 u84 84),Z873,Z873⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6042 u16 16),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2772,Z7022,Z2772,Z2772⟩⟩,⟨⟨(R Z192 u84 84),(R Z4171 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1100 u30 30),Z5254,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2091 57),Z6378,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7279 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4495,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R Z5435 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2332,Z6741,Z2332,Z2332⟩,⟨Z3382,(R (R Z7472 u16 16) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z594 u108 108),Z4774,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1703 65),Z5688,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,(R Z6861 u116 116),Z2581,Z2581⟩,⟨Z3617,(R Z7690 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z5132 u84 84),Z926,Z926⟩,⟨(R u38 Z1928 38),(R Z6110 u16 16),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2840 63),(R Z7077 u16 16),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z294 u78 78),Z4240,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,Z5299,Z1128,Z1128⟩,⟨(R Z2159 u46 46),Z6470,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3071,(R (R Z7360 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z453 14),Z4582,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1388,Z5481,Z1388,Z1388⟩,⟨(R u63 Z2411 63),Z6767,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3445,Z7506,Z3445,Z3445⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),Z4807,(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1759 u102 102),Z5774,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2623,(R Z6886 u16 16),Z2623,Z2623⟩,⟨Z3674,(R (R Z7746 u28 28) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3978 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,(R Z5178 u84 84),Z974,Z974⟩,⟨(R u7 Z1986 7),Z6178,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2920 120),(R (R Z7135 u28 28) u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4298 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R Z5345 u90 90) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2235 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3204 126),(R (R Z7419 u16 16) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4660,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1481 93),(R Z5592 u96 96),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2482,Z6805,Z2482,Z2482⟩,⟨Z3505,(R Z7563 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),Z4862,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1805 107),Z5839,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2664 u116 116),(R Z6915 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3732,(R (R Z7768 u28 28) u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4044,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,Z5210,Z1053,Z1053⟩,⟨(R u71 Z2022 71),(R (R Z6310 u16 16) u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R (R Z7192 u16 16) u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4423 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R Z5380 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2262,Z6670,Z2262,Z2262⟩,⟨Z3319,(R (R Z7450 u16 16) u28 28),Z3319,Z3319⟩⟩,⟨⟨Z550,Z4714,Z550,Z550⟩,⟨(R u93 Z1591 93),(R Z5636 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2518 57),(R Z6839 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R (R Z7628 u108 108) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),(R Z5063 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z5982,Z1831,Z1831⟩,⟨Z2729,Z6976,Z2729,Z2729⟩,⟨Z3775,(R Z7808 u108 108),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R (R Z7844 u108 108) u116 116),(R u1 Z17 1)⟩,⟨Z882,(R Z5097 u84 84),Z882,Z882⟩,⟨(R u38 Z1877 38),(R Z6062 u28 28),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R Z7032 u108 108) u116 116),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5271,Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R Z6394 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7290 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4508,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),Z5446,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2342 u125 125),(R Z6746 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,(R Z7480 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R Z598 u108 108),(R Z4784 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u38 Z1723 38),Z5694,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2586,Z6866,Z2586,Z2586⟩,⟨Z3633,(R Z7716 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,(R Z5150 u84 84),Z941,Z941⟩,⟨(R u38 Z1936 38),Z6126,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2852 120),(R Z7081 u16 16),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4266 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z5308,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,(R Z6493 u28 28),Z2180,Z2180⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7398 u16 16),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z464,Z4628,Z464,Z464⟩,⟨Z1392,Z5488,Z1392,Z1392⟩,⟨Z2429,(R (R Z6783 u16 16) u28 28),Z2429,Z2429⟩,⟨Z3452,Z7516,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R Z4828 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u102 102),Z5781,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2637,Z6890,Z2637,Z2637⟩,⟨Z3689,(R Z7751 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3988 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z5185 u84 84),Z982,Z982⟩,⟨(R u7 Z1993 7),(R Z6218 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R Z2927 u116 116) 120),Z7147,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4307 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z5350 u90 90) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6610,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 Z3208 126),(R Z7428 u16 16),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z520,Z4675,Z520,Z520⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5610 u96 96),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2490,Z6811,Z2490,Z2490⟩,⟨Z3515,(R Z7586 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z754,Z4881,Z754,Z754⟩,⟨Z1819,Z5848,Z1819,Z1819⟩,⟨Z2670,(R Z6940 u16 16),Z2670,Z2670⟩,⟨Z3739,(R Z7778 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4128 u84 84) u90 90),Z162,Z162⟩,⟨(R u93 Z1064 93),Z5217,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u38 Z2041 38),(R Z6330 u16 16),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2955 121),(R Z7211 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4442 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5397 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2267 u43 43),(R Z6710 u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3325,(R Z7456 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4752 u84 84) u90 90),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5643 u96 96),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6843 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z7641 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),(R Z5069 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,Z5998,Z1835,Z1835⟩,⟨(R Z2743 u61 61),(R Z6988 u108 108),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3782,(R (R Z7813 u108 108) u116 116),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R (R Z5117 u84 84) u96 96),Z909,Z909⟩,⟨Z1911,Z6078,Z1911,Z1911⟩,⟨(R u126 Z2803 126),(R Z7053 u16 16),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4216,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,Z5286,Z1115,Z1115⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6410 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7301 u16 16),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4566,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,Z5450,Z1373,Z1373⟩,⟨(R Z2347 u125 125),(R Z6754 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,(R (R Z7485 u16 16) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z638,(R Z4791 u90 90),Z638,Z638⟩,⟨Z1736,Z5703,Z1736,Z1736⟩,⟨(R Z2608 u116 116),(R Z6874 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3647,(R Z7735 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R Z5155 u84 84),Z961,Z961⟩,⟨(R (R u38 Z1945 38) u46 46),Z6142,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u120 Z2858 120),(R Z7114 u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4276 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5320 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,(R Z6526 u116 116),Z2187,Z2187⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7403 u16 16),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z488 u78 78),Z4643,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5494,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2440 107),(R (R Z6789 u16 16) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3458,(R (R Z7527 u28 28) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),Z4839,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,Z5819,Z1788,Z1788⟩,⟨Z2656,Z6894,Z2656,Z2656⟩,⟨Z3707,(R (R Z7755 u28 28) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4012,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z991 u28 28),(R Z5196 u90 90),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u71 Z2007 71),(R Z6254 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2935 57),(R Z7156 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4340,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,(R Z5358 u90 90),Z1193,Z1193⟩,⟨Z2254,Z6626,Z2254,Z2254⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7440 u16 16) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),Z4686,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5615 u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2502 u108 108),Z6817,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3524,(R Z7591 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z806 u78 78),Z4889,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1823,Z5864,Z1823,Z1823⟩,⟨Z2680,(R (R Z6944 u16 16) u116 116),Z2680,Z2680⟩,⟨Z3754,(R Z7789 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z166,(R Z4150 u84 84),Z166,Z166⟩,⟨Z1077,(R Z5239 u96 96),Z1077,Z1077⟩,⟨(R u120 Z2064 120),(R Z6346 u16 16),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2962 121),(R Z7234 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4455 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5403 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6718,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,(R Z7461 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z575,(R Z4760 u84 84),Z575,Z575⟩,⟨(R u1 Z1672 1),Z5666,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),(R Z6847 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3574,(R Z7649 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5076 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1845,Z6010,Z1845,Z1845⟩,⟨Z2758,(R Z6995 u28 28),Z2758,Z2758⟩,⟨Z3799,(R Z7821 u116 116),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R Z7830 u116 116),(R u1 Z6 1)⟩,⟨Z864,(R (R Z5083 u84 84) u90 90),Z864,Z864⟩,⟨(R Z1866 u108 108),Z6029,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2769 u125 125),Z7016,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z189,(R Z4167 u84 84),Z189,Z189⟩,⟨Z1092,Z5251,Z1092,Z1092⟩,⟨(R Z2078 u102 102),Z6366,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7255 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4488,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5413 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2323,(R Z6733 u16 16),Z2323,Z2323⟩,⟨Z3355,(R Z7469 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z584,(R Z4766 u84 84),Z584,Z584⟩,⟨(R u65 Z1698 65),Z5682,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2573,Z6857,Z2573,Z2573⟩,⟨Z3614,(R Z7674 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R Z5128 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1922 u102 102),Z6098,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2825,(R Z7073 u16 16),Z2825,Z2825⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z4235,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨Z1125,Z5294,Z1125,Z1125⟩,⟨Z2140,(R Z6442 u116 116),Z2140,Z2140⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7322 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u14 Z441 14),Z4574,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1381,Z5468,Z1381,Z1381⟩,⟨Z2401,Z6761,Z2401,Z2401⟩,⟨Z3434,(R Z7499 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z4797 u90 90),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1753,Z5769,Z1753,Z1753⟩,⟨Z2617,(R Z6883 u116 116),Z2617,Z2617⟩,⟨Z3665,(R Z7742 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R Z5173 u84 84),Z969,Z969⟩,⟨Z1977,(R Z6162 u116 116),Z1977,Z1977⟩,⟨(R u120 Z2912 120),(R Z7130 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4292 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5340 u90 90) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2232 107),(R Z6546 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3201 126),(R Z7410 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,Z4655,Z493,Z493⟩,⟨(R u93 Z1475 93),Z5504,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6796 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3500,(R Z7550 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),Z4847,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1796 107),Z5830,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2661 u116 116),(R Z6899 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3715,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4030,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1047 u29 29),(R Z5203 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u71 Z2018 71),(R Z6298 u16 16),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R (R Z7168 u108 108) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4362,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),(R Z5376 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2259,Z6662,Z2259,Z2259⟩,⟨(R u126 Z3302 126),(R (R Z7447 u16 16) u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z540,Z4696,Z540,Z540⟩,⟨(R u63 Z1563 63),(R Z5632 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2507,(R Z6829 u28 28),Z2507,Z2507⟩,⟨Z3545,(R Z7596 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z811,(R Z5058 u84 84),Z811,Z811⟩,⟨Z1828,Z5974,Z1828,Z1828⟩,⟨(R Z2691 u56 56),(R Z6957 u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3760,Z7803,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R (R Z7838 u108 108) u116 116),(R u1 Z14 1)⟩,⟨Z875,(R Z5092 u84 84),Z875,Z875⟩,⟨(R (R Z1870 u108 108) u116 116),Z6046,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u62 Z2777 62),(R Z7023 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z194,(R Z4172 u84 84),Z194,Z194⟩,⟨(R Z1101 u30 30),Z5256,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2093 57),Z6382,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7283 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4498,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1363 u28 28),(R Z5437 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,Z6743,Z2334,Z2334⟩,⟨Z3384,(R Z7474 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R Z595 u108 108),Z4777,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1704 65),Z5689,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,Z6863,Z2582,Z2582⟩,⟨Z3618,(R (R Z7693 u28 28) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R Z5133 u84 84),Z935,Z935⟩,⟨(R u38 Z1930 38),Z6114,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2842 63),(R (R Z7078 u16 16) u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4247,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1129,Z5301,Z1129,Z1129⟩,⟨(R Z2161 u46 46),Z6474,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3079,(R Z7381 u116 116),Z3079,Z3079⟩⟩,⟨⟨Z456,Z4583,Z456,Z456⟩,⟨Z1389,Z5482,Z1389,Z1389⟩,⟨(R u63 Z2417 63),Z6772,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3446,(R Z7508 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4809,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R Z1760 u102 102),Z5775,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2632,Z6887,Z2632,Z2632⟩,⟨Z3675,(R Z7747 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3980 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,(R Z5179 u84 84),Z976,Z976⟩,⟨(R u7 Z1987 7),Z6190,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2924 120),Z7137,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4299 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5346 u90 90) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6570,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3205 126),(R (R Z7421 u16 16) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4666,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u93 Z1484 93),(R Z5594 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2484,Z6806,Z2484,Z2484⟩,⟨Z3506,(R Z7566 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),Z4863,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1808 107),Z5841,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2665,(R Z6934 u16 16),Z2665,Z2665⟩,⟨Z3733,Z7769,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1054 93),Z5212,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2023 71),(R Z6314 u16 16),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),(R Z7195 u16 16),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4431 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R Z5391 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2263 u43 43),(R Z6674 u108 108),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3321,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z555,Z4715,Z555,Z555⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5638 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6840 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7632 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z825 1),(R Z5066 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1832,Z5986,Z1832,Z1832⟩,⟨Z2735,(R Z6978 u108 108),Z2735,Z2735⟩,⟨Z3776,(R Z7810 u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R Z7845 u108 108),(R u1 Z18 1)⟩,⟨Z885,(R Z5098 u84 84),Z885,Z885⟩,⟨(R u38 Z1879 38),Z6066,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 Z2790 62),(R Z7038 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4203 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5272,Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6398,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R Z7295 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4560,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,Z5447,Z1369,Z1369⟩,⟨(R Z2344 u125 125),Z6748,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,(R (R Z7481 u16 16) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z599,(R (R Z4786 u90 90) u96 96),Z599,Z599⟩,⟨(R u38 Z1724 38),Z5696,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2596,(R Z6867 u116 116),Z2596,Z2596⟩,⟨Z3642,(R Z7719 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,(R Z5151 u84 84),Z942,Z942⟩,⟨(R u38 Z1937 38),(R Z6130 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2854 120),(R Z7085 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4268 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R Z5315 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u108 108),Z6498,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7400 u16 16),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z470,Z4631,Z470,Z470⟩,⟨Z1393,Z5489,Z1393,Z1393⟩,⟨(R u107 Z2432 107),(R Z6785 u16 16),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3454,(R Z7518 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R Z4832 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u102 102),Z5784,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2651,(R Z6891 u28 28),Z2651,Z2651⟩,⟨Z3691,(R (R Z7752 u28 28) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R Z5188 u84 84),Z983,Z983⟩,⟨(R u7 Z1995 7),(R Z6226 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2928 120),(R Z7148 u108 108),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4308 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5353 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6614 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 Z3209 126),(R (R Z7430 u16 16) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z522,Z4676,Z522,Z522⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5611 u96 96),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2495,Z6812,Z2495,Z2495⟩,⟨Z3517,(R Z7588 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z791,Z4883,Z791,Z791⟩,⟨Z1820,Z5853,Z1820,Z1820⟩,⟨Z2674,(R Z6941 u16 16),Z2674,Z2674⟩,⟨Z3741,(R Z7780 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z163,(R Z4131 u84 84),Z163,Z163⟩,⟨(R u93 Z1067 93),Z5218,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2055 u56 56),(R (R Z6334 u16 16) u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2956 121),(R Z7213 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4443 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R Z5398 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z6713,Z2295,Z2295⟩,⟨Z3326,(R (R Z7457 u16 16) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4753 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5645 u96 96),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,(R Z7644 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z845 65),(R Z5071 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,Z6001,Z1836,Z1836⟩,⟨(R Z2744 u61 61),(R Z6990 u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3783,(R Z7814 u108 108),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5121 u84 84) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1914,Z6082,Z1914,Z1914⟩,⟨(R u126 Z2807 126),Z7062,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4224,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,Z5288,Z1116,Z1116⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6418,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3033 57),(R Z7302 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4568,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z5452,Z1375,Z1375⟩,⟨(R u126 Z2377 126),Z6756,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R (R Z7486 u16 16) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u93 Z641 93),(R Z4792 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1740,Z5762,Z1740,Z1740⟩,⟨(R Z2610 u116 116),(R Z6876 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3649,(R (R Z7737 u28 28) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R Z5165 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u38 Z1946 38) u46 46),Z6146,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2863,(R Z7116 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z316 7),(R Z4283 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5321 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u108 108),(R Z6533 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7404 u16 16),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4644,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5495,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2451 u127 127),(R Z6790 u16 16),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3488,(R (R Z7529 u28 28) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z725 7),Z4842,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1789 u43 43),Z5821,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2657,Z6895,Z2657,Z2657⟩,⟨Z3708,(R (R Z7757 u28 28) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,⟨(R Z995 u28 28),(R Z5198 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2010 71),Z6262,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),Z7158,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4342,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1199,(R Z5359 u90 90),Z1199,Z1199⟩,⟨Z2255,(R Z6638 u108 108),Z2255,Z2255⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7442 u16 16) u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4687,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5625 u96 96),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2503 u108 108),(R Z6819 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3528,(R Z7592 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4892,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1824,Z5954,Z1824,Z1824⟩,⟨Z2681,Z6947,Z2681,Z2681⟩,⟨Z3756,Z7798,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z178,(R Z4152 u84 84),Z178,Z178⟩,⟨Z1079,(R Z5241 u96 96),Z1079,Z1079⟩,⟨(R u120 Z2073 120),Z6350,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2963 121),(R Z7244 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4462 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1296,(R Z5404 u90 90),Z1296,Z1296⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6721 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3341,(R Z7463 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z577,(R Z4761 u84 84),Z577,Z577⟩,⟨(R u65 Z1689 65),Z5667,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z6848,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3575,(R (R Z7650 u28 28) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5078 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,(R Z6014 u108 108),Z1848,Z1848⟩,⟨Z2761,(R Z6996 u28 28),Z2761,Z2761⟩,⟨Z3800,(R Z7823 u108 108),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42857 ok42857)
