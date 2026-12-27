import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s40785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 57349) (lf 57349)) (node (lf 121506840682637) (lf 918817891968008216) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362469408) (lf 8265096210403906191418) (lf 4362469408) (lf 4362469408)) (node (lf 120410617757850) (lf 666609716973174796) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 352267) (lf 3277151) (lf 352267) (lf 352267)) (node (lf 12013854883) (lf 954848888547098652) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 8412724220483030745172) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 7674566191972782178324) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 1116987274648551468) (lf 1204243) (lf 1204243)) (node (lf 3221594124) (lf 8265096202707324796972) (lf 3221594124) (lf 3221594124)) (node (lf 8707800064226900869260) (lf 1103490770289606676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110620845065368920025317422) (lf 7969903251635556663322) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 48929945346069) (lf 1117004866834595916) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550840499) (lf 8486529193584326639668) (lf 12550840499) (lf 12550840499)) (node (lf 48384216547348) (lf 134704133898320) (lf 48384216547348) (lf 48384216547348)) (node (lf 2039929) (lf 972878686393663536) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 6375596055) (lf 8412580072309605793816) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 9150620990736868098106) (lf 4765294659) (lf 4765294659)) (node (lf 1576312652513787934) (lf 7010483400919983849484) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 774704907479523460) (lf 126452897726475) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12148121733) (lf 7822338307344378200092) (lf 12148121733) (lf 12148121733)) (node (lf 118761216049288) (lf 8855446081551400173658) (lf 118761216049288) (lf 118761216049288)) (node (lf 130857387704486) (lf 7674539171474529533974) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1220629) (lf 1080962874132037643) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 9150666019036560490540) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 1103500666699710496) (lf 14027448519) (lf 14027448519)) (node (lf 16040943791) (lf 101165808025632) (lf 16040943791) (lf 16040943791))) (node (node (lf 119309428007063) (lf 1053965465221333003) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638307581975) (lf 1116994970222805046) (lf 34638307581975) (lf 34638307581975)) (node (lf 14497235142) (lf 666607518621007880) (lf 14497235142) (lf 14497235142)) (node (lf 2007261) (lf 909834889216999492) (lf 2007261) (lf 2007261)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 9463472261) (lf 9463472261)) (node (lf 87046201075363972919820304) (lf 9150539907251877609496) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 9150566950839874437184) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214430691536) (lf 7010555458514021908492) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1302673) (lf 1026904286984699928) (lf 1302673) (lf 1302673)) (node (lf 1368201) (lf 8855446047466539712540) (lf 1368201) (lf 1368201)) (node (lf 129207314800843) (lf 9150666047623862812768) (lf 129207314800843) (lf 129207314800843)) (node (lf 60480320978986) (lf 7305703369191469744150) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 117108525670547) (lf 128651921014838) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622125) (lf 7822284277342989189172) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178595533) (lf 1103489672657010736) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363505) (lf 855785095410728998) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 85232590831888008332066826) (lf 1080992560946429963) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 1117004865827602486) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 7969714090555602108424) (lf 15101272277) (lf 15101272277)) (node (lf 17248952545) (lf 8781623064364780814404) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1237127) (lf 3260747) (lf 1237127) (lf 1237127)) (node (lf 123708011454617) (lf 6641602571436743295004) (lf 123708011454617) (lf 123708011454617)) (node (lf 14295801989) (lf 9150539935839179931724) (lf 14295801989) (lf 14295801989)) (node (lf 15369789603) (lf 8781541968785162420236) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288473609) (lf 1008892084880637963) (lf 3288473609) (lf 3288473609)) (node (lf 102815948431523) (lf 8486313016404165951532) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 1103490769484300296) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177963) (lf 7969930271034297679894) (lf 16175177963) (lf 16175177963))) (node (node (lf 7822230220957683957892) (lf 981890277923356683) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686381) (lf 8412670159695316156468) (lf 16174686381) (lf 16174686381)) (node (lf 6107603027) (lf 1103489673596534846) (lf 6107603027) (lf 6107603027)) (node (lf 64877763379250) (lf 101166479114282) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 981886983952621714) (lf 8264916047727113371672) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738356211759) (lf 1053965465221333046) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272217) (lf 7453340364479616499720) (lf 15101272217) (lf 15101272217)) (lf 3326217)))) (node (node (node (node (lf 548869) (lf 3277079) (lf 548869) (lf 548869)) (node (lf 990879889489084556) (lf 1026904284635512856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197744817) (lf 8855392020763685584954) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832853149) (lf 6493929530858903093260) (lf 14832853149) (lf 14832853149))) (node (node (lf 80999653353768227677749252) (lf 3178857) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417379) (lf 1053928081825644572) (lf 1417379) (lf 1417379)) (node (lf 14564335815) (lf 9150593983432754987092) (lf 14564335815) (lf 14564335815)) (node (lf 65427989127239) (lf 828753600833699860) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5570207763) (lf 864790093561856052) (lf 5570207763) (lf 5570207763)) (node (lf 11611234445) (lf 8855392013067104190508) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 1103512760522489876) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 8781623041275036631066) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18143619751945) (lf 1026937272333533268) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824083) (lf 8634112153373526245428) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237781) (lf 16442523742) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121139288) (lf 7969849220534656024624) (lf 8121139288) (lf 8121139288)))) (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 12819112095) (lf 7822338305145354944536) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 8633995066380284166208) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 828753600296828940) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 918828892453707908) (lf 774702707851493400) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1368103) (lf 8043735265026314502172) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 8855473103149164445786) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129454243941) (lf 7305631311597431685142) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46731190542357) (lf 102258474139659) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 981883680853508148) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 134702523793446) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 7674737335355692335136) (lf 1974385) (lf 1974385))) (node (node (lf 119309428007061) (lf 1117015860944044043) (lf 119309428007061) (lf 119309428007061)) (node (lf 531454995955236886) (lf 1026926274868150326) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14497136790) (lf 7674521149379438624776) (lf 14497136790) (lf 14497136790)) (node (lf 2097390) (lf 1071965575314260038) (lf 2097390) (lf 2097390)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 123705863954589) (lf 8486511163792654336024) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940565910645915652) (lf 9150593972437638709312) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1153045214162190496) (lf 909828289194442764) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1433735) (lf 1080947482513244184) (lf 1433735) (lf 1433735)) (node (lf 1515697) (lf 8855464061865049227292) (lf 1515697) (lf 1515697)) (node (lf 1053962173398221003) (lf 9150666049822886068324) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407546245291) (lf 882806692101259286) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 117108525703317) (lf 136347495350283) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215908654132681342992) (lf 8633941016587685855284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206733) (lf 1103500667773452336) (lf 15101206733) (lf 15101206733)) (node (lf 1153054011731837136) (lf 936849888703545382) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 120407194837147) (lf 6641530511643681980440) (lf 120407194837147) (lf 120407194837147)) (node (lf 32438948806682) (lf 1035944469373550646) (lf 32438948806682) (lf 32438948806682)) (node (lf 1843417) (lf 7010510420318724866056) (lf 1843417) (lf 1843417)) (node (lf 3187075) (lf 8781560015069509140550) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3244369) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8265006124671624773784) (lf 810733698457960476) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8412670172895966150788) (lf 8486529206778466173004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 972854492306014220) (lf 15772442819) (lf 15772442819))) (node (node (lf 5436219409) (lf 1116978478555529244) (lf 5436219409) (lf 5436219409)) (node (lf 129205167055019) (lf 954857684640120876) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713566560397) (lf 134699301978120) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 6272613645666841002010) (lf 16175177957) (lf 16175177957))) (node (node (lf 30238650343447) (lf 1026926274868150283) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460881) (lf 9150539922645040398388) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 1103490773510832196) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 7453376411968333201450) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 810731499434704920) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 1053967664244621366) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909840411) (lf 5682263784414951669772) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)))) (node (node (node (node (lf 286731) (lf 3195163) (lf 286731) (lf 286731)) (node (lf 2214846491) (lf 1116976278525100056) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695649) (lf 8412724206189379584058) (lf 141300197695649) (lf 141300197695649)) (node (lf 14832804045) (lf 6272586616372495335436) (lf 14832804045) (lf 14832804045))) (node (node (lf 86321394720901) (lf 3162479) (lf 86321394720901) (lf 86321394720901)) (node (lf 15369347235) (lf 8412553052910864777244) (lf 15369347235) (lf 15369347235)) (node (lf 14027366537) (lf 9150611997831264501844) (lf 14027366537) (lf 14027366537)) (node (lf 4353927054535982596166) (lf 972878684514615316) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 12013707411) (lf 981883683873701940) (lf 12013707411) (lf 12013707411)) (node (lf 15906218125) (lf 8412724198492798189612) (lf 15906218125) (lf 15906218125)) (node (lf 7449747535) (lf 1103496267982045206) (lf 7449747535) (lf 7449747535)) (node (lf 16175194343) (lf 7453250305681208459296) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520954929301) (lf 1117009263874179083) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557179412) (lf 9150639001836842729524) (lf 3557179412) (lf 3557179412)) (node (lf 9003002018649834406036) (lf 6272523563778688778248) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140754200461496) (lf 8781541988576371720240) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 873787397950718084) (lf 3244331) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1318945) (lf 8855355973274968883224) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 8412670166292385923136) (lf 14161600707) (lf 14161600707)) (node (lf 53332622901280) (lf 7969741114352389636108) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 647185) (lf 864774700399067160) (lf 647185) (lf 647185)) (node (lf 10847144912192639614982) (lf 8634031075386093895708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813212455107) (lf 8486529217773582450784) (lf 113813212455107) (lf 113813212455107)) (node (lf 1621357445551800420) (lf 828753600967917590) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 46732801122309) (lf 116553870131211) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040468655) (lf 1053941275965177908) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 1103512761730449446) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 7969930276531855818784) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969714099905612644488) (lf 1080989263955099748) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416622745) (lf 1116998268757737526) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332377) (lf 6125039683181291503624) (lf 53332287332377) (lf 53332287332377)) (node (lf 1949886) (lf 118759604682840) (lf 1949886) (lf 1949886)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 88521223381137) (lf 8486529178191163850776) (lf 88521223381137) (lf 88521223381137)) (node (lf 15369543875) (lf 8855473088855513284672) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 7231979437793722482700) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695919) (lf 810733703893778460) (lf 1695919) (lf 1695919)) (node (lf 101166882275464) (lf 9150620974244193681436) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388921925) (lf 1103463281693196296) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 101165136936982) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 99516339626117) (lf 1026922976333217803) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124835161333661712) (lf 8265060178308352278580) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123709085556881) (lf 134703329247300) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153054011731607728) (lf 1071957877524906022) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 102815008776339) (lf 8264843990133075312664) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816351084699) (lf 1008926169741606966) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777817) (lf 7453277314084833198088) (lf 1777817) (lf 1777817)) (node (lf 3285391) (lf 8781623065464292442182) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188963496839159814) (lf 3178841) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1335331) (lf 8264952078723155656732) (lf 1335331) (lf 1335331)) (node (lf 1468229558381068294) (lf 9150621000632472748108) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 57181383442500) (lf 828744804740546580) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 14026940557) (lf 94561624227851) (lf 14026940557) (lf 14026940557)) (node (lf 1053944579064430763) (lf 1053936877918666796) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 130306155323589) (lf 1103478675124649996) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 6494019610548032061466) (lf 15906676909) (lf 15906676909))) (node (node (lf 87421443301523) (lf 1080969472745799744) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855301943827497320592) (lf 8634058110177997701172) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728659) (lf 1103492972668338246) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 7674755355251759988778) (lf 2040053) (lf 2040053))) (node (node (lf 15944663597068) (lf 8043591147639215128600) (lf 15944663597068) (lf 15944663597068)) (node (lf 12819325103) (lf 1080990361923141686) (lf 12819325103) (lf 12819325103)) (node (lf 50033282596890) (lf 6493920523659648335884) (lf 50033282596890) (lf 50033282596890)) (lf 3211535)))) (node (node (node (node (lf 548899) (lf 3178785) (lf 548899) (lf 548899)) (node (lf 2080595991) (lf 8855274908481676066840) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231119008) (lf 8486529196882861523002) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332690034767) (lf 693631315408535564) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 112711552868493) (lf 3162487) (lf 112711552868493) (lf 112711552868493)) (node (lf 1876141) (lf 8412580074508629049372) (lf 1876141) (lf 1876141)) (node (lf 972891882010476680) (lf 8855491114249139077204) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407143526567) (lf 7969930269934786052116) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161207443) (lf 1026919680147488820) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 8486529189186280128556) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1103473178908606496) (lf 6375989319) (lf 6375989319)) (node (lf 16040943847) (lf 882806692772347936) (lf 16040943847) (lf 16040943847))) (node (node (lf 88520954929289) (lf 1026943869403299936) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973740181) (lf 1008908577555300406) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564352199) (lf 5903624711100845686792) (lf 14564352199) (lf 14564352199)) (node (lf 2105589) (lf 8781623053369664536624) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293661) (lf 8412670144302153367576) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 9150539929242110165056) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 7305676342096147333132) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 647199) (lf 981868290710913048) (lf 647199) (lf 647199)) (node (lf 15503581351) (lf 8634058096983858167836) (lf 15503581351) (lf 15503581351)) (node (lf 129206375243971) (lf 8855473106447699329120) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 7305676347593705472022) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657363) (lf 125353386082358) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 8412553066105004310580) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078771728) (lf 1103500667370799146) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129386946608) (lf 828759099599880230) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1269787) (lf 1080990363466727526) (lf 1269787) (lf 1269787)) (node (lf 136902151184537) (lf 1026932871938015286) (lf 136902151184537) (lf 136902151184537)) (node (lf 1549291054346960920) (lf 7231844327605877866504) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 2105537) (lf 7969903271426765963326) (lf 2105537) (lf 2105537)))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 123705863938193) (lf 9150620972045170425880) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295867589) (lf 9150666030031676768320) (lf 14295867589) (lf 14295867589)) (node (lf 106993846205060452603936802) (lf 7453376395475658784780) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 2214731789) (lf 954848891969896476) (lf 2214731789) (lf 2214731789)) (node (lf 90068884478223274941366282) (lf 810742494550982700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43985633099844) (lf 1103478674856214536) (lf 43985633099844) (lf 43985633099844)) (node (lf 1071986469458690218) (lf 8781541974282720559126) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 6641530511650192507012) (lf 918839882200645643) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686383) (lf 8855355988668131672116) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 134704671424600) (lf 16174948497) (lf 16174948497)) (node (lf 974899) (lf 7969786166841337839658) (lf 974899) (lf 974899))) (node (node (lf 837756402579759250) (lf 9150287705672744402968) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 102816283967642) (lf 1080983764853276726) (lf 102816283967642) (lf 102816283967642)) (node (lf 16711885013) (lf 936849886690279432) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 972888576495386698) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187977) (lf 3342681) (lf 1187977) (lf 1187977)) (node (lf 1400995) (lf 8855247889082935050268) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 8412697198885266473044) (lf 1630403) (lf 1630403)) (node (lf 15906676963) (lf 6125039689778361270292) (lf 15906676963) (lf 15906676963))) (node (node (lf 11879587985) (lf 1008900880973791243) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131661) (lf 9150422824656682041388) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 1103500665357533196) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929895) (lf 765696605356900378) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 711652314142883974) (lf 1026932871938015243) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187619) (lf 8486511179185817124916) (lf 3557187619) (lf 3557187619)) (node (lf 48933972369429) (lf 1103512763877933126) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 7969930282029413957674) (lf 8121147495) (lf 8121147495))) (node (node (lf 86322065875085) (lf 8633886957998994522136) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 1117024657037197366) (lf 35738356162593) (lf 35738356162593)) (node (lf 120960977617098) (lf 7305577262904345001996) (lf 120960977617098) (lf 120960977617098)) (lf 3326223))))) (node (node (node (node (node (lf 90117) (lf 3162391) (lf 90117) (lf 90117)) (node (lf 121506572181645) (lf 954846689523843096) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 8412670162993851039802) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305051) (lf 666609717644263436) (lf 15101305051) (lf 15101305051))) (node (node (lf 614411) (lf 3318163) (lf 614411) (lf 614411)) (node (lf 15235080355) (lf 1008892084880850972) (lf 15235080355) (lf 15235080355)) (node (lf 14027382981) (lf 8486511196778003169364) (lf 14027382981) (lf 14027382981)) (node (lf 57731273482311) (lf 7969714097152671875092) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1543675923) (lf 98965106638900) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 8412670155297269645356) (lf 11879686315) (lf 11879686315)) (node (lf 8707854109071898132620) (lf 1103496267847827476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666798638) (lf 909811793433018394) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 18143619768329) (lf 981901273039798283) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 8634103146174271488052) (lf 12148170915) (lf 12148170915)) (node (lf 46734747664404) (lf 134704670687320) (lf 46734747664404) (lf 46734747664404)) (node (lf 66528440295513) (lf 101166881767472) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 6375858207) (lf 8486367048604578218008) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 9150639005135377612858) (lf 5033730115) (lf 5033730115)) (node (lf 1576312102422429726) (lf 7969714092754625363980) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 918820095555379332) (lf 136348502523915) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15369347205) (lf 8265060165114212745244) (lf 15369347205) (lf 15369347205)) (node (lf 1663051) (lf 8486529214475047567450) (lf 1663051) (lf 1663051)) (node (lf 127008761233574) (lf 6125039690877872898070) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 46730922074131) (lf 1116991671687872519) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 864790088797044788) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 134700912590880) (lf 16040730831) (lf 16040730831)) (node (lf 16040911055) (lf 7231979448788838760480) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520954912905) (lf 1080987064931844192) (lf 88520954912905) (lf 88520954912905)) (node (lf 279253416822489110) (lf 918839882200645686) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 118761350283414) (lf 5903633718300100444168) (lf 118761350283414) (lf 118761350283414)) (node (lf 1941725) (lf 936856486981271620) (lf 1941725) (lf 1941725)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 87046201075363972919787536) (lf 8855419023669752184856) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042021381) (lf 8412724209487914467392) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013430876934635680) (lf 7969786150348663422988) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1433745) (lf 1026904284635267083) (lf 1433745) (lf 1433745)) (node (lf 12416589991) (lf 9150593952646429409308) (lf 12416589991) (lf 12416589991)) (node (lf 129207314768067) (lf 8634112179761805312100) (lf 129207314768067) (lf 129207314768067)) (node (lf 60480320782378) (lf 7453277321781414592534) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 117110136283283) (lf 131950455947318) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446959) (lf 8265006135112823734324) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206735) (lf 1103490772168654896) (lf 15101206735) (lf 15101206735)) (node (lf 132507191877809) (lf 882806693175001126) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85232590957989897410068490) (lf 1117021359509012586) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820293674) (lf 981901273039798326) (lf 34088820293674) (lf 34088820293674)) (node (lf 1777877) (lf 720650714149552136) (lf 1777877) (lf 1777877)) (node (lf 17248952513) (lf 7674755370644922777670) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (node (lf 123708011454609) (lf 7822194192156302082076) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543813) (lf 9150566957436944203852) (lf 15369543813) (lf 15369543813)) (node (lf 15772475619) (lf 7969903243938975268876) (lf 15772475619) (lf 15772475619))) (node (node (lf 5435957257) (lf 1026906486007955484) (lf 5435957257) (lf 5435957257)) (node (lf 129204227498147) (lf 8633886968994110799916) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301387) (lf 1103492968507588616) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726117) (lf 936831192845123606) (lf 15906726117) (lf 15906726117))) (node (node (lf 7822230220957885309060) (lf 1008911878707740736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766673) (lf 8486457135990288580660) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586579) (lf 1103490773108179006) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 7305766430581369323562) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 8412490000317058220056) (lf 1286173) (lf 1286173)) (node (lf 11732417495893935505438) (lf 1080987063388209206) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136904298930329) (lf 855758702299824136) (lf 136904298930329) (lf 136904298930329)) (lf 3178765)))) (node (node (node (node (lf 155655) (lf 3293463) (lf 155655) (lf 155655)) (node (lf 990878240020267148) (lf 1035911484024471576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744801) (lf 9150539925943575281722) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305045) (lf 7305586270103599759372) (lf 15101305045) (lf 15101305045))) (node (node (lf 81000833945388945089052676) (lf 3228009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482915) (lf 1080949679992520732) (lf 1482915) (lf 1482915)) (node (lf 14027382921) (lf 8486529211176512684116) (lf 14027382921) (lf 14027382921)) (node (lf 57731273252903) (lf 7969759133148945661972) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 864790088797028363) (lf 1812127763) (lf 1812127763)) (node (lf 130303739125901) (lf 9150539918246993887276) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 1103478675795738646) (lf 5436465227) (lf 5436465227)) (node (lf 16175194347) (lf 828753601639006240) (lf 16175194347) (lf 16175194347))) (node (node (lf 48930482233365) (lf 1035944469373550603) (lf 48930482233365) (lf 48930482233365)) (node (lf 837768498751226002) (lf 8855473082258443518004) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307415701) (lf 134706147213416) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121024600) (lf 7453376415266868084784) (lf 8121024600) (lf 8121024600)))) (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 10671579287) (lf 8265060162915189489688) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 8855355995265201438784) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 7010510422517748121612) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 139275) (lf 810731504870522904) (lf 139275) (lf 139275)) (node (lf 56628540203047) (lf 8265096193911231774748) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 9150621008329054142554) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 7674566193072293806102) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46730922074117) (lf 105557411676171) (lf 46730922074117) (lf 46730922074117)) (node (lf 11879702699) (lf 1008905279020384308) (lf 11879702699) (lf 11879702699)) (node (lf 1071971074416656582) (lf 1103490771497566246) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856913489) (lf 8781541979780278698016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307817394313) (lf 1035953267681312868) (lf 119307817394313) (lf 119307817394313)) (node (lf 531458844581478422) (lf 1035933474257109046) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 14094483606) (lf 7969669054559328321544) (lf 14094483606) (lf 14094483606)) (node (lf 17181819070) (lf 936859785516154954) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 1155205) (lf 3260741) (lf 1155205) (lf 1155205)) (node (lf 106113677910169) (lf 8634085116382599184408) (lf 106113677910169) (lf 106113677910169)) (node (lf 11953940565911115702276) (lf 8486529200181396406336) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9445746396616225063072) (lf 936849886958714892) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1695879) (lf 1116976279532273688) (lf 1695879) (lf 1695879)) (node (lf 1450121) (lf 9150611967044938924060) (lf 1450121) (lf 1450121)) (node (lf 1053962173263995074) (lf 9150639029324633423974) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 130307900334251) (lf 891813891356016662) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 99516071190661) (lf 918836583665713163) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124826914795126800) (lf 8855301945472603127860) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948557) (lf 134701986332720) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731837104) (lf 972878685722574886) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 102814874558611) (lf 702645108377616408) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 1053958868151468086) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950553) (lf 828755799051681800) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 7969930297422576746566) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9739988966106397196292) (lf 3260753) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8265006124671624773776) (lf 7527082315773431414812) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 8855464088253328293964) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 8781623033578455236620) (lf 15772442787) (lf 15772442787))) (node (node (lf 9731940489) (lf 1116978477548142603) (lf 9731940489) (lf 9731940489)) (node (lf 129205167022243) (lf 1008900880973873196) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793849485) (lf 134699302060040) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 7453205266386399789082) (lf 16175177933) (lf 16175177933))) (node (node (lf 84022336846697872777953286) (lf 1035933476472012864) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174817457) (lf 8265123228703135580212) (lf 16174817457) (lf 16174817457)) (node (lf 14295916691) (lf 1103496271069052996) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 7674737340853250474026) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 7084360455804573614104) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575611) (lf 1080989262411497526) (lf 12953575611) (lf 12953575611)) (node (lf 51683154083914) (lf 5903624713299868942348) (lf 51683154083914) (lf 51683154083914)) (lf 3293453)))) (node (node (node (node (lf 548875) (lf 3244315) (lf 548875) (lf 548875)) (node (lf 2214846487) (lf 7822257240352062128152) (lf 2214846487) (lf 2214846487)) (node (lf 141300197630113) (lf 8486511182484352008250) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832803997) (lf 7231817308207136849932) (lf 14832803997) (lf 14832803997))) (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (node (lf 15369412771) (lf 8633913981795782049820) (lf 15369412771) (lf 15369412771)) (node (lf 14564237449) (lf 8634112170965712289876) (lf 14564237449) (lf 14564237449)) (node (lf 4058752127208773959718) (lf 7453376399873705295892) (lf 4058752127208773959718) (lf 4058752127208773959718))) (node (node (lf 14161191059) (lf 981883680853491723) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693907596) (lf 8634085127377715462188) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 134700241584150) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 7969759139746015428640) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84122774184073) (lf 1008926169741606923) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557179412) (lf 9150666023434607001652) (lf 3557179412) (lf 3557179412)) (node (lf 9002984002601856041108) (lf 6493884492663606050824) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153058410180837560) (lf 7969903263730184568880) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 53330676293663) (lf 9150503878454858579992) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 8486457142587358347328) (lf 15235342531) (lf 15235342531)) (node (lf 53332622835744) (lf 747674510937079820) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 385035) (lf 918817895927611416) (lf 385035) (lf 385035)) (node (lf 10847144912193109417990) (lf 8855392004271011168284) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 8634103170363527299168) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598311524) (lf 7674593214670058078230) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 83417800140907063963435012) (lf 123154362794038) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 1080962874132054068) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192721) (lf 1103478677137915946) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129789796432) (lf 972865487422292000) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 7969822186296669536392) (lf 1080989262411497483) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711622837) (lf 954875276826345526) (lf 16711622837) (lf 16711622837)) (node (lf 66526426865689) (lf 6493974564656153624584) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105593) (lf 1071975470918910040) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 106113677893785) (lf 8855464059666025971736) (lf 106113677893785) (lf 106113677893785)) (node (lf 117111747289283) (lf 9150620994035402981440) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806307) (lf 7305766414088694906892) (lf 6778806307) (lf 6778806307))) (node (node (lf 927837191354318982) (lf 810733698323546123) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 8855491083462813499420) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1103469878763061256) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 7453376400973216923670) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117108525670533) (lf 1035930175722176523) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702701) (lf 8412634130898297126964) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 134703463465030) (lf 132505178579089) (lf 132505178579089)) (node (lf 1153054011597390000) (lf 7231979452087373643814) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120407194820755) (lf 8412417942723020161048) (lf 120407194820755) (lf 120407194820755)) (node (lf 104466155454634) (lf 1026940568519524406) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711884953) (lf 855785093397463048) (lf 16711884953) (lf 16711884953)) (node (lf 3318163) (lf 1071965570348073030) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778629) (lf 3211609) (lf 10268778629) (lf 10268778629)) (node (lf 2886000675) (lf 8412526031313100505116) (lf 2886000675) (lf 2886000675)) (node (lf 1468229558850871302) (lf 9150639015030982262860) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 6980149346) (lf 7674521155976508391444) (lf 6980149346) (lf 6980149346))) (node (node (lf 10805715081) (lf 837764092583575563) (lf 10805715081) (lf 10805715081)) (node (lf 1053944578930204834) (lf 1080958476085542956) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724033677) (lf 134702523580428) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 7453250302382673575962) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268893331) (lf 1080969471201902603) (lf 10268893331) (lf 10268893331)) (node (lf 1466419) (lf 8855419039062914973748) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1103496271203270726) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 7969903260431649685546) (lf 2007269) (lf 2007269))) (node (node (lf 17594132365324) (lf 8264952076524132401176) (lf 17594132365324) (lf 17594132365324)) (node (lf 12819325087) (lf 1117019159478976566) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439179) (lf 828743704692031500) (lf 121510733439179) (lf 121510733439179)) (lf 3244303)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228112411) (lf 9150422813661565763608) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231053472) (lf 8855464078357723643962) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332690034719) (lf 6125039685380314759180) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482885) (lf 8486367050803601473564) (lf 1482885) (lf 1482885)) (node (lf 114362498449544) (lf 9150639019429028773972) (lf 114362498449544) (lf 114362498449544)) (node (lf 127008828350631) (lf 972858890352525332) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013756563) (lf 1026919677798285323) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 9150611975841031946284) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1103478676466827296) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 891813892027105312) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 101715631349911) (lf 1026943867054456843) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170901) (lf 1026922976333217846) (lf 12148170901) (lf 12148170901)) (node (lf 14564352151) (lf 828743704423596040) (lf 14564352151) (lf 14564352151)) (node (lf 2105581) (lf 882809992917844030) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1409392645) (lf 1409392645)) (node (lf 53330676293657) (lf 8486457120597125791768) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 8486484164185122619456) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 7453250294686092181516) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 647215) (lf 981868287690473483) (lf 647215) (lf 647215)) (node (lf 1035923583015338118) (lf 8412724189696705167388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 9150621011627589025888) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076801099) (lf 7674611229068567592982) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 99516071190675) (lf 125351036895243) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 8633913994989921583156) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078755344) (lf 134701583761450) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507192107217) (lf 7231916401692590342182) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 50029859676187) (lf 1080990361923141643) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 1035940071326974006) (lf 16711622809) (lf 16711622809)) (node (lf 1549304248486494232) (lf 7305631303900850290696) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 17249018097) (lf 7969930293024530235454) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 319495) (lf 3162443) (lf 319495) (lf 319495)) (node (lf 123708011454621) (lf 8855491081263790243864) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369609413) (lf 8265096220299510841420) (lf 15369609413) (lf 15369609413)) (node (lf 15504023779) (lf 7674737324360576057356) (lf 15504023779) (lf 15504023779))) (node (node (lf 3288473613) (lf 954848888546885643) (lf 3288473613) (lf 3288473613)) (node (lf 90068884532267569981440010) (lf 7822230229749414133804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 43985633099788) (lf 134702523547656) (lf 43985633099788) (lf 43985633099788)) (node (lf 1071986469458493610) (lf 7674755344256643710998) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7822122132367603810436) (lf 954868683179196480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607919) (lf 9150503893848021368884) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353681) (lf 16443179102) (lf 132506252353681) (lf 132506252353681)) (node (lf 811091) (lf 855785095679164458) (lf 811091) (lf 811091))) (node (node (lf 981871590655615122) (lf 6641602569237720039448) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564735) (lf 1117012562409111606) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 972878683709308936) (lf 14564368537) (lf 14564368537)) (node (lf 3227913) (lf 8781623067663315697738) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253513) (lf 3162463) (lf 1253513) (lf 1253513)) (node (lf 1466531) (lf 9150395794262824747036) (lf 1466531) (lf 1466531)) (node (lf 15503777987) (lf 8634058127770183745620) (lf 15503777987) (lf 15503777987)) (node (lf 15369789637) (lf 828750302298767380) (lf 15369789637) (lf 15369789637))) (node (node (lf 14027071633) (lf 1026915279751708683) (lf 14027071633) (lf 14027071633)) (node (lf 3221594154) (lf 9150449846254446313516) (lf 3221594154) (lf 3221594154)) (node (lf 130305886822541) (lf 134699570495500) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856897071) (lf 909828290133966874) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1253401) (lf 1035940071326973963) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 8634085131775761973300) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 1103500669518282826) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 972870984980430890) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572230797) (lf 8855247886883911794712) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362584112) (lf 8412580091001303466042) (lf 4362584112) (lf 4362584112)) (node (lf 120960977617050) (lf 7453151215494289850380) (lf 120960977617050) (lf 120960977617050)) (lf 3178773))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 155653) (lf 155653)) (node (lf 720662262378037388) (lf 981868287690719256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 8486457139288823463994) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853205) (lf 8781316788803793485836) (lf 14832853205) (lf 14832853205))) (node (node (lf 1155085) (lf 3342687) (lf 1155085) (lf 1155085)) (node (lf 12013887651) (lf 1026906483658768412) (lf 12013887651) (lf 12013887651)) (node (lf 14564253893) (lf 8634085149367948017748) (lf 14564253893) (lf 14564253893)) (node (lf 61029942616135) (lf 720657310548230164) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812111379) (lf 98959670804491) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292621) (lf 8486457131592242069548) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1103500665894404116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143398363182) (lf 909811794104107034) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 48930482233367) (lf 1008922871206674439) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170899) (lf 8855464075059188760628) (lf 12148170899) (lf 12148170899)) (node (lf 48384216432660) (lf 134704670769240) (lf 48384216432660) (lf 48384216432660)) (node (lf 66528373178456) (lf 7231979457584931782704) (lf 66528373178456) (lf 66528373178456)))) (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 10805829787) (lf 8855301930079440338968) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 9150666026733141884986) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 6272640659568023879692) (lf 1843297) (lf 1843297))) (node (node (lf 918828891648401540) (lf 702645113813434392) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15369412741) (lf 8633995046589074866204) (lf 15369412741) (lf 15369412741)) (node (lf 58829979623499) (lf 8855464095949909688410) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857387475110) (lf 6493974572352735019030) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 46732801122323) (lf 1116991672695062580) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 918833285130797108) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 134700912672800) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 7453340377673756033056) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715631349909) (lf 1080987063388209163) (lf 101715631349909) (lf 101715631349909)) (node (lf 531458844581576742) (lf 954868679756480566) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14497235094) (lf 6493929528659879837704) (lf 14497235094) (lf 14497235094)) (node (lf 140753864851676) (lf 909835988728627270) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (node (lf 88521357631641) (lf 9150566928849641881624) (lf 88521357631641) (lf 88521357631641)) (node (lf 11953868503918561476612) (lf 8486511185782886891584) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1153045214430691488) (lf 882806691430170636) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 1695889) (lf 1035911484024225803) (lf 1695889) (lf 1695889)) (node (lf 11879637129) (lf 8486529180390187106332) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300482) (lf 9150621013826612281444) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 58830449360938) (lf 7969786155846221561878) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 86321931657349) (lf 131948911968267) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416605713) (lf 8412580087702768582708) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174948559) (lf 1103492971191943216) (lf 16174948559) (lf 16174948559)) (node (lf 132507057660081) (lf 891813892429758502) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87421711769747) (lf 1117024658043895920) (lf 87421711769747) (lf 87421711769747)) (node (lf 34088820293658) (lf 1008922871206674486) (lf 34088820293658) (lf 34088820293658)) (node (lf 16711885013) (lf 6494001586253917896712) (lf 16711885013) (lf 16711885013)) (node (lf 17248821441) (lf 7969903275824812474438) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1630343) (lf 3178833) (lf 1630343) (lf 1630343)) (node (lf 7084274890716363292816) (lf 8412490002516081475612) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125908377247941) (lf 8412724216084984234060) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 909804097522712588) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288604689) (lf 1035913683047514123) (lf 3288604689) (lf 3288604689)) (node (lf 129205167038635) (lf 8855247897879028072492) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323595) (lf 1103496267042521096) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 8781587010278994346006) (lf 15906726093) (lf 15906726093))) (node (node (lf 1237015) (lf 1008911876090232843) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 8634031088580233429044) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 134702925856830) (lf 1745107) (lf 1745107)) (node (lf 2007251) (lf 7969849217236121141290) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 8855211858086892765208) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732412989545260630046) (lf 1117015860944044086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16711884953) (lf 972852293282758664) (lf 16711884953) (lf 16711884953)) (lf 3195149)))) (node (node (node (node (lf 548871) (lf 3326231) (lf 548871) (lf 548871)) (node (lf 990879889489035404) (lf 1053925882802389016) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115288670369) (lf 8634058113476532584506) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305037) (lf 7969669056758351577100) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1876131) (lf 1116978477548355612) (lf 1876131) (lf 1876131)) (node (lf 14564253833) (lf 8634103163766457532500) (lf 14564253833) (lf 14564253833)) (node (lf 65428391780423) (lf 7969786154746709934100) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 10134659219) (lf 954862086109429812) (lf 10134659219) (lf 10134659219)) (node (lf 11879686285) (lf 8265123224305089069100) (lf 11879686285) (lf 11879686285)) (node (lf 5436465223) (lf 134702523662358) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090831) (lf 7305658338692754096160) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 48929945329673) (lf 1053958870097805396) (lf 48929945329673) (lf 48929945329673)) (node (lf 1482805) (lf 9150620987438333214772) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 5460866824533992112136) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956054201) (lf 7674737344151785357360) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 12819095707) (lf 8412634115505134338072) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 9150503900445091135552) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 7305658327697637818380) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 253969) (lf 83571943850008) (lf 253969) (lf 253969)) (node (lf 10846928735012479320070) (lf 8412670146501176623132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 9150639022727563657306) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 7969714098252183502870) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801155093) (lf 112159246352438) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 1026919677798301748) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1103496269055787046) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 7969903254934091546656) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119309428072601) (lf 1035953265466703883) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953526453) (lf 1053947873035026486) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 675614717875765256) (lf 1777753) (lf 1777753)) (node (lf 2097342) (lf 972888582535184458) (lf 2097342) (lf 2097342)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 123705863954585) (lf 8855446045267516456984) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758931139) (lf 8855464081656258527296) (lf 13758931139) (lf 13758931139)) (node (lf 1859683) (lf 972878683977744396) (lf 1859683) (lf 1859683))) (node (node (lf 1433759) (lf 1116976278524854283) (lf 1433759) (lf 1433759)) (node (lf 1515657) (lf 8634112140179386712092) (lf 1515657) (lf 1515657)) (node (lf 1053962173398212802) (lf 9150666053121420951658) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 130307900137643) (lf 936849887629803542) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 117108257235077) (lf 954865381221548043) (lf 117108257235077) (lf 117108257235077)) (node (lf 91882494649641645491191824) (lf 9150449850652492824628) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14027432081) (lf 134701986414640) (lf 14027432081) (lf 14027432081)) (node (lf 1085498367919390896) (lf 101166210596902) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120407060603027) (lf 7822122132363240767512) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276699) (lf 1080980466318344246) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272217) (lf 7010555456314998652936) (lf 15101272217) (lf 15101272217)) (node (lf 3219847) (lf 936857580453101638) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188959098322862084) (lf 3293521) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8265006124671624741008) (lf 7822230220953321111580) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1468216364241534982) (lf 9150611993433217990732) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 8634112179769926238370) (lf 1071933684510949388) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10805715085) (lf 810742499986800684) (lf 10805715085) (lf 10805715085)) (node (lf 837765199746654370) (lf 1026915279751790636) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 130305886871693) (lf 1103512759717183496) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177901) (lf 828753601236353050) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256524826167014998022) (lf 1035933474257109003) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174686353) (lf 8412697181293080428596) (lf 16174686353) (lf 16174686353)) (node (lf 1794259) (lf 134703328510020) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 7969885246033140170794) (lf 1728691) (lf 1728691))) (node (node (lf 17594132414484) (lf 7527082313574408159256) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953575599) (lf 1117018059967332406) (lf 12953575599) (lf 12953575599)) (node (lf 51683154083866) (lf 6124985642184786214924) (lf 51683154083866) (lf 51683154083866)) (lf 3326221)))) (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 4228128799) (lf 8264979098121896673304) (lf 4228128799) (lf 4228128799)) (node (lf 869299194036617376) (lf 8634085135074296856634) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832738461) (lf 7453178237092054122508) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482925) (lf 8855274910680699322396) (lf 1482925) (lf 1482925)) (node (lf 14564335753) (lf 8855473099850629562452) (lf 14564335753) (lf 14564335753)) (node (lf 4353927054535982366758) (lf 8781541973183208931348) (lf 4353927054535982366758) (lf 4353927054535982366758))) (node (node (lf 10403111059) (lf 1008905281637974068) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 8855446056262632734764) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1103478676064174106) (lf 6375989323) (lf 6375989323)) (node (lf 16175194319) (lf 7969786161343779700768) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715094462613) (lf 1035947767908483083) (lf 101715094462613) (lf 101715094462613)) (node (lf 434196) (lf 954865381221548086) (lf 434196) (lf 434196)) (node (lf 9003002017000365523092) (lf 7010393326728413020168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905573990584) (lf 7969930285327948841008) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 35736342732825) (lf 8043735262827291246616) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 8634031095177303195712) (lf 14161633475) (lf 14161633475)) (node (lf 53332220182560) (lf 8781397853597086302220) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 647179) (lf 954846692946640920) (lf 647179) (lf 647179)) (node (lf 88859811120685952352403462) (lf 9150539909450900865052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 8855464099248444571744) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361844068098150) (lf 7969741119849947774998) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 83418980732527781374738436) (lf 123151745204235) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 1116991671687888948) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 134702523826218) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129789796400) (lf 8781623044573571514400) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 7969822190145161576584) (lf 1117018060974129252) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526425) (lf 981896874993221686) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769369) (lf 828750301493461000) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105585) (lf 7453376422963449479230) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 123705863938201) (lf 9150611964845915668504) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907840311491) (lf 8855491103254022799424) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 7969849200743446724620) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187857) (lf 85765531074571) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 9150638988642703196188) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1103473177297993736) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 7674737329858134196246) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117110136348821) (lf 1080966172666970123) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849709) (lf 8486421107193269551156) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 134703731900490) (lf 16175079633) (lf 16175079633)) (node (lf 974947) (lf 7453340380972290916390) (lf 974947) (lf 974947))) (node (node (lf 120409073901723) (lf 8486204919017992585240) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155454618) (lf 1035947767908483126) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272277) (lf 882806691161735176) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 7969930299621600002122) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 3227993) (lf 1122437) (lf 1122437)) (node (lf 441380254091886627) (lf 8486313007608072929308) (lf 441380254091886627) (lf 441380254091886627)) (node (lf 12027736546106338197510) (lf 9150666036628746534988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778798148) (lf 7969669061156398088212) (lf 6778798148) (lf 6778798148))) (node (node (lf 11879456905) (lf 918828887084204043) (lf 11879456905) (lf 11879456905)) (node (lf 1053944579064422562) (lf 1116987273641377836) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510062301325) (lf 1103490769752735756) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855504637150434525356) (lf 7674611231267590848538) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671562903) (lf 1116998269764829248) (lf 10671562903) (lf 10671562903)) (node (lf 3691421747) (lf 9150566944242804670516) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 134703462727750) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 909820589526040618) (lf 2007253) (lf 2007253))) (node (node (lf 88521223397525) (lf 8412526029114077249560) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299262110) (lf 1080992560946430006) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 121510733373595) (lf 7010429357724455305228) (lf 121510733373595) (lf 121510733373595)) (lf 3260687)))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 1106053) (lf 1106053)) (node (lf 6375596059) (lf 7822284261949826400280) (lf 6375596059) (lf 6375596059)) (node (lf 1153027619828400288) (lf 9150611983537613340730) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12913153249393756454942) (lf 6493974566855176880140) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (node (lf 1876149) (lf 8855301932278463594524) (lf 1876149) (lf 1876149)) (node (lf 118760544960648) (lf 9150666041026793046100) (lf 118760544960648) (lf 118760544960648)) (node (lf 131407143297191) (lf 8781623037976501747732) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 1035926877187244043) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 9150620983040286703660) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 134702523744288) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 909828290536620064) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 119307817394327) (lf 1035951068658057312) (lf 119307817394327) (lf 119307817394327)) (node (lf 12416622741) (lf 1035930175722176566) (lf 12416622741) (lf 12416622741)) (node (lf 14564253847) (lf 7674512142180183867400) (lf 14564253847) (lf 14564253847)) (node (lf 2105565) (lf 891817192172601406) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 4630618117) (lf 4630618117)) (node (lf 87045020344130017658339344) (lf 8634031073187070640152) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412128323) (lf 8634058116775067467840) (lf 46734412128323) (lf 46734412128323)) (node (lf 141302345441441) (lf 7969759128750899150860) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 81605370723245044590002182) (lf 1008889888475185176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450151) (lf 8486511165991677591580) (lf 1450151) (lf 1450151)) (node (lf 120410416439491) (lf 8855491120846208843872) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 7969759134248457289750) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108257235091) (lf 126452897726518) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 8855274923874838855732) (lf 16040583343) (lf 16040583343)) (node (lf 14027448525) (lf 134702523875376) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107185) (lf 7453277330577507614758) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738724379) (lf 1117019160485757030) (lf 50031738724379) (lf 50031738724379)) (node (lf 1116998273120764056) (lf 1053954470104891446) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1549304248956297240) (lf 7453205256490795139080) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 17249018081) (lf 972881980096708670) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 581639) (lf 3195211) (lf 581639) (lf 581639)) (node (lf 106113677861009) (lf 9150638986443679940632) (lf 106113677861009) (lf 106113677861009)) (node (lf 13758931077) (lf 8412670172889455689804) (lf 13758931077) (lf 13758931077)) (node (lf 15772459235) (lf 7969885229540465754124) (lf 15772459235) (lf 15772459235))) (node (node (lf 5435957261) (lf 981870486713761803) (lf 5435957261) (lf 5435957261)) (node (lf 102816082665643) (lf 8264952087519248678956) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336164282380) (lf 1103486371437723656) (lf 42336164282380) (lf 42336164282380)) (node (lf 1062978719843958954) (lf 7969903249436533407766) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7822230220957885309074) (lf 954868679756480523) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460909) (lf 8043735278220454035508) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609906966672) (lf 16443179112) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811059) (lf 891813892698193962) (lf 811059) (lf 811059))) (node (node (lf 981886983952629915) (lf 774702702415675416) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738356244535) (lf 1026943867054456886) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762026649) (lf 101164197412872) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260681) (lf 8781623070961850581072) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106507) (lf 3211615) (lf 106507) (lf 106507)) (node (lf 1859747) (lf 864776894657511452) (lf 1859747) (lf 1859747)) (node (lf 1695943) (lf 8855419056655101018196) (lf 1695943) (lf 1695943)) (node (lf 15906676933) (lf 7010483405318030360596) (lf 15906676933) (lf 15906676933))) (node (node (lf 14027202705) (lf 1053936877918584843) (lf 14027202705) (lf 14027202705)) (node (lf 26391299309580) (lf 8265060173910305767468) (lf 26391299309580) (lf 26391299309580)) (node (lf 8707854109071898132676) (lf 1103478675661520916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61030076833839) (lf 7453376403172240179226) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 18143619768341) (lf 1053954470104891403) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405347) (lf 8855446060660679245876) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 134703731245130) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 8781623050071129653290) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223348365) (lf 9150395792063801491480) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362584096) (lf 9150449853951027707962) (lf 4362584096) (lf 4362584096)) (node (lf 120960977551514) (lf 7674512144379207122956) (lf 120960977551514) (lf 120960977551514)) (lf 3195157))))) (node (node (node (node (node (lf 286725) (lf 3227927) (lf 286725) (lf 286725)) (node (lf 990879889489084564) (lf 1008889885857595416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691323553) (lf 8634031091878768312378) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853197) (lf 5903633720499123699724) (lf 14832853197) (lf 14832853197))) (node (node (lf 42334217805837) (lf 3162467) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235113123) (lf 1035913683047727132) (lf 15235113123) (lf 15235113123)) (node (lf 13356277897) (lf 8855446078252865290324) (lf 13356277897) (lf 13356277897)) (node (lf 61029942616103) (lf 720657311219318804) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3422724115) (lf 837768490630152203) (lf 3422724115) (lf 3422724115)) (node (lf 130304007577771) (lf 8634031084182186917932) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 134700107366420) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503516619794991923246) (lf 7969930273233320935450) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 48929945346057) (lf 1008922873824018516) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550824099) (lf 9150611980239078457396) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 1103512765085892696) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121139304) (lf 7453340386469849055280) (lf 8121139304) (lf 8121139304)))) (node (node (node (lf 1335431) (lf 3260711) (lf 1335431) (lf 1335431)) (node (lf 10805829783) (lf 9150449835259330035736) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 8486421113790339317824) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 6494001588452941152268) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 918828892453732493) (lf 702645106632753163) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1026919682631024772) (lf 9150503880653881835548) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 58829979639883) (lf 9150612001129799385178) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071983720075411622) (lf 828750302432985110) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 29139004497941) (lf 1116991671687872523) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 954862082686631988) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1103478676869480486) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 7453376406470775062560) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 119307817394325) (lf 1117015861950873696) (lf 119307817394325) (lf 119307817394325)) (node (lf 531458844581576726) (lf 1008911876090232886) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 118761350283414) (lf 828744803935240200) (lf 118761350283414) (lf 118761350283414)) (node (lf 17248936127) (lf 936857586492899398) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 106113677910173) (lf 8412724187497681911832) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953940561512599404548) (lf 8855446067257749012544) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214430625952) (lf 891813890684928012) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1302663) (lf 1053925884748972056) (lf 1302663) (lf 1302663)) (node (lf 12416508041) (lf 8634103132980131954716) (lf 12416508041) (lf 12416508041)) (node (lf 1053955576194228418) (lf 9150639028225121796196) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407546245323) (lf 855785094336987158) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 99516339658901) (lf 136348502523958) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 8486367063997741006900) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 1103496269726875696) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419117745) (lf 909828290939273254) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 102815008792731) (lf 6346382606463792283672) (lf 102815008792731) (lf 102815008792731)) (node (lf 34088820228122) (lf 1026937269984591926) (lf 34088820228122) (lf 34088820228122)) (node (lf 14564368537) (lf 828753600028393480) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 909835982688829510) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 8264866511433774596240) (lf 9150359765465805717532) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125907840311429) (lf 9150593979034708475980) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 7969930265536739541004) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436088337) (lf 1053928083772227612) (lf 5436088337) (lf 5436088337)) (node (lf 129204361715875) (lf 9150395803058917769260) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724082829) (lf 1103500665089097736) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 8781623039076013375510) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238247673875) (lf 1026926277217255488) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030833297) (lf 8855392017465150701620) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 134702925938750) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 7969876238833885413418) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 9150359763266782461976) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 1035953265466703926) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794139) (lf 5534689831825006821388) (lf 1794139) (lf 1794139)) (lf 3244301)))) (node (node (node (node (lf 155659) (lf 3162395) (lf 155659) (lf 155659)) (node (lf 1302559) (lf 1080947480969265176) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 9150566947541339553850) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101304989) (lf 6125012663782550487052) (lf 15101304989) (lf 15101304989))) (node (node (lf 81000834017453136398098442) (lf 3342697) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12148121763) (lf 8264979100320919928860) (lf 12148121763) (lf 12148121763)) (node (lf 14564335813) (lf 8855464092651374805076) (lf 14564335813) (lf 14564335813)) (node (lf 61029808136231) (lf 936849887495585812) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403094675) (lf 954862082686615563) (lf 10403094675) (lf 10403094675)) (node (lf 130304007577741) (lf 9150566939844758159404) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 1103490770423824406) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 828755800662294560) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48930482233353) (lf 1117009264881107028) (lf 48930482233353) (lf 48930482233353)) (node (lf 434226) (lf 8855491096656953032756) (lf 434226) (lf 434226)) (node (lf 9003002018649834406084) (lf 5903588682303826657288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140754200461528) (lf 7969885249331675054128) (lf 140754200461528) (lf 140754200461528)))) (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (node (lf 12819095703) (lf 8486421091800106762264) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 8265096213702441074752) (lf 13624729795) (lf 13624729795)) (node (lf 53332622901328) (lf 7453232280287582666764) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 385041) (lf 83566507786251) (lf 385041) (lf 385041)) (node (lf 10847144907794593103878) (lf 8486457122796149047324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 9150666044325327929434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642341) (lf 720658410730946582) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801187861) (lf 116557292929078) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 1035926877187260468) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 134701315325990) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 909815091967901728) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6789122479188201341064) (lf 1053967664244621323) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288703129) (lf 1080969471201902646) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526963769429) (lf 828747002958528520) (lf 66526963769429) (lf 66526963769429)) (node (lf 17181819070) (lf 972891881070067792) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 1220741) (lf 3162439) (lf 1220741) (lf 1220741)) (node (lf 123708011454623) (lf 9150593950447406153752) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295802051) (lf 9150611986836148224064) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 101164465848332) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695903) (lf 774704906874748956) (lf 1695903) (lf 1695903)) (node (lf 12416589961) (lf 8855473069064303984668) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 1103458883646619656) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 972878684648833046) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136316053) (lf 981886979388424203) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333678096) (lf 7822338320538517733428) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353741) (lf 134702926594110) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818464107209818288) (lf 101166210678822) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 120409073885339) (lf 8043483061248158040088) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 1117009263874179126) (lf 105015911211163) (lf 105015911211163)) (node (lf 2040025) (lf 7231916385199915925512) (lf 2040025) (lf 2040025)) (node (lf 3252619) (lf 8781587036667273412678) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188963496369373188) (lf 3342673) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8265006124671490523280) (lf 8043591149838238384156) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12027736546106338197510) (lf 8855473095452583051340) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069))) (node (node (lf 11879456909) (lf 810742494416699403) (lf 11879456909) (lf 11879456909)) (node (lf 1053937981860438178) (lf 1035922479140749356) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 121510062301381) (lf 1103463281961631756) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 7453232287984164061210) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256632915856606773254) (lf 1053947874981527616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607889) (lf 8486484157588052852788) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728707) (lf 134703328591940) (lf 1728707) (lf 1728707)) (node (lf 134155586912434) (lf 8781541985277836836906) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 17594132414476) (lf 7822230218754297856024) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953575583) (lf 1053968763756265526) (lf 12953575583) (lf 12953575583)) (node (lf 51683154018330) (lf 6272559594774731063308) (lf 51683154018330) (lf 51683154018330)) (lf 3162383)))) (node (node (node (node (lf 548883) (lf 3326235) (lf 548883) (lf 548883)) (node (lf 6375612447) (lf 8412553050711841521688) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231119024) (lf 8855446063959214129210) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8265136760400524181660) (lf 7969687071156861091852) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 112710479126669) (lf 3342703) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417349) (lf 9150422815860589019164) (lf 1417349) (lf 1417349)) (node (lf 118761216065732) (lf 9150621005030519259220) (lf 118761216065732) (lf 118761216065732)) (node (lf 131407143526599) (lf 7969903248337021779988) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013723795) (lf 1008905279020367883) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 9150593961442522431532) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 134700510019610) (lf 7449731147) (lf 7449731147)) (node (lf 16175194287) (lf 855785095008075808) (lf 16175194287) (lf 16175194287))) (node (node (lf 119307280507029) (lf 1117012562409111563) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622771) (lf 981886979388424246) (lf 12416622771) (lf 12416622771)) (node (lf 9003002018649834291348) (lf 5534689829625983565832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058410180837560) (lf 972874283515314224) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 53328528777241) (lf 8265096191712208519192) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 8855392024062220468288) (lf 15235375299) (lf 15235375299)) (node (lf 123709890961569) (lf 828755799320117260) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 385055) (lf 954846689523597323) (lf 385055) (lf 385055)) (node (lf 15503515811) (lf 8265123215508996046876) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 9150612004428334268512) (lf 120410282221763) (lf 120410282221763)) (node (lf 1621361844068098148) (lf 828755799991205910) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 83418980840616371656237060) (lf 125351036895239) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040452267) (lf 8264979113515059462196) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540220432) (lf 1103490771766001706) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129789599792) (lf 828755801064947750) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 7969822190145161560200) (lf 1053968763756265483) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711688377) (lf 1008918473160097846) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248956297300) (lf 7010483398720960593928) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2105569) (lf 7674737351848366751806) (lf 2105569) (lf 2105569)))) (node (node (node (lf 73735) (lf 3293511) (lf 73735) (lf 73735)) (node (lf 106113677893777) (lf 8855473066865280729112) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182403) (lf 9150639008433912496192) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459491) (lf 7969876222341210996748) (lf 7181459491) (lf 7181459491))) (node (node (lf 1140957193) (lf 864776894657298443) (lf 1140957193) (lf 1140957193)) (node (lf 90067113590792198824411146) (lf 9150666010240467468316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 1103475376321282056) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458690250) (lf 891795195900248086) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 117110136283269) (lf 1116994970222805003) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460911) (lf 8633995059783214399540) (lf 12953460911) (lf 12953460911)) (node (lf 15101206673) (lf 134704134553680) (lf 15101206673) (lf 15101206673)) (node (lf 974931) (lf 972868785957175334) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 8855139800492854706200) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155389082) (lf 1053962166686400566) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622493337) (lf 891813890416492552) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178761) (lf 936859779476357194) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10268844169) (lf 3277145) (lf 10268844169) (lf 10268844169)) (node (lf 1368227) (lf 8633886960198017777692) (lf 1368227) (lf 1368227)) (node (lf 13893165251) (lf 8265123246295321624660) (lf 13893165251) (lf 13893165251)) (node (lf 6980149316) (lf 675621314945531924) (lf 6980149316) (lf 6980149316))) (node (node (lf 14026940553) (lf 954857688062918700) (lf 14026940553) (lf 14026940553)) (node (lf 1417261) (lf 8412553061706957799468) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 1103496267310956556) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 7969759136447480545306) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 1116998268757737483) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 8412724202890844700724) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 134703462809670) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 909820590197129258) (lf 2007221) (lf 2007221))) (node (node (lf 88521223397517) (lf 8486313005409049673752) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 1117021358502264886) (lf 1581121) (lf 1581121)) (node (lf 120410684874907) (lf 7231790286609372577804) (lf 120410684874907) (lf 120410684874907)) (lf 3293455)))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 1204357) (lf 1204357)) (node (lf 4228112407) (lf 8265006119719660945432) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 8855473085556978401338) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756454942) (lf 828750301761896460) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 1876101) (lf 9150449837458353291292) (lf 1876101) (lf 1876101)) (node (lf 118761216065672) (lf 8412724223781565628506) (lf 118761216065672) (lf 118761216065672)) (node (lf 130857387704518) (lf 7453178242589612261398) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 7748434236364146507923) (lf 1053941277911760948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 9150638997438796218412) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 1103496268653133856) (lf 14027448523) (lf 14027448523)) (node (lf 16040943823) (lf 972878685319921696) (lf 16040943823) (lf 16040943823))) (node (node (lf 119307280507017) (lf 1035951066443415563) (lf 119307280507017) (lf 119307280507017)) (node (lf 1098979476296319124) (lf 1080966172666970166) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14161600663) (lf 7969660047360073564168) (lf 14161600663) (lf 14161600663)) (node (lf 2007277) (lf 104465953521726) (lf 2007277) (lf 2007277)))) (node (node (node (lf 4630683653) (lf 3162431) (lf 4630683653) (lf 4630683653)) (node (lf 87046200935750735069642768) (lf 8855392002071987912728) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042021443) (lf 8855419045659984740416) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345375905) (lf 765688909446594572) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1187975) (lf 1008889885857349643) (lf 1187975) (lf 1187975)) (node (lf 1515687) (lf 8634085118581622439964) (lf 1515687) (lf 1515687)) (node (lf 129206509461699) (lf 9150639026026098540640) (lf 129206509461699) (lf 129206509461699)) (node (lf 60480320979018) (lf 7231916392896497319958) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 99516339626131) (lf 126450682740747) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 9150422829054728552500) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 1103486374122078256) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363537) (lf 7969786164642314584102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 85231410240267290920763402) (lf 1117019159478976523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 1080976068271767606) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987481624) (lf 7674566185375712411656) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 17249018049) (lf 7453376426261984362564) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122439) (lf 3244363) (lf 1122439) (lf 1122439)) (node (lf 123705863905425) (lf 9150666008041444212760) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369674949) (lf 8855392030659290234956) (lf 15369674949) (lf 15369674949)) (node (lf 15369789635) (lf 891789699013197836) (lf 15369789635) (lf 15369789635))) (node (node (lf 2214731785) (lf 1008892087498440732) (lf 2214731785) (lf 2214731785)) (node (lf 129204361732267) (lf 8412526040109193527340) (lf 129204361732267) (lf 129204361732267)) (node (lf 43985633050636) (lf 1103489669972656136) (lf 43985633050636) (lf 43985633050636)) (node (lf 1071985919098699946) (lf 909809594409762838) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7822230218758660702340) (lf 981890280943468608) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 8265096207105371308084) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 134706147819630) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 972878685991010346) (lf 679987) (lf 679987))) (node (node (lf 981886983818403986) (lf 7822194189957278826520) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738356244527) (lf 1035951066443415606) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711950553) (lf 7231979435594699227144) (lf 16711950553) (lf 16711950553)) (lf 3293449))) (node (node (node (lf 221195) (lf 3244383) (lf 221195) (lf 221195)) (node (lf 11476983971) (lf 918820090991263772) (lf 11476983971) (lf 11476983971)) (node (lf 1892551) (lf 9150566961834990714964) (lf 1892551) (lf 1892551)) (node (lf 1099008066820260036) (lf 7305631310497920057364) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7674638256168252833928) (lf 1080958476085461003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3020242956) (lf 9150503889449974857772) (lf 3020242956) (lf 3020242956)) (node (lf 8117504253868195217548) (lf 134702523645972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666995246) (lf 8781541976481743814682) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 13745439023113) (lf 1080976068271767563) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840803) (lf 9150593965840568942644) (lf 3959840803) (lf 3959840803)) (node (lf 48384216547396) (lf 1103500669920936016) (lf 48384216547396) (lf 48384216547396)) (node (lf 1684412239321022518) (lf 891813893100847152) (lf 1684412239321022518) (lf 1684412239321022518))) (node (node (lf 121506840682645) (lf 864774695634255896) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738289045536) (lf 9150503897146556252218) (lf 35738289045536) (lf 35738289045536)) (node (lf 990912328639266970) (lf 7969660049559096819724) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p40785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45be3ce841690c7210c431516d8a9613f2407c89d101d45ae0168468a2d3089c0695167805e11a28b2c47f0b4d1f363e682da8feb1cc429c42af80b60aba05ec7f50179458e4328534a2c31724325515f80b60e8485a515d8bc2192a8adc0fd0a42034a8acd0cb0119455e29480d2a2ab0d5c069515386b2034a8a8c0f501a5453e3978536847b0fe411e514d8aaa1d4a8a5c84f0fad45264088850a28f03c4053514581e202823f8c0bd10ba1fc285ad0b50179424e18f9092a28703f489f514190a2217644f885ca27f0cac069513d80fe0c943f7c057017a1fbc44e87d700da001c84b436786ce034a89dc0f904cd44e60f18853809a028a3f9c0bd0fde1fcc44e889b0fae214c035800908d944d605e87ef0fe6227444d87d710a644d423651378a9e1d4a038c07121aa090a897c21b00fe44ba89ac00900d944ce02580a8a26302f43f9889b10a644c2414c3a1105144c6212846ca25f042c1d087cea25b1534069512b806a0232894c0e10a264312237c05708dd449e05e87ef113a219429b5125866e0bd2891c4890b491fe63fc80bca22f015c88b512180ae060c0b6511f8d7a12ba80dc62b203544763ed8868a18b015c862511b8fa611ca88cc7ef0179445e05e87ef113a1f5c0365097a12e0aba88ac5c90b49444e3ed8838a223037c887c05700e1443602b90aca217015c01c806aa1770fe41a750a18c5614e2414c0572176220c41482ad002a001c85050bb80ae1f7c40590baa16b42d4159510988fe1a8a883d0b7102520ce44188329093226c4245105821a20ba42cc84310b1432e86580bca2071fc405e47d1878202f43e881bea03702f429c901b0fdd44061988748a1ff435411e50fd80ae035c044806b21f71f6c3f350f9821605aa634cca3094a31a216bc08105ad43de85b881aa1eb21bc42187ec8fd720cc44187eaa1e703bc18690cea1e309fc19982f4a1df11fc2d550ed8ac216cc2c047f78fee02f2875c377072140f60788752905b20b481e8348a1d30ddc1e450e784b6106a872c27905e5438e08781e0a1c31aac3c350af81da42ba86fc3770789437629180d2a1b70cfc168482181d6208286cc0c1211120be030822f02f11f3605e87cd105d435e44e882c904b226c41250d590361f6e44d87daa1a7060c11e47cf80b21f3a868c377071d201e07d863b04d91f3e05e87f30f9e201c0b747e5913e1f92846d08d0695433e02580a0a19b227c41750b5a16a209285fc05b217d432e3f7889d0fc5432607884f3216301340524821808202823eac0410086082a3e9c859017a1f543fc47c9904220a43e487d30fae215c85850c78fe602f2862c0bd0fde1fcc3e487cf0fae214c858d0b100d9430e44d8852a18320a44418856a17f09cc15750bd884a11d285dc069000a05aa85cc51f01a542ce85980bca16f226c40350b591361fca859c7f5206605aa41dc7d3107542c6004846ea15f07f48444803913a200a853c059214d42b6034908b817a422c3eb48159126205284ed09d104142ae10c816aa15322744104811913e2042427c89d109d218605e87d190221f3644f87f0801b070440888150f9a1f443f88861017a003425550a78216429605e87f30f9e201c0b650a3821a05e2404c8091126209a850c16b00d2427e401909d913a1f5a3fec89f0ff9426e3e98828a133194435f5097905202f43e987f6a12b0cd4178509384e60ab2848c11503c1423e1a4908d817a20d4845c89d0fdd422602480a0a10f1ed438887aaa10b1dd422c86110b1d0a0e14082830edd416630a9058a1070974840c369083941fe04b8506a0fb10ec283507b837a07b283cc55901a541de3b887bb0f1d41d68178030a0e715842f6507184760ff2837c7750aca171c30981490b2141b611c83fca0d714b43a450678762419a834c07b093d419e3ba8381029e0e7a832c6070f49418e07d841ca0c31dc43c7505fa0ba1dba1adc36f06b6034a82ec02b005a19b282dc287066e0bba82cc257012e082282bc7632015415619a82eca0a70ccc17750518ee619fc3d1858ea09f1ecc3c8504d84f609e41ec504b87aa0f6413c9049866a0bba822c79d0c164112823c79d0c1a411613482670452105a80cc42f2031410e292842f09994106086815898d731ac637cc6f0d521abc6384c6f98ea1aac6374c6b98da31ac3568c688f2f1ef43cb4001800e000418c82af207f0d2c410903d913a20d21a6c31b069a0f8c41a883f913a20fa81dc7b90f4940e606280cf04cd40de004800500021434236816d206b2154819c893101140c60658030a05f09ec13e876ea05b03cc113819904c940ae3b485a4a0531efc3cb502781e6089c0cc826690f7227443d5025832204340ad426f8c1a141a134c26f018209a2811c5df0f2d1e4e3b88792a0430334135501f81f20dc280ec535109e406e44e8864a033149426250178c7e18e43d245a38906168a80ac42909c2404e28f84c485270a941498030a0231dec807c5b50f1140363b2900b8c2a1e92804c4a50bd5401e3649005866e0bc2801c27f05d9400625286c29fff1d947fec6f31ff718343d24ff98e461a7a7fbc4a50be13fd6089811d040d3fce2a1855701a53fc608e81da9fdf1dec3c44fed8ad215ac0184feb8f123fa63ac838e9fcf176c4fd4fe5868e1ce27f1c37b07ba0f0a7f0c27f06660aea7efc34705f5) (q (ReplayFast.packedGroup 6 0x4ac44a992b987d61eb295bc6130c124ad64c5929313294ace1b2874ea56301fc04083c725530f6c3d65299a5524a644dd52af8bb241da956c337255709e417752a9a54e25ec37286ef136e4a944d652a7810601f495052a58106020494b52a386ba105a950c53109b54a7e03f807d253b08e40f7529b8ab6034a94cc08301021ba437089ad136e4a5e32886c4a52b05542c852938ac217c2948c05b10ae430c84d90c700220aba947c0ed01a54a3682c80d2a5171324266842904dd4a263f28850a50f1094942c4752507452c036528180b2408c81a816ea4ff00e493ec0e100d949ee33186d6a4f3036c26a803d011949de307820ca4eb452c03552738082028a938c3310e86148c393526f8ada17e2936c22b022a0762935c6f30a0919262f086438c921e743215269a0521e5c1355267832a05e2932c3f9042a01a2931c21f074205aa930c56d0c0617e292fc10f044a07d40ec52058dc6481292ec1d903ba04742fc525b844e101c13652598b92190292bd1692059495604f8208a3030cc444c4fd78cd646027e1cfd70a1e14647e14fd79fae14347e352538d2e1dba928c66d0edd493e30987a4886310cc218876ea49b13c4921524b81020c843e687f90032216423647d181020c843e847cd81020c841e087cca493427415750f9874243e440482ac89eb13d410080a2a48f0e840819093101205aa922c30d215d490e20987a4a48315942c7522183fa488291fc7150f5148f62b085eaa183089c13242b1a1820ac291dc50f111d48e6030822f01a548de01a84d7246b01ac919d0fb011548c63f0886f0a7148be027810d073a48b60ca8158a457066c13252298dca1b72913c71f0f51489632e867ea447100c1fa5221832209928b4c35d10411d1e03091688e8b1d1c3a287a4a43f193c33a521d81ae486e01a806a86470c8c86352198bce070a90bc7b90f55485630887a4a4270f04190880f21ae483c00a82daa4231ed43d2520f8782086c0df43e987d2034a906c5c30aca4212905c42108d9482638680d2a31708bc030918aa40f0abc00c8474a40b197436e50c1a18211ca901d10f223a14d27d2c59d1f49480631691ffa21e435411f51fd9fb614747ec51fb89ae022a8fcc0c301820fd28fbce590d1639928fac7d700d947ce03591f18fae200c8df51ef8c5a08fa8f6d19500dd47ae1bb83c286230c443d2420381e2080c27a80a2a3d30dec1e251e78ee21e9287bc629047e43dc0b6503f86321a1c396903f055d479601582a6a3c704fc8f0c28b0061477e2be8134a20f05b488381c0a3bb1b7432e866b054d476e3eb910ea3b309cc86b82db23af0efc1fa51d5877e06fa8e9d02f054d474684d87df221d473e3bb877107794736070910ea3970fd419e87a8a3931a2c8e3c42108e94716051917f04d5470e80b826ca38304340bc51bf8432042c0b651bd867a455a8ddc54b0ea546e6819816ca36f1b943d251b58056045c1cf82a6a367116c37790570cfd46c61ed83fca35f08440f2803700d146b63ed910ea35742dc0b651a983c620828d3c0fb04cd469604487e723471f6c036442d885a10ac3b751a180960c4427d80a4a33f0874447519d8f6e3fea8cdc82f022e0f648ccc3f5067a465e3db87a8a32b1f5c8c9c80302d9456e32f8030a2b342dc0b7514f904e40cc0b7512f830642aa895c2b3218211d2894c10b02dd0036041800c80e3015c038482d862e20b2890c07d22b1425e02d9096a16b016c85a511f81d2453a88cc08322511f2602e87c8a1fb038c29a50a18a1e428285dc31b217542f6041911ea08f14743115045864a44ba811c5152179227e03e90fc913b1854823489b8c26411244cc06522b5225e109912088df1434237489580fa44aa449c771204501b602b806c80df015c037406b80ae01aa0dfc07f037d0ab602d82ac811b01f404642d981020b620e0c07f0381070e03f81c288e30174238408980fa0222256c083095911b602e846c88eb017423a447380ba11ca158c05b05610ad602d82b48567016c159416f80b205ba0b6c05902d905ae02c816a8957020c255408b80fa022a047c07d011d224629884d885b7020416d44af810612ba3c7c7710f1d222e44d888a90eb226c43a47ff91361ffa3bfc89d0efd196644e8658911f227488c47c7913a1f1a446c89d1121216e44e885a9087210c44b48879086223a442c843110921e6421887890df210c437484d90862132441c88311292206441888c90ef224c4404847912621da40ec8931039006e44f801a8f97227c423477f91321dfa32cc8870cb1006e3e5801a8f8f1f1c00d406981be015c034509380b6424a855c10b00b242aa8c8c39d009e06940ac51838422460a827c771209d1e5e3b88796a0531dc481442bb80c60aea2c8c7750b2105e603081788cff1dcc33f45978eea165a2c9c7750b25163e3ba858e8b2b1dd42ca439f8eee0e7a3c8c7710f211e563b88794a31f06548824fe180c63f828c6c7b70f49462e19e90dc905b20b416c51898efa1d828c3c18f047d46160308227033605e2034d0ff00d1428e11380610322428a8c1c07f020a07940df40718c5a01c28c0c669006145fe27b9016a2fb0184113819902f11e3e2e7878ea2f71bcc27e50f98436016c1d090f8a2f31edc3d64841a16e21028bbc56d0c0145d63738312a2e71c2c8b8c7b50f5d) (ReplayFast.packedGroup 6 0x4fbe2eb92e6a7db013405453eb88be1272924d24900d94fa67b08e4f05f23e0a9f3c77d0caa1d829f2c3db0f554f8e32787608c5f14c431747bf8f7e1e429f0c7c526014f7e2b285a4a7bb098420e53db80f606d29ecc4410ce14f5e220857ea7ab185428153d386d61d4a9e8c07b0ba24f3e23f849ca79b17442d253cb825a0e429e4c3db22f14f1e0978390a78b17542c753c38ef61e1a9e0c375024e0e429dfc37507214ef63d18312a777048410553b98c16170496953b78e0a220c3fb53b58ca219ca9d9c5af13154ec625286bea75f194416a84a50d894eb62b085b1025a16029d5c7a304114ea62e993a78f660eec3c953a58a5a1cca9d1c2d507914e8601a92878a264a1a9cfc37b27154e761bd9398a7371ddc3d25399837a0f1287dc03500d643ec44a539787ba0ff29cac5af1fdd4e4e3578784a72316bc9b1538f8a62021c725538d8ba640a29c5c2d507854e263cc9387850a0a1c3b753858ede0a1c1ec538381020c5c3fb53818a26109423a9141095d4dfe07e855ca6fb145c212868f08e94dee26384cd26f3181c4505377810614544475375864a088c863537381b603946c74fd98c4e1882797cf2f1fb218ac7964f2f8c4e18b47975371845a0f3c0ec536f81f24c8a9b6c32b06064dae13c82eca6cf08a4197840707e94d7e3bc87868cef1abc33b534b8d5a1e1a8ccd35f077a4d2c114826504da172411491990c1e4d9c2a193698f6e19029b3d35904524cdc1ec81cb230a0a6c14585a908f200c29acc06126b14a562b29294a6cb194433a53638ac216029b0c34707f54d2e1c0934aa6bf08a498e826ca4eb49d4236535d9bfe061c6f3535b8dbe1b94262535980ca16a29abc5290f510eae07d80ed1bf90e8e1d1875907554d5601a84d301154d4e2f484aa8fd70be43f55351809e057a3f5c0890fd60b5a9a7c69d05754d2e11483f52332030c13653458d7a12b29a1d343080a08a49a29343080a08a413680c307ea0e049a5534d902a1fa4045534ba68e0ef29a4c219021606fa9a3c7b30f1d4d168cc8381077a4c762e5931ca6871db49a0c1ad0336169299fc4d324694cf62b09008a677189429a5339a1f602228f9c03501ae47ca8efc03f23bd4cde19a80d2a66b1b9436c5333a0664cc63ee806aa65f00dc071806aa65b15f42dc532b8206042c6f4532989ee0294376855ca64f046c0f05231a46201aa992c01b0fb14c8e11480d2a64300dc03550a580b242928d5c2192356204c0df531f80a600c298ec7bd20c14c6e1b186f32633026418953178a361a1423a5315845a0f3c19a83f4a6270f3c82a5311810e137a187c30f261f03bc052530d883207fc3d2530b8c2a027c10653098c9e19ca983c147073d4c161d8839ea607053c1d7839ea603182c3d252ff8c16163a0b1c10f03b105760b1801f02b94bf622d867ea5f7163c3b4867ea5f3159c2c752f78dc21e9297ac0f10ab94bce3dd87a4a5e301f404082fea5df1d7433a52ed8dd21d4a975c0f101494ba61ba838ea5cf18142b38590a5cb01f404092bea5c71f0c1b5874aa5c3117c96fc5650b254b762d78788a5b716cc3c452d98f8a190296bc7c10f494b5603d81b6a5a715942c852d185ca0f62966c6af0f0d4b2e32e86d6a5731f1412d8418a56f181c25d85f8a56b182495e515b8cbe19fa4dfc43b0b1d26ee22f9050936f01ec25049ad80fe020c949499f8f860dac20e49958f861e924c5c58112f71d5c3c4493f847618d2472c7550ce12316330915a878f01fc04188e5132a4adc472899512f60f1c3d989bf0f6e267c3ce807f010624fc2d685b50b1e1644462813d0b4a1684837845902ea065480c81db1df524fe1e387b3137e3fbc49f497b80fe020c2af85f092db16bc2c0857f024210ec1068507046214b431a48e591ca26dc2b683c70f6a26ec3db899f0f3a020c03e85f909764a844bd49538ace17e2472c3c70f6e267c3dc896d0f3a01fc0418081253e1b14472875d0792254c48ec1cf114315b42fd436786aa0d9a1e3c07f01060f1c2af88a10be22652450c56d078f26b448e899f256a228403f80832596262c95c88e5252626542fd83c703924b343d743c787b64ae4472891d133e4ad403f80810bf6073c1e38952a59b1c5c38a80d32592156c32352b9935a24744cf92b511424ae44ca85fb259a151c2ad87ad0f5208b4967c71701a54b3648e899f256a191c118807f00fa07ba965c91d133e4ad496585c10c814b2e4d6891d133e1ea438a87170f5a4ad4450855b01a608b42fd92b913294b2612c824901a54b162d68788a57f0d1c17e51e7867a1c9a4d6c91d133e4ad495c899524c226ec95f897b123a267c96287a90dee1b3c36389ad23ce26fa963c12f03e126b64d687330a5a49624d6c08300fa1abc4d6867f08761372962c7a90a4e4b0a95fc7a9257e17e425d84b325871c9c960c33d0f594afe3d486f70106020495f86c3136d4afe3b291b6a57324744cf92b500fe020c94985f11316157c2e085a10c82120c2c752b580fe020c301860b25694ade949898aa5630b9436c52998ee61e9248ed29925624adc4ca92b912da24744a987a50eca4a7c47292bd839e17ea95cd29925624ae44a9891d8f4a01fc040877721d2247295bd2b1253201fc041929313161dd43d252b180fe020c95892b711c94ac6958929f12d94aee3858748a563))) (q (ReplayFast.packedGroup 6 0x14947bac08301021a944d083c69ee31e6c3d44f118d1e1f224bfc96911fa54344bf88ff2a2203c43d1879b01da191c47e897f0106020437495151eea3dc4788862b254a266aa8ac0c32555544e3ad85f0aa2323f44bf82fd099e012c052550f839e17f2a86c96905fa133ca8680c501e203ac2638429085e126aa86c2fd099e541485880a500460104263851f0a4a126aa85c1cf2a1317eca83c76d07b154164bf88fd80fa020447e52418b864902a7fc07f010243a247ec2ff11f9270637b86c2935f0cdc06949a18caa1b1247fd2f111fd25fe37886ed12fb4a944d948fd93821bb447e4969a9fe0bf44be92a712d125f617e87a30f36020c03e85c90c8225e629684da92d301f404089a10dce0bfc47c494b82420e5247dc25b281923d60e794dc85fb1e6c041807d010223ec37186f10dd21bbc4be897f11ea1b0c36286f70eba1eac17e83db068e25649c5894a91f754143cd807d010225e437986eb0dca23ec4d989af05fa0d1c4b4807f0106020436186c50dee1d743d583c907d62542a82d2f12a0e1b9c3799504aa0f23d437292a511f95416952897c92970fac4a555038d5e1e2a92cc7a30f364962a7fc79b01060204a7f55018b86163aa7fc6c329fb1bdc3d454fb87d61eaaa7cc5d10b511fce3f98003002649d2a7bc76b0d454d6e9ad86d8a9eb062401b9264a9e70e041ea54f18a4e0cdc36987268f934a143e4543384e650caa77c04f02c153b61a982a6a9d71abc3568c18a9d311049b254e78c161642518ca531462110451f54e581fa03e432154e38cb61a7aa70c3d90606412a638cc97088231c244fc035113d49ce0759272a9bf010c086819302b553762b385faa9b7199c01854d98b5e1e12a6bc7c30e9d535621184d10955414e369937a84ff09fc82954d38ada1682910c22701da4882a68c115105d533e372866909721b5a933c10d24cd533613b82baa997094c3dc8418a993099ca098264a98f0dd43b048bd917a16bc9a388caa8931a3ca245467819603243759466a98b185410654c383ee028aa60c5ad0f1552fe09093b8a97b1d942d554bb842652ea9c1c7b50f510b5e16b8833270552ee07290a4a973084ca5bc10302d952d6110816ca9670d1c20054b1843e521a281c6070a0552b60f594aca95f0204139801aa95b036404554ab8c264b4aa54c03b03d204d2a53c4d50115529603280630d4546662029198a9471fe4442861ca9430b547f1549f80ca01843b485aaa93b20344428620a937038418c9499911e42943eb800500d5525e1399096a17f0c7c85f54958dda1e92a49c025003a1ddc3ba815ea9231844920548f8eb20e42a46c855218640cc863800f02d9522e3b485a6a9131ddc8055487864a20a2a42c61125a5520e01a90ac9e333b240c18f18a9031d141684f5d9eba0be47bf547f8de6027c283547d884a12aa853c219214d51ee2b0857ea8f31db42d55477818e02fc0bd826d229d4a1600c8007250951d6374867ea8e700e403584470f961f628a7c06100be453aa38c7d728df213c2365289a512022aa36c06500be127a889d113069551ae3d99060a8d3019403085650b4d519e3728726a8cb376c0c28da6a29f453ca328d9b00c2017c0be8da6a8cb01848a7805f1b69453e8a78183031239c28a7ce7b02fe3a9a6d4d14f056936766d4817d1b39518e00e80270dde1bcc15354618c12073c103545f83060624739545d80ca018c38886a4a8b70fac20d48d1894a136a452c8d11149516630487a4a8af0194030805f1d96375c0c18f1aa8ab019403194538cb61a8aa28c7dd10aa11b4004806aa89f0c6484b47c98f920abaa26c3cd03c20764a25c6090419512619382aea34714d48d18868a47f1ed491f54478e36198c34f544589d2510e21484c4a88304140f481c0a87f028480580a4a87b17a40e1543b84460ca41f247eb862e1faa894c219225150e602c82210fed50de07681f7014150d62b784370edd50ce18f82b4a8630144234858b093d1d363a6879b0ea150ae10f816ea83b181c259926ea4ab1dec92a941d173d507ea14876ea83b1dec3bc9179232e4954a0f94310f6e0cf41f9894317e21c8c0698baf07b650745df85510c8e508611883fca83b465ca1586f70eaa5084a0e54318dee1834301942b177e50845ec541f87d62e7a9ccc5c90c824d647f95255a32e1de43bd942b283e0efc8bc9197067a1bdc1ed87b70ef21dec3ac938b17e2250c5ec8af30e4650845df860d286208b4114939924aa2a2aa18c60d07ea034ca17c2630aa2191aa16c20921c649daa0fd17907b61d64301941f114150ae5f8871917e950a629386cf086e131aa13c7b727bf17049dc864521464f7aa12c55128474b24a0654218eaa4ec2a0fc1b9078950768cb86f717e22f6438c926117ea128c35f48d991b250744e9812d15595076093812f147123664fa8a7302522d82452c8a5116a04bc45548d1a83a234409688d8a83b04a4093890ca837282c3558a08a833021c0f954178e221ea2a0ac7790f09504e3e287a4a8231944338540f8eae1602a06c60f0c8d502e35794098ce61d543c3540784524cda2bdc75b0af619d2a02c3b70f7d500e3d194018412081c02480a4a7ff12ec28253fd8cb619fa9fdc64f0ce14fe632e82df0db14fde37c93f58caa1afa9f9c6f3013e0c4a9f8c45108c600c28b5c01f22d5) (q (ReplayFast.packedGroup 6 0x551c94b86c3155a1bdc3d8957987b641b2a6bd4d72aef4a5c3628acb0eaa4b72a6bd297025e1b143ad85810b5e535a569cad31932326c64695718d5e1e1c3bd8bca95a755c456a8ac7157e2b4cabac5af2a0555c60979571197e32cc65e86af2ae7523c3c35571aa42158409785810b5e549e9df8bf6aa4332b49ca8bd6a7271ee425195212a324e4cab89527252e29caa93d2970d861b145c38b450eaa16bc11c9526aae34a5c5c2539389464e4aab7c527286a1332ab6d06d1559270616984a3138155ae3d683f30f52149c2669569086a10dc21480992a9a1e842a68506aad313340149336a7272e44a909519166216bc3bd9392aacf1054aa755658ac2237aab1c12f1599558611c81f2aabf193c3548670aabb1584aadc64f23130dd48c4555986060b42aabc435005a55560bc85aaaa9f1dc43d987a90a4e133421a84372a995516aa79544aaa700c41c495518ae21dbaaa7c5270a820d843a6554586c21054aa2554d8ede0f2c3d6554586125512aa5c3f32a7d18c611c8630aa9316b42d05547986a4a5c618551f8f76547c9795545899a10a42a59544a5e71dc497955458a0e1e743a95543825243b2aa0c7c10c8d54fe3da87acaa3f138c3a94415aa3e1052a12c335284a4cda60cd2970d86306c37c8c18aa7b11fca69551f896e181c04f891d2a7a082c2fd857504f2013ca8f553d923a12dc0e68279052e547aa9dc7b90f5954e6066826c882b181c20a88a0aa4f18d43958784aa47154c99b551f85ea03240184a93a3d62a4a9c9cb8f27262e0a83ec6350a5a41f42bf551d8a9a548aa8dcfef1509535e5f68acb1d0b04bc9df4e798b5e237e0978580882b10543db88de951f2b5c0978c9c930f089406948df8966237ca99951c91c70d94a6b48df8bee181c25984b703ae0b84a86951f0062154404c9522882b06e416984a3082a549c46f898711c62a3c87486c5224630024c3c4a305a62cdc5bd86c50eba0f2246fc4b71d0a39e448a88df130e04bc9df8932aa1f119c2834e8585a6128c3da87b32a423a149c4d2970d8a320455d91238eba4f1a742ccb3197e39fea058cbc91c743a460a4415861217dca93841511c6448a73ec12f072939e617081d705470a8c01848e38532238a4c4c7790f11238e17081d7096e0b4c25188e313125492471c41527120f3c29684b305a6128c2a6951f003a54c4a8787b911c525be2d7939291c70194031806100be0154a9588e312de04bc11c94ad1cde3a1473c8e7d1cfe36642d88221064a146406b87f2a7130b840eb84b705a6128c48c9524882b105425985f72711535611b8a20a71354cca8d938929a9239e23f86a4882b181c28384b705a6075c170953b0c0e141c22d81d505c20f3c0eb86070a0e06e425b82d309461174a988031082a25bc48c953911c7238c94b88e6882b10ec169806100be10542078413229e06bc46392971181105605f806500c254f420a94f904cd54f6032805f076a127c45285ad0b0954ee251845b08ba00c44c4c98d252e2622a9cc12f2a5b08e40f6491992324a5c48f496f92ce4a5c4b75527aa4e54cca965537866e1d2aa9ac07b0361448e93691230b5554ce06180c105ea00ac0ec5531821e0582a97c23918b154b6259951caa570894135552986c21d4aa93c5f7096e075c170950d2a4b0a5c018552380a6141a547d0e9151d54865bb929716f5547e16e81d501a55476a8d87ac9a433484313862d1a45546e19a9371045a0094069551996c24a5c5b255178b0254563af8390aa1f06e416984a305ba0754069950f258e4a5c471550fa58e239aa86c06100ca16aaa82d26d0b55535617a83370f61360e362875d0ca20f2459c4d219a4218ac6c154af8b5e16c44fe54ad847218d28d1c0e3234550b6307942ca3c70a6c8f150f7842e43da3e8c21b0fa1480607192008f9b086c3e6407181c601c28dac10d236920b6040882ca0a7149c82954a98d564d7aa28c0e328a11fae06d87eaa6eb016c9ba518781be461a7ecc50f1fb14a061109280a48f087c92350f9864a43e2a3fc511223d496e07c925aa87b0414a54541780b652ba9ffc21d28794fe630393fea65303c499451fb81ba47ea9b7c32f26dd4e363db8644a357042c8d5514d8f8245328ddc6eb237548de06e9236a35f06248d750a181ce428285dc0e5217542f628b90bca08f088c823502380ba408a9b9c60b27894d3e304950e91eb181447a52cb8a16535295ec03b2959416e30a947ea0071b9c9fc4f7581c24dca4bfc6a9261125f619d934e923b182448e44f581da13d244ac0d7112925e61c083d291271b8c96547bd8f7a224a4b4c7b5282d0ee61dc938c8407012410148ff8da2416a47ec7b30f551d461999002816b02d437089690dce23fa17ec04b054d02d64b488fd016a23fc378897c816b25fc05a807d01060bf44bc807d01061bb40408e3b0f3609e4177833706561d4205ac9692a0a02d447f4e378992131c2b384290b29364626484c7005e10d495e82f2816b0bf4041807d1eea25e44bf807d01020bf42678d91004602d42634d9192fe01f404089692a0a0bf4267950d016b149c2928e39016a364471b9511859e1d3205ac0ab000602d4036550d8dd2131c01782a6816b004c05a94709eeb25a4a82827f11fa0bf4267950d01a20cdc263842f1ee9543613f82fd099e0bbc01784c70a4e) (ReplayFast.packedGroup 6 0x16b4a6946c592d25424ac98c8d0ada55243625593ab262684645559393422b147428be6aa135424ac99297283f52a45c445f38f6a1dc43d692f30f520f2c2f9941eab272e0c4d08b80ab2304bcabbd5150b051b163628cc72b222b1a362c6c50eb615fc2c0843b025e2364abb85cd0aaa125aac8c12f131555deabb8abaaae310bc29284c6aa132e1c94b8b90932b18240e785fb2a121d942ba843505c226543d284c70f82031406790310136082c104814504d9543620a950d09d64c62aa2c6f72131543648b950d019e133421a841520865514aa7c22f0b55551606784cd086a410c1eb822b0b55543620a950d07b21d9c908550d922e076c016923f09994c661b08312922f181c25984152a961ed4a9f83f10f4a1d94a8683672632034a469c8d3122e4a7c4855519a14616a2a6ac239046a291a878c239272d39fe266851f0a0d306611b8634980f535454c4b4b996e3fbc5ee49bf8b5a26fa2a0c61108b21504087859492331ecc3d645418c22116484285950bb6056220ac4152086150430a809f12322d2c60381e1041608249a88191034e16a2603c02b005a0bd406884cc969703340678b4a957300b4011815e9233150420a95451cfe4e246038919013e185416984a31832465c55c90f12a3139fe9c48e7f180e410c16984a31832465c55c92972a9e4fdc362864d0eaa1e242d7869f1961553e65a939517d539fe9c495911cfe301a878c6c50eba544c0dc90f09cff410c16984a32a9e306473f93f70d8a19343aa875d0ca22fb466286a70f620aa41ed83a49cff4a5c6644c07980e4e2473f95712b223232ab8d571193139fe9c48e7f2b231dcc8ce8ab89cff301c60c91972b2239fc65955918b5e562c3c586af2b1b3fbc5f4558b9fde2fd2ac1c52d0e712ae6170809f15712b4e0148ad2980f301c48c556b8ade00c2603c09f0c2a128caa78cad19362fdc1ba8c070721559e1699296aa4716843b4869eaa334a5c63c50f1841641f609083909b071abc9e14c1985ba027c30a8527099a00a40168023086a10dc214905b18320f441e7876f18f71e643d64c19841608240af80fb182b09140694c07a52604840dc820a95732ae422a8c1915a7032c2664ab9a0b6147c33f896d886e133248cc61512321dcc3d2809f20860b4c251954f0f6a2ae4569896d16ce1b0c83e86c492db18543b987a50f6a30548ce8c070ac231ec36186c50df219344b6869f16f131ee5be8c23a72a2cca60cc61508aa119c2668031018a033c0e5820b041204e41364c1597261b0c36286f90c9a55aa603c61516ea2dac362875b12d92b4e30a87730f4a1ed48ce904316e22d945c88b7b171e15842d78ad320b6147c26684370d3e560c5c44ad3887615fa55cc6150ee61e943da954d29e1246616984a3123254624e0c7c10e91246625182d312324a5c55c8561013e1854aa78b87138225b48cb8b769233128c1698ab90ac2027c30a954f172224644b6919716f52466aa78b911706128c16989190dee149c266842920b614b45698b8f0d5e1cca569d53f2a96548a55ccb71252e2db2549c7b90f51150620a8ad30a822a4c55c958f21e2410c16984a32b1a4a5c60395130d861b1437c864d0d4e30640de8ac4980f323c564958b18352ae6ac790f120860b4c251958d252e329436186c50df219343538ca2952710545698d831572563c60382d3152630361ed87b0980f559cac782d3181a301c6118561025e16042d7919718292ae620a8ad31572360a606c1bd21d12ae66068ab918f64ace09790ea8a83563c3da9171066a0bd401784cd019e150495983f4ab1f149c19b8b4aaa27544c3624d83882a2b4c6c1958d84f20bd406884cd2af710dcabd5537865654da6c1c2d309465464ac692971b062ce45b681bd14e5563659d8b7114ee562e0de9292aacf1ecc3d687a9066a149c5a5c2f5005e1332569d545082a559c5a58ad2ab1315c401855878b9a1682ac2c7792695560e3569414aafb55f456a55818ed21682aa6c45b27f94e4e1158e79822a076a5a5ce790ee646749c4904305a6128c5a5954d0d861b1437b86f90c9a1a7c6418aaf272630caaa6d389190e2acc9c98c36969739e43b9919d20860b4c251954d169655fc36186c50dee1be432687550d3e4b7455e557f958216bcabccfef1515553673c904305a6128c5a58ad70d861b1437b86f90c9a1a7c5684b4b89460b4c73c8b4b025e1b143ae8392969739e482182d3094655e45a58b670d861b1437b907d8df2193434f8b629697410c16984a3169629e436186c50dee1be4326869f14e92d2e25182d320864e243b9919d169655343ce89c10f620f6c83e8b2b16fa1dec1fd86c30e5a1e1a83ec5af04723fbc5948561061241f25a5cb4b0d861b1437b86f90c9a1a7c5a355798d8a1b0c32686550dee55ae34f8b8c9cf31dcc8ce93891cf232145588c35272755e49c94e798ee6467473c9521957e2b542d78fef151139e63b9919d2ad655fc0978e79277e2f8273cd5210ac239e2aa6c7730f52149ca7884cd0cb610d4aa6557f8ee64674ab5957d825e549aabdc4290cfd55ae5bd8b912ad32d94aa3c5af29ad4e4e9c987b0a9af3fbc59853938a4e53c4266842927f94e261f5953a95a7559caa2841515a61edc3d683f30f52149c26695690852154404c826e95a70b4c251956b0f724e4c569938929ae)))) (q (q (ReplayFast.packedGroup 6 0xa8c2b3860511ea15042fd51538546159c30288f52a1255c42e1858f25ce10a402884c702b2147c83445418dd611642a0854b0b2a012428350e1887604842ca4ad3a41a0a8a4e0c5c714a9238e9df8fef024216b42c847bb80a6013c2ca42a393820a8c5528b64882b1ba4abd42a3abe6105415186eb0f764c6456988e30f5a1c5c1f9915291c71bacad784e325e5105694b84148aa74ed45e3454f8dda238a20ac9c105461ed420a8c3927ea27045d2896918661dec8708c30882b1ed415193f513820a8caf684150f6a57b4375854f0f6a57b456984a327061bdc2938717099a10a42a987ad21320f6cab68c8093830a8c3da93f50f6a0a8c56989c10f5a48fc1f883f30992454ea8f80d293831ed415195f30dd610542a782a312d227048a9928b2a42332c5fb955d1959548615189c12be625a48a98ad3208648fc2669383086a10a438b85530b4216b44c5812f2a414a2e4b48cc71966567466151539706507c5c849c18546454c94587b52be61bac30684151381566630781db07b14fd63749598a2a7454c15186e90f6a56628a9c7b512d2128caf986eb22a61dc480587a90dee4fd4ae0551f8dd60db4a8f53f5a1324fd409786bf277e19545f345d3886a174a8a9d5b9054657cc91f896915a6128c266842927061bdc38b85532132454c9fa45538dd6552c069855320fd454e09791532bc556e63da84a32b7257da83fc61520fd10563758414abef2ddc5c395f5a72a2cb2af9c2a32bdb48fc2645557888251eaa12c88310ad174eaab85d30b414bbe977838ea517147caf6454f8c1a153c4e0d5412516149c4e0528b95a61334945802301da50fca1b80a10ece0f641ea82492849559eab383d8abdf4ba45ed550d86e60f4a20ad50d082a57baaf8c12d131557be1b093f2abdb153c26455eb8882160aaccd57b2b321332af4c5af17b9577e9b18ca6ab2703b405052998ec61a7a835c60d20d529fe1b983d8931b1dac34f42a385461e8c3cd879f0dd61eb491f87a9098e50a421a85fb079a1dba151c2a30c0e1ed494c82a30f6a579cac993830e2e12cc53f898d2bbd579e1f987ac960b52a458255e1979e2f1ca548bc8ab270a8c30387b52532564aad0c2c90ea5564e15186070f6a564caf095a10c0e4e0c37b87b52b26128c4b4909927e9579611891b0a7eb4fd456255e1854639f4af055e3a77e2fb2af0c7b50966570448f87ad07e20fccaefc0d30aa65772ae0c7b512d2128c3d486f72b8157761b68752ab834264ae055db8f123fbcaecc779165d575e2d78b78abab0dac20b55c58f865712ae9c33f2ba308e42005101a2021d4aae7c76b209557362fb876eab97033413255c9810a0c02ae3d2e917c957161b591baab870db406955bf9fde29a2acdc54f0c8d454e097898b0b5e4efc5ee506b8a9e19026c8cfef165d2b361b69152958f11fc2d04a6b8a961d22151c7b52b360a8c5358a7f154b4ba45e54a7f8f6a128cadc89690f6a128cadf8c8a94d71ed4acd82a309462d94adc8b60932b1df487042a3854636444b4899514d629fc5528acd158e110490f4a7f894636444b487b52b8641ac53f55c3ab7e2b12addc579072129ae6c887b5094629ac53b906b14e53646304950b247e36424cac2a31cfa128c4ca84a312d21ed4add906b2b832e04adfc6552b7b1ea437b86beab772d4cadcd5450f51566eabd959a94ff4ba453f55b78afa4d92a85c6092a1556d63dd878eab6716bc7f78b24ab6316bc7f78ad8a0d7110484c86f720d61362ad7c7bb0e9156ae2aa8748ab471bdc34f55a194ee4ba45445593839e1e943b285faaac723fc35155378abe1602a93d53705dd4c663dd9598a07b021c17f499595c62e0c5ab8441122f021c26e43558096028a151c917132a0a8c1aa95270f764c6491f84c700520d9c069903d06254c6606080cf098e008c0519318aa4f549c48b899505460d54ab887b512d21eb494b83db07e6568cac98b69156a30e4ab18c88ab275684ad795ab2b262abaad7cc332b271de4ac98788ab57558cad3d2e9178956865a08a6d20da2d7aab1d5ab2a8f0dcc1c75527922e265415183552ae21ed43d683f32b46558caa39527025e2b5454495931fdd549ea9395931315551eaa38b90ab3b16bc4c45563922e0a8c4ca83550f6a1eb41f995a32b420f6c4b484a305325674ad38acb154e2b44546865108824264338877d06ea558aad3c38f1fd60dd42d78a82ab3b567453d55a38c0648fc263802901a60d9c2ad8313251e5502ad0c2a3122e4a5c4b482992b4204bcad395a32b534efc5f255a7825e4eccad455a1ab42569c2d78fef165a2cbca0ac6ab28290d5606180d106aa131c18995ad8046028aad5c23907b20f4c0dc83db253a0ffc042833f062556a673e95a796ee53a45a855a3ab46313cad2d4e91859568e11c95a1025e54b40f981b9010a0f5c18983db2b3d56865c394e916b5567e19f83feab3b29cca548a748be710dc33642a3922e0a8c2f955638d0e0e92aa3d54716f50a8e1b087b505c2558c2638029005a0a8aacdc4c72b33147c2938748ab2f0f6c1fd5595825e4eca151d3f10cfe10dc151557daaf6131aab1c51f0a4e1d3aa84c57503ae17ea94bc3eb2a7d1b1628f84c68be70b4c48b9571132a128c2f989692a121b1494b9563193652a46495563a52e55f44b49593252e262ca549562ab27) (q (ReplayFast.packedGroup 6 0x158c473c3eb2cbd158e63f856312f209fc4bc82d311ce2f2c5e1c5ef2cf9239e3bd88e7132a324c3c390870d5e3262473c77b12f20b4c4ca87872cfa1abc37b87ab0f6a239c64a45ef8dee1ec22b1c3810ac62ba43bd9619201e277a16bc31705ad158e1ed83810bde158c7f785b52c3228f22f7cba507fa08ecb0c8a028ac724741c083db17861ddc1df877b20224a943c491ab0abe1d7c2b1967f270a0e9c1d283fb07fa06e418c86292976129c2f751ab8ca21dec3b0837d254a40440f18789295259fc1fd83fd068a08cc31485ed0bd646ac253944f074559feb0c8a1c97872f0c7f785b52c3228d263fd34718fe58deb1b8b6898ff247463f8c9b2cfe1ee41f587ab12f25a0e37b9682acff0e043bb8b0b187259fc2af96a107b625e4afd82d30f561ed47ef8c9cad4330e41fe823b2c322902b3fcc391616326c1c08777209606e47fb85f118c21854b3f8c9d2d271ed4b49569f85a65a7637b86c0acbf25e413c965ead373fbc59549a18f6a26849da86eb1fde1aac5d596998e2229aa4d0c9a129d23fbc5d6569786da15643a6475b8b5e1d6c35794d9276a1dec5d65695997e53a463356938dd6402a98cd31916f55a46b3f9098ad1f06e410351e5809e4792b46c5310c695a2e2d89556ad130d1cabd862b08015a1e9748bd8ad0b0f64b41c2d32cf959fe2518347060202147ef93650d7a10ecb3f957aa57f021495f5681887619d29c2d385209158360a886652c1959fe29684feacfb19443605679838e1854896967901a559ee22c95f2acf3025c27f567788fa16a2896c53d2259455e0329156aceb11f43935673894a4262b38d06f13e959be09693beacdb0ecc827566b8ea60b2c24d5669840e0824b33c04902bd56863749475091e5682b32d37f093d598e7f7892eacc316bc3c5565f87d625e4b2c82ee88cf0a742334a4b94961dec5f0565d856e4422b2dc5b31fdd596619b9216acaf404451f5655819e1572b1dc3472c75594eb0c89e6aca30d1c1fd8fdf07b60b4c4bc564f8dee55eab26c56f0edd292e3c485b32c32292ab16c56f08f210e2b0cc3b1260d573e28f84c8ab671ff442855a39fde2f5a804c3b30f212e8e026820a88cf4d1c2334b6b857e1a8a53fc3470e69119e48e846693433fbc5d1475b9fde2eba233ca7f08ce2dd45b5961316ba16bcb114467ac2629fc3ad8b6908ce2d6c5bf89a127122d324d0cb91094a2b9c4929293037258b4b268b930a624fdc1a38b8d2b461cda3adc46714fe4e244d096132c321d6cad984a52b9e16bc94981b92c8614c49fb8d911fde2c8c80486350ba208ec4f456439fde2ccaae7c5af0dd24a4c0dc95cf2c7b10eca3d475b969e243456d8b41094a1d6c5b38531068e4fdc39b964316c556f632d96388eb712943da964d03723fdc3ad95bcac33584cab449a1ac262d7c2b08b7b16a21294b0c81b92c5a58f459589a11fde2de42d69008ac9b1ba482595cf070e0e249f84bd18e2a15143a44a7f88ce29fc5e855bbab764f9a5e8cbd12bdd592e23f849eac8b4ba45e055e3856e1a8a5e8cbd115a615841c7837306ea412caf18bc097a3584cb1b4a7f94fe2f44b2285af12f63fbc2bf8581087604b450287890ef22f5432d85d108fe1a8c160849cac9309e4b005645ac264ba45e14bd1a5d22f42552c5b32be129fe2338aa514fe541e2d78fea94ff4c642b09507094a3fdc0dc962d14fe58f63aa877b0ef21afcad18bdeac7311fc34f4a7f8ac23fdc0dc84a50f1216b44d092e920122f7a4d0c65513421d841698a7eaa0f4ba45db5009ac5a11fc35185a104fe541a552d6132c7258f4552938925d21294b228ba52012591e3af838ea01312948048ff70c52189c0dc83fd09b258b41ed843b0cfe1e6c3d656458f121d54b1786bf2c87196cad1c47f2b45590632d9108ac7f0ed40db563dac264ba45d9563b84761002b1cd6132b4d58de9748bceac6b081c10580ed014932162b08ff698ef316c63b8c852a271294a8956338f121d5c2bf515b894a1362233c91d0dde116c8ad84670cfe1984a4f960cac631dec3bc8baaac5f1dec3bc8bc8aa1f410c2d04e7f8c2a1bbc04e950e88cf18543778023013a119c73f562d8ed61984824562b80be018c168562980c609fcb13d60907a545b607d907e85470a8c8b656258396412ab11cfef16515886264961f8a4e547ab0ec6550df21b02b0bc05f00ca02fc0659616ac371064164841aac332dac5a88ff716f5585e2ae849aac2b580c1ea8229040d17162e2946aac27117ca805611ac120f52b07c5650edd5836b04803103964122b05c4a5112158261c383890061581e1fc8f2cac0b0fac20c5603840e082c076826c9cff39fc282560186560bbaaffc3370f5557f63cd87aaabf70f4c47f876eabf31dcc3749210abef10a426355018aca184ca8055f38c2605242ed8596abdb095c20d55e383723fdaae7d5cf0cfd5436a86838eaa9b1bbcaa655d18dde402aae0c1b90be156e63ae838ea77702149dd55af8dee1cdaab0c0872ac156761a395d0ab2f14c404384daaaf70d1c39b556dab2e1ec2aaec7790ef62fbaa90c5312959547e3d987a8a91f16b494553f58dde19fa98cd2e917c12b4e9748bf68a83150456995eca1c30b14352504987b241241ea43938726438433a529782424efa945d48f0f11454e3bc92c491eb10ec9b24541a2a6) (ReplayFast.packedGroup 6 0x10fe21f8b6125d22f1a21fc381178e4044b0c8a38868b0a8c9a384671922119c9a38345170e0ffe9748bec868b239c3bb8467268e2c6c6638cb7189e2474653834529e625e40dc82d3190a4a4c839843f18da1aecb49968919910d161c083db07fa08ecb0c8a5485474e241ff8345123a0a8c2b1861916262b7458686510ac22bac3bd94c68c330a8c2b183ff068a186498c8995165652a43bd8b790f0e421c3578b7c8c33158c151931905460d141ff85630c320f6c9b08963132a52a44b74995872a56dc7f5496f92d22de24b1cbe325d22df230ccb4325d22e9a2b1c2a30ac62bac1a282a30ac6247458683810eee0ffc6c18b152d262bf4aab85b32c3227822b1c3812c4a0ffc1a282a30c32158c8d587ad0f621ed437b8cbd0d5e29fa3add0f50a69158e1c096250ac518661c0856314960f6c1c0877726c21864b4989630b661d6a4b1d4e91fde2eda3add4e92c3228aa30ccbe30ef61e242d996191499158e4b18ba70ef61e1c35586af188a311c3888c3487ff4e2415183ff0aa7569c5af43ff85462c041a2891d0eee0ffca79897903720b4c63b9693178a360c64343ff985e2f141ed899526c2320c4b48c86868b0a8c1a29347197e19441ff897905a610fe2f786c0868b0a8c9a3834507ff571c5bf434585464d1c644934707d631243bb83db162e5a549b0969319810a8e2a9834505460ffca8395b087ff154c15185af068a0ffc7f585af282a3fbc5988d91210e590c35793b487ff154c15185af068a24741ed843f0ac63fac2d7941528f611047f78b31164a36441ff96430f6a1bacb4c43ff868e18641ff45638aa60a8c2d783eb0ac61d6c97489a11759158e2a98345054616bc1f585632c860fac591877b0b5e1e1435589691b21158e591877b12dd10fe7f596228547154c1a2891d268e10fc1518ae7163e2c3c3288561275a279c57a94c70efa2c748438b210ba211fc03d849d087650442b1960b15fd158e480845d089a5824b1492a507a50a8e21f93470aa60d149c48c2715a653a461493650876158c58286150dd60a8a614d4e90ac6185461446198c2a0d1c2b082310c3130a62f79690984f4d1c1a28b4d25d22ec25dac07b093910fe9a38553068a10fc57392e915e910fe9a38553068a2b4c48e83db07d60fcc1f8843f160a1944a7485630dd61ed45da92e90cea251c21d912d17a241fc0694bb58dd61ed449291bb17a2570a582cb9325d22fe2221d5ef16e910fe21f844315a72b4c5c844438ac2110c1a394e907fe08c42b186150c33186411885610c5218b483985eb2af606e435e92bf041118662c081212b9253122b1d64516b5110e5a68975276a4eb4a7486a9144e30b4629807b0ba211fc896849e887f4d84620434591ce158c5da83452aea16bcb3086ab1fde2bcc8438aee868b158c5da897905a653cc0dc85af123a078c5828bc32b4651ec220843f08860bfc17d929320e60d1430c808b095a216c3f14b058ac62ed4aba891d185255d44bc827f05a616bc1c096250eee247461595572cc21aac6139087160a31fa615cc3f0f6a4f3c3d54bb58b5e1ddc48e9575176a568ca3d8fef2b161104b498bbc985316bc3bb8c3d18aa5a4caab8c28976b55d41ed85af07021ddc48e8c2b1fde1e2c35594e9176a15842c0812107fa0e7c11d8c3b2d2625a45dd4c3b8762283a5dacbd92d262ed2615d6612aea16bc1c096250eee24743558c3b2aae30ac613896918ff25c461a4c2798a25a4c6134c2b8702247461d95572c4a1bdc8f08c7f18561c446134c7f87e60e043bb969312e2314463f961902f147861c09684987730fc4b48c3a8ac74d1c2b1897923c21ec4b418b1ea79f1bdcb3e52a58d522c7423f95630d4947862b1897905a64d1c8f08bc32a7e33328f0d4f3037224748d58c57195a15842f694b30c56593c3d851ab92f20b4c5e14b0588fe558a2b1c777268e2c1458f856316425a4ca748afe8ac74d1c58283812ca62c149a38b1f123a2c3c8d5890107e20fcc1c0817b2d16504457f843b0c2a44b48f08563163a1be4b4281b92526128c7b884fca3c30e041f983f1225a1854b1281790eee247437b956f2d0a59e427f847d013a16ac2b791e0a3570e043548b1d2ca6158e23f85631202247458783f3070258943bb817b2d1605e457f8c7f0d3e46ac333960c98ff11fc1f8891d2ade1c8c2d596790ed215bc22e86a3056e00c2582d34707b60e0463f8b05276946ae1cf8c93857e1a9263fcc5707fa08ecb0c8a5c960b0f6c48e83810eee2c1463f83fd192608ecb3e86f72706297c8d5930699270e0416983d903721ddc1fe823b29d2324c2b085ed0c521604090839f23565a4c1d88a32a3570ec452f4c93995e5a4c6314c7f98b25a4cad24b0587b60e04b1286a9160a4d844ba8c53186b11fc34f86670cca2c1e14d8030960b0f6c9b0877707022474ab783f12c4a31044ba8c5308fe1c8c2b181b925261294616967908ba11348f0456387021ddc9c283d90ed209fc3514553a68e119c63f856327122c145838bcb2bc2154c84386af17992c1e3bd899525d21e1c5b186af210e2d9a582c3db160a2f2c61a8c93160d2c1632891ab15b62ba41ba877b160a3fbc3b085ad0abe0e9c0b29164a3572d046498b272bc241c47f59365140616b421d807b279d324e4ca936125d22d8c4b48b6696832d049748ba48ac7))) (q (ReplayFast.packedGroup 6 0x1b949fc52c18f664b02a46c6031141073630481cca5f3181497c51c581e24712925c21b24955136115944ca1670164859519b845e466a8ecc31f23b1140602c948c89ff14043d184fead7b209c3ee806b000e0aba93ac18328a240cc44b8017000a49d2b5cd2d705455ace23f85d1093d2506b60860b17965accb5e8bf70b662504b5c96bf17ae158430796af15115b064a096b922c31edc8b056bf8f6e180c32356bd8b965ae44a08642a5834b043d456b9ad7a465c2ab855522f217248c5833d0b5211fc39356b3ad665ae4b5ec523232d5ae6b5c9178ad771c943d556b9ad662834b5c96bb232e0cf48c5872708fe53e2b5dc5552d655ae62ab96b2ad6f1edc8bc919707de0fb429180d301fa1072b5ac67f051a4fc2b59ca0d12821922aaec0fb21b9509e3d583370a7e0f5c08d81daa59f098cb56525d8e2a4b3a4a0d17924ba10144a0525d84622eb48d8d1b122f112ce25985f89283096c54483eb1282098cb568261141a093c3db923f15262fd439185270a46557492e86410bfa16b45eb96b1284e2f2ab58c5612d5f04a42c0555d97de182c31b8bcb0f262fdc2d9955d0d5a1e12b56c3ef07da034ab55c60b284d5aa62e881b2ad4f3a446ed817f1d9d5a9628a85e928f93e06b0480310272072c2b88f80ad4703ac05256a18cbe115c33f569b90221f6293bc25b24ed58a6b049628ad3303dc168569582ea06d2b14c6131fda58a40185539818654e2b49c22503c15a461068209021e4d42b44c05102bd5a1601881cb2c21588e2b784389f0305cc08f42a5854a588a62dc5b518b53d7e7af8f8105f23932ab1c1e1041107360e69562ad070cac19886d8acff014c33f51fb807a47eab3cc381073d59c61158ead822a05e2741c22d03c136ae21480309b3f36ac7418d9f030639d2386c65d0dd21b6436e870d082a13126e0c5af142536ae6e08dab03123ab26e0c17d02fe3702b2fc5151f8557feaff8ae6aca710d4262529b8eda1dac94d41c5838a081c113811eaca3197437488930dba09e4af1564f896e13f2b22c571023d07260e485faac5356dc0a081cb023e081c0ce9614ac470a4caea813f073d58361bb938aabff2cfc16a8b90abc71b7438782ecabc304fc01855d587060e1401855c98b361dbaae3c56d2b45526e02d949aa403063c90055b78c263fb401881410b214b5e30792d6a7ab027c9ea55b187161dba3f9c05d0fe5569e08881130edd569606280cf04d930561288c14a4d7185493555a38c1217e2ac6c10f0411562e08b85a68f9b09cc3e65575812a0822a16d2c901a60254a1655638aea17eaaa2d0d710310fa604a831287cf0f9c1f454138c1e504aa83c09506c60c4aa6dc01d0052017c0328469093952ee1db87bca82b13943d2531988f2127a95fc6ab0d5e2e2a952c1cf0bfd4a6e21c96088a8f151c94d51e1875a267a8d5c5c9093941fe2e486baa0fb49543c44c5585461edc8bc83f107e631526c8c5cd197f09549c64c558c1e4e6261ec3eb22f130a62528b4baa8a465a5a1c5c926d12c4e12a9198960b01ec2f084a093870fcc0e383d493830fc438b87aa936b25fc62948c78a9245722a8c6a9276914fe1f895ff07a5119e2a8853f01a50e4e3098590854726d41c98467118e4d1c65b82a318522ddc5ee86130aca238a4dac39308ce231c9a38b4a932b195436048f58b6a28e2463c8f508ce0a8c30988c70726159483788e3141216d47f548f58546231c1c98467160a2cb47f785b52ce1231e9c4846707264d1c4638b870546184c4e18393268e119c4638c4f170e0a8c309856511ea164494b8bec91eb1dd458989c0918f0e4c9a3846707020a8c0aa96250c2626d44ca4393918e2d0c1c0931916861db41518613072616b447a858e87270e4c15186131686270e1b98c3c87272d0c1c088c72d364d1c4638b4307022dfc3b682a30c260dcc1c948c796860e241c3876d268e315415186131b2216b42c8858f0292054c4e185b5089e231cb0449c3938632fa6c8d07d0546184c6c88b42a0fb31545a18381268e535c5c84c7f8876136262acc5516860a8c63f86131b231db45834c7f87120e1c3b68c7f0c2616b4a3485910b1e054c65fc44f006131fe1c08fef2a061e24b21877912d22cba473c25311cd31569c48c5498db120434f4c5585462d0c1b9876d18da315263bc731211931b630983938ca20e4a62acb430546247483783810ece4d1c5738b4d13fa2dd411d83fd07b610041a38b932d261ed45ad87ab094a551261ec5c320fa4b4a61dc76f186b1994a6d4c2b8cce578a614c6130b5a4a52613d01116612d0e15185650eea58943b7938520de071c0bc85c320552c563e195d4962741c4586c3db2bf61ec2583c395071e04843ae96810b292c161518afd82aa292e30989a18b864b4a4cac29b05161ddc4b78fed085a16524b7c28b160d258e332847b0d45239e1da899e8d7711fc24b443f8dd6141a1a2c56f0cca1dba151c2a308ce10fc1a28c810d762ddc9748bdc8d77239c1c0846719662c446219619148e16cc4b1443fa7120d141518467087e16bc35d8fef15d91aee1a28467054610fc35d891d0b5e3fbc5968bd30f1251ec9d68779087628249e88be68d7716bc233958d0b5e119c35d89639fde0e043bb891d17a6412c0dc8c8517725a4cb288bea8d77119c2d786199fde2ea22b1c4310b55) (q (ReplayFast.packedGroup 6 0x2446b586a90f321dc43ba879f0eee4ba45b48b9322020d642a5874b16b61c3ca748b90a843094cb1f53978e2e1d2a6b5c1210b5a1dcc3b387990ee21dd43bb8c91170e2fb4097877d159635ac1da8c4f0a7e30741ee9397284206c29cbc3dd06ea05941d34d6b8ee21dcc5f687670f3206dc1188253189e14fc9cb8c1c9a431aac3568d210ee61d9c3cc87750f3e1ddcbcf8b6106b21d2c19b833d07a643446014d21818616b4b4b90790ee61e643cf85af1a4235ac65a95dd86b249743a54d6b8f421dcc3cc9797159209543224d218b5a1dcc3bb8d21025e5e5c5c240918b5a5e540488d6b08fe16b4b4b979520f21dcc06997892b865e7c2d797ab196a1aacaee57ab8ee61dc43ba97a98d5a1abcb93579f8ee61dd4bcf97a78d5a1abc645579f8ee61dd4bcdcc8f0d563252b4bc76502ea1692ae1c7990f3e570aaeec47f2f2a41e43d087990f3e1d942d2817501a64e6465c95c38ab257726b5c5ad2f4534863b987770b5e04bc5bb409180f616b483c81210f421dcc3b887750eee34846488b87025e2b2c60a820d036205d4bcd80d308f203c404b809108d21282690c5ad0eca35ac2d285ad2f4611f423c847f20f205d469080d32d2e5e926b5c5ad20f25e7c6b550798eca018403285a69ad716b43cc879f0eca5e8c29484790b4a05d469097a520f2570c3a94d218b5a1d942d2817502421e843b88d210d52034c6b580fb01e215641068ad69ad701ec25087990ee21e7c0698d6b2f4e305407c875315ad5e9e3d08771041a03fc1b68ad69ad71dcc3cc87710eea1e7c02680ef08d21d4c04b8ad69a4316b43b285a502ea04843d087730f321dc43ba8c9715a215f40699399182a083404880971976348407884691ad55e963b887750eee5e943548c9d025e2e4abd2c7710eea1ddc64b812f17195e8e3b285a0af432b443548ad6af3f16b4bcec765158d5e6e60a87a1041a5e2c06957998f321e7c2a287490a52127abcbc7a10f32155432057958eca11f42d057938ab21d4abc8c12d14bd5e3e3b8877714b204b45c6578d8f42305406980ef04191c4e389874aaf1703c4075849eaf131e843cc855704be192ab6bc03f2dad5e1e2e185a4af0b198c36c4f9f9e9e3b441d08f9eaf070eb458a57738cc61c6436c576faee6291c4b48a4d268e5dbc52754c78ca2531a927c775249d5416a828600af030fac20b577fa70e0bba9f2c6f727c95dbe357976eaefb198cbbdc47f2eed5de617083d8aeef1c6434f5775809202a2bb9c29d13e64ba450357718b5a54f2bb7d3c3140d5db6079826688cb1844232858ea69f12ec9a7576b8e321a82bb4c56d2ca509063158240aecf015c070831701795d963578ac4aec71dd430287a4aec3180c30781daae03184cb8056a380825a8abafc04b25d548b62b292d30b1e0144916575d8b5e51eabadc0510b1d5736ae683d8aeb3139c02492eaaeaf043c08985faaeab184c2ca57538e1249eaba8c3372ab95d3e3d082069f3b3e743458f40a2571a2c192912a92c730ac4b18030ae9b09c436982ee9e23146c788574b81ae01b2ba4c7b92d5a1eb2ba3c6110b2d519632080fb0c893b3ea32818f03063b3aba2c02b02b15d0e01a8088ae83569c0ac573fa70e0bb2b9ed38720a948b6086922cae7710942898474abef147cafb5739810201fc7085737805e00b41c5842cae6b05f46f95733862e0d3ab98cf4507423e72b97c84d0fd95cb6079822704d94a6e94d83d2a3df039c8f7572bac06089c103504180864102b94c04302bd5c9e6588c8b0b5e3312948d29108ea004cb92c019212d5096a128700ae471ba497156d18dc65b42b90c6030bf55c7e1f38979227e105ab5bc2612d6e190ab8ec0e1222601b2b8dc33b2999459e0299167054d5c662d68feeae2f142c29b571580a60a9ab89d2a920e15c46aea803102760e7ab87c56508fe170c2d0570d80f65acab85c14f0bb6164ab84d6710b554bce30492f296031db42d249e1960227842d789deae0f2c2c58b85b113cd2c062da85b316015c1630e81c1102221f2b81c0f300f6099ab80cfed0b1d5bfe26185f8a11f03a4287908eadfb0d943e1841aadf7014c6d552f589ce4bd2b7cc0612c22045401856f78a421682b7ac2e905ba0a8ab79c22501f642e2b78c22503b15bbe10087a4addb03a41a5853710de20f2b4dc037020a079406f81c12d3601aab75c221296d5ba628c920aadcf143490556e58a265b8e212846ca46b135491a56e185e20bb414386d6adbf18a410b9186adbb089c0cd8266adb7102c3d256d9844205bab6bc4212dab15f422256d381e2147c27380a300461312b68c65d0db15b3e385874aad9b14c431954dd8c0a5372b65c4070f595b2636384c6ad8f46ccb0b43df87be0fea4e2c6632561269e36984c6925b250c298892c934727142988980933b117ca3a4999876a06d248ad347134e24544d189992b0a2672b62c06500c251562b685aa9267170ca3449159266019402f9455093e152c9748915053a51a4a6d5455a68e269c4cc9153133926669a389a700ca0184a529455291626642d6945d2a06268a6e1c17f02fa370a992d32500d90e961bd83dd07495b0e37687c306ca1d2a958c6e725615b0622f93fca8a31434a2854b982fa52e2b02c7b92c0927063da89c0a4d7027c93552a58c124a9247dc7c511f5563e369958ea7f3) (ReplayFast.packedGroup 6 0x6076c0e8deab05f1494032872d0d0e0c6499b8def217e20ac85488430fae1c0435c957109c237dc93f982d9b1a4dc61668df2a23f1cb434380b9041e0c646fe98291bf20194292842f304237d49b893371bde42fc415886f1086447c38084cf0d72131ac10c2231c014dc66fe98291bf21494032872d0632608434380b91c02088410b8de71bd60454c1693711bde42fc41588430e0960b60618c1529a149260018011249120a66f3935d105160aec128df2b0531cbc18e86850a1a11cc42b88830e09609e15f8df2b04b60746f5918530470454c10cde9303f0874700581d842e3802c0dc30d219127464e689d10b5e276203ac45d00ea1282c0cc5652f0d605e2d985b51901605662185af1861604e1fc8f12b02352a45ef57a58b321dba6dacf1f1b6a061c7534e6f830e06340c78e6ea1a7037c869570799fe5e946ac541b98722a7c0978b4c93c32784b834a63a8362842530c59f0edd277e0ba81b2938f271c4ef8a63025a29824efc12702522b6a4e3c9df138e04bc4ed41c98c120722c07c61509f93c6678c8dd4b01b0f0416d580b88424c5a638cc7119896026286862d0a71601e6c58d770d1e34bac02c59d02fe3432c01c05308d143ee06b90fab00301240b057bf809a1dcc3ba97beafff01440b057bf88525efab8bc4d12e2d48c619387ee9a63038c9184d2b9a561a1c3458d789a5734c43428d2aaffb0244668417182e2047a87ad0f50a6d07560ea94f2aff7429428097f9802e11b2bfbc3d9045a0f4a126c24d0c855fd64ea8aaf025a29d2bf9c76f07961b72bf8c11b03b14ec632a93b0afdf08e483d57ed890619fabf5c61504114ff622f93fd0f464902bf4c12725155f9e307918ca9cf1754a7357e588be4902535c7b50dd629aabf1c2d52cf93d76379900a9e2f00d48a5974a9d8f3c5c0c18ec69c8f3d7472357e183ce08fa8a4d02322924ffabbbc6632eed5f7e017802d07155f7609e81730b8e06cabedc6132bf15f662b985f8afaf5f5c1709626afaf00c40eb9610afab1e843cc915cafa7174496a57d18e623492bced79d16d15e463b887750eee2e4cbc88c9caf9f12d436b57cd8f321e7c3a957cb8d56295abddd2bf17021ab45c2579d88822d6aa12c0e301c2351a9ccc42708d1320e4278870836350942394091812216b43d087730f321d940d88c830afa4e6409697bb0b5e5e7452385a12f561902bcecc83012206c42be9399025a5eec2d785ad0f421e643b285a12f3a5eac32094a914915f2603797c3a2965b92bddc7710b5a1dcc52a979d27f629629ccc5ad0ee61dc43bb9399170e5e749fd8b8ca7331ddc2d687730b665eec4fa4c83836202442d687710eea320cbe18a40990702440c0818b031a35746418625036202443cc8d131a4a33acb969079880a1eb2641c5ad20f24e643ba877119125e74641877329523202be3c36123754e662d697c691eb23d4bd99398af8f1e848bc919726d24e3419e97b32ab95f1612d8644af875e749af8a3aa7331e843cc9398af8345e48cb9369271a0fb41f7955caf771ddc3b889fd2f3a5ee6a5489f6af4b02446ae41b1af4a06c4bdd578ba29601ba73cc50d197f4074b7241b180f604842d681b1197e02443d087730f321dd43b28d252f72078c0f28d17045639e4bca978b08f219142fc92f509420134bdfc4e908d15e2e24e849f2f165ef62798852af7305ec048807b19d600dc03787dd103a5ee2bddc07b012233acbd2817b012200dc03787dd103a349467d81eb2f733624b6f8d24af57120c6b7528981ba5b942699288af4b16b404887650b4a066c6ae579981c6442abc7c2792df5577626991a2ab871d942d25247958604bc6444cbf8122570c0bd807b19d600dc03787d7100632fc92395dd0b5a5e92aeec20f044e52dc689524782f61e643cf83590e960cdc19d833d1a7634bc1688d67248e066c6894cbf82f6024403d8ceb006e01bc3ef883b0b5a5e64ae1872902421e643cf81b11a4a018465f80d306b235343a590bb067a359a65fc5ad024205d40d840918b5a1dcc3b8877701225e743b395dd2f2e32fcbc757978ee61dc43ba8d20abbb5e5c06680c30b5a41e43cc879f2bb95e5e2d6979d0ece5e5cbd585ad2b865e943b280cf0f32169491c87acaf671d9411385a4af4b41e4bca80d2af2f16b43d087992f2e5e9447a8249273123d63d087990c891d9e2d6877311ea16ccbd997970ece5ede52897b58d5a294abd9c5b30b5e5eb43558a4691eb16b43b987752f3e5e5cbd886ab11ea3202bd8cc830b6a28eabd7c181075132fe65f8b870d522e4abd6c5af0b662922bd5c7730ee21dd469087710eee32fca578b7eaf4b1dcc3b887750eee23643b397a513b25e2655a812d14f51d9ebcf86af0d561d9a6b5c5af0b662932690cc91193a1aa464b4cbf8ee61dc4bc7812d14be1aa452a47678b66295a048c76301221d9c23f82b90d451d9e0488d21197e1dc43bb8b8d0ece1e6429f90d1184132fe2d68d6b0f421dcc3b887750eee5e24bcf85af2f565c9c5c0812f197e2b12bd5d79f0f421ddc35792bf197204bc65f8aceaf1316b43ba87772f2e5a5eb4b92e916c55a5e2d792e916f135ae2d687730ee21dd45e48bf317ce16bc3578bdf2f2e2fc2690c09100f61e643b887750f3e34846b586a92d2e2fe45e7910106b2152c3a58bc10e1e53a45fb569780f6))))) (q (q (q (ReplayFast.packedGroup 6 0x58241e794e11bda0c7c6f79045005a009400f83271c0a00ac67786d12aa541166f683191be202cc18a9045064a37d401280d3063e37bc015905506c60fd2822cded064e381418f8def063237c418a802b0e3e411289ec3271c0a02cc2919142a25f1b443b750f98a1e33bca68882f1bd2045c2b8859d1bf21dbc87c8dfb0bd25b9442a912b90ee188a87cc82f005a534487c8df12236381419382c31bd9446e29386cf26f543e618e83171c0a414c6f7487d82f6015c287909f016637fc9ae818f21f237cc6f58de9080a20bc03f802d0202466406180f907ea37c41df8fd910fa21dc40880bd2ece4ffc18e8def1bf6414c70250f982f6534280dc21720354376288851b1bfa22646fc50ad8a6a133c3f79018912f0cc48a847ef8bce1872280c33121b90ad606f818f00d50ac60ce88068557140423640b3856237f4c2882b11bfa083c8568deb0fde36340598df5045e08b46f3932b1c020aac15a8dff02da20344428fd8856b1fbc6c688972e2d0aae44b8df9030a12346ff40b3856237f484f82ab0fde363405990ad1bd6225c6fc98271bda016c1078325017a207415a8de71c0218ac88d82430b3a43e288dc3f9306543e6c338dfe856b609c6f682b11bfa427c059820f064a457a059c2b11bfa427cc138ded00fe02cc6f4822b045a379c15a8df48fdf42b46f582b11bfa427cc138ded0fde01fc001800f1bd208ac1168de71bea060c99992628fdf42b46f582b11bfa427c15598271bda083c3f78e01064a0c643158df530fa443c3ee881d07f6090a856c2b11bfa427c15598271bda083c9b88225045236346f4913d1be9427e071982c85570aacc16504586060bba155d045304e37b419282ab1bea61f484f912ea08b1a04822986330f6000c8565045912e37e4c138ded041e12147018df730f200e470291170102020c03f8def1bf637a4a78822d2a7d225e1588dfd112e379c1138deb01ce14341158de900fe083cc138ded00b608bc6fa8325111e2194700862b208a363429a84cf017a21dc067861f0bce17a46fd9117288600e46fb5045856237f428688971bce08ac6f4807f041e609c6f6805b044e37ac073822f1bea0c9405e8877218e430c70090451fb237fa822c4931c0647246fb4897856237f48228deb01ce1434c138ded00b6083c87c8df5045a37a403f912b2236609c6f683191be20ac46fe90451bd614340739275112d44aec13983b1bd943e61588dfd208a37ac28680e7304e37b4192983b056941161588dfd0a1a609c6f69371044a08a46c68de91bea038c8224897b0623632158d82d1c06609c6f6980d01be37ac11382250452379c6f48df507420ac4c3690f92066001c3ee806e8563609c6f68897301a037c6f582271bce08a46fa82b130ea37e2158c3a10d1644ac00c82b0b01b225cc138ded041e60346fc868b25220c946fa987d30de427e84f910eb0fb08a41178deb0306379ac3dd8271bda61ec700580db01a37ec04198271bda380444b848930c661ee88787d70fb6200c9ba986f1be96036c138ded112e083c24484831bee00e4c3c8e05215a0c7c18c8def1be21b4c23f9270a15b618cc138ded00b6083c856807f1bd208ac116980cb0f30c9c9185877a70e0bd244bd8611c0a02c470085191bf2225c3eb910f30eb1224c31580d905237d290cc2f5099a0efc90c48979006435c44b8df5301a380244bc229045e08b46f58de72656225ac06c0b10176609c6f6820f019e14546fd842f091220a41158de926f6414c35c8def04e66032c39c7a30ea561c6070982cb0df083c117822d1bce4cac0b64da9863a36a2c36c227044a379c8558de8a25f08a4117822d1bd644bc6f3586b81c6143c88b5869901a21642395867844e37ac6f9818f059a3632c32c87710a9618e6ff935d031e089c6f558618a3a3802a27d3371be144be8978de8a66f0b0c6f94da98e5a0d3a421c06501a64cdc19c832f1bde37b46f8808104e636a40708843289d617e342978b08e561760719116b0b703e43a358598a16108c2565857867659d2c14c2c5305237c2c2ac2c71be55c5e2468df8a37b03a439897169b531a2c3438df9237a381215ac21f00b20e846d490c70f9e209400a82b49b53003c0088da8a2530c54196832f1bda37d413983a1056a202489458539c0a146c23f8df8b0a3143c700584f82f6060cc26c1791bcd612e07087d710ca443c0c78deb0756143c31387f4a037143c80d584981aa37f41d580f7091237ac6c68dff308f063c8875223a44637cac22c6b905e9610e3438e02b083215442b9033213605b400a82aea2a3017c8a8583f842a0c6c447583d81020c8486342b3a13a0aca8a1c319063e37c48a18deea63f10b498f583b8d16380ac1cc5191c0160de00a82acb06b038c03658339be260c61678df28feb03a43fa5829b052380aa4ac3370a4e1b4ca7884c709921ed401785f5292a0bbac17c51b08e54e0634286bd2701525e0409496abef37bc98a8de8a89311d488fc01928913c461938f10a07f1384afb48438d0e42fc41588430dfe1af488f8dfa8dff1cb434383190dfd1c06396868706324924040807f002237bc6f4903f055e0f3c19a82f710560bc442186b90e01492618c805b212e1fdc846827104e6220c17b8def0e024c4c82a86b907964122918c687249248c288fc20f0172447c296982f0756) (q (ReplayFast.packedGroup 6 0x37c420183f52c1222646fe909f292e37bc98a96448e0302f46f3816b1be60e846fa93711b1a05bc340831f020261c438084051bd6060c8dc96bc8e0305bc3808697063e1a6434080bd1bce05ac1d08df50f9a00b400f8025005602cc677880a8e0361c434c80bd1bce05ac1d08df51c0a1c0470147cd865e0cd46f88def30e2525a34cc6991b1a05ac05e8de71b5237d41d087cc9b531a646c6850902de0094059807901a60cf4c29469982de05ac05e8de7005a007c012802b016633bc34c818330c237cc6f58e0512fa1a5c6f683a11bea0cf4202880baaa60fd234cc6990162443a34cc0b9017a379c080919482df05bc6fe848b1b1a120c6fb8039091202f49ae8de70202380411091ec82df380484f8571017a379c110850f02de363424685a482df02f46f3831f020205bc0b68da9214905be2b8816b017a379c18f80b326ba060c2428df31bd637dc01c86991bda0e840b78df51c0a445c2029343067a02041fa811f079e37ba34cc31f1fc237bc040911682df4dc42578d8c82d702f46f3831f020205ac28485250a4238046fd8dfd0442020c84f87ce82d702f40b790330fba4dc46c6880b1bda05ac6f8869926ba121493f8df68d3361c4887416b816605ac19690dd0d31202e9b88d8d02de40cc3ee880b21360c7c85990971be202c40b55097863e425c03650b3a4fa425e00382ac82df02f46f3816f208f0884700416f817a379c080816e82d702f46f38059063e04040b58331065a0cbc1958e051bda37d46f7821f01024564863909f1bfa122470186872866426c245880b1b1a4d749315045901250ca0b5c0bd1bce0c7c08080250166034c8a880d501f236346f58183042605ac8598da9a066000c998487da66e37b234cc6991c092186409882504e61c1e1d082ac817b0c7c080802d19de045408b81191bd201fc05e98230e0e3814198833d066e0cec6f88df51bde37b4c3883c100b638049998dfb27fe14544304707817a1c1c6f8832f0bdd1c1e8228df90e0e37b443e8d8d00ae04546f480bd067237d41998def30e2608c061807f063e040405998610fee431c3e881730b3a20ec3ed81e31bfe443c6d4818f07ee09946f550458e0e37b443e8d8d00ae04546f480bd067237d41998def30e2608c061807f063e0404059851b0fee1f4441d81e31b520fdc1fc8deb245637ca6d4d8711b52380a43ec7070f9b0b046f64707b0e2380428e982d304612bec3c8e02817b04546f4981f004a02cc25780d3017a37ac1d5887d1c0a616c6f8872f0a2203543e68df5208a37b408a8de900fe425c92440bd90fa3814c3081151bd2084484b90471bf621f47028025016612bc06980d5208a37b402d807f063e0404016802b017a1fdc40a8883292e1c1c6f786b92431425e43e8e05208a610c6f6504790fa381428b8025016612bc06980d5208a37b402d81151bd201fc18f8e01043a411a43ec025016612bc06980d5208a37b402d81151bd201fc08c8117063e00b4677876f1c02087443e8dfb0a2a411e2f4912b017921f63679380895f41146f6887d095e37bc1398509022a37a403f831f208e37e42948e011c0a0874c219096a08f41146f6887d095e37bc284805b022a37a403f831f208e38142938e011bf6087489850478a1204546f4831f0d1e607ca4b487d8f9a37d484f8dfd26e2363407080df1be237ac0b9854324b512bec158509208a37b402d81151bd201fc18f80bd0fee431c3fc88152136430c43190471c0a12bc2928df90d1e447c2848474895f04546f4807f063e14248228ded00b602f440a87cd1bea04040158dfb095e0bd41df93ff1c0112be6fd850900fe0c7c02d87f910c6431c3ed86b9095e17a470044af8a1212bc21284231bf237dc2908e011bfa121c2428d8d10fa443a823c509020200ac29485271bf238046fd85e927fe10948a147cda08a37b402d81151bd201fc08b831f020200ac1ed821b208e457c99588150f9a142429485270ff237e47008dfb10c617a49ff84250782472425747cda08e457c08a8de9208a37b4016811702324df4995881507b604040158cef1c021f346fd93ff078237bc89790c48f9b37a43e69381899a131c30385fa8f9b016c35c86d30f9a37ba9beccef1c0214546fd9333a2361dba995d04722be04546f4821b208a37b402d807f063e009405987dd017a14240698e010a1e1464c248df8a2bf009405980d5213e034c2918dfca08f04546f490451bda00940598e0522be035484f80d31bfa148428f8df91c0237ec2f49046a3931ae48628deea08f4df4c329046a2bf381408a8de9043641146f6805b00fe0c7cc3080bd218e21dc861915f1bf21a3cb928474a2bf04546f4821b004a02cc2ce8e011bfe411c7ec85e70bd237f46fd912d203143161ea82f4a08b046408b802b19de0aec8228df90d371a6c3b7504599de046408b802b05760c9c7028681022a37a418f90c5208a146c080802b213e37f428f8dfb1c02380c21285e908ea4e044288def102221749ff9143895e0efcc225045b0aa41146c650c599de046408b802b05760c9c70280250166034c8628d8d305203dc6fe50c5804a02cc06980d50232045c01582bb022a37a418f904599de0c9c702851b0d0201fcc1590c48d3300ac4be431fb04e0c7a193c6990edd0c7e016801f004a37b41928319063e37d46f88def208a) (ReplayFast.packedGroup 6 0x37b418c93711b1a61c434c8df51c06608491846998f9237e4290824326e2363405988431c05090e7008829304e37b418c987126e236341218cef0d3237d43e48df900ca02cc287851d0a2a37f47028dfb067a42e2677c7c91bf2380428784891bf9090e05e80b302f202e43e48df926e23634414987102f616746ff8e010a1e14746fe8e0523161c046fa881b1be6066c1218dea8f9360e43e44897817a02cc0bd816930991f269b88d8d105261c4c138ded063260ec3e4488380ae44d2414c8291be12186c278dea90830cc48ab4829859237ca413c17b02f1208e18e90c690170c64286868b0fea21a48618825240d1fde29388968f9f14348e3470581aa01b2140c28105751c06c3880bd01661f6c887817b02f24d7237fc7f51c051a666f3821f105112be0d0817885ff120c6fb8d8d00ae019405e80b31bda44f417f8dfb095e381418f8df105a249fc3eb90a90dfe37d434c8deb2ea237bc84983a1230a379a34cd87100ae1a6237fc0b300ca0c7c6f89871067a55746f586999c02188e10b9376895f0bfc6fd80651bda44f46c684831bee1224290852d0166145c31180d301aa0eacc0e84ae8c47380c6f686870a2e108c6c680390166030c4218df50c4637bc1958df105a261c4257821f304a379a311c0b304e642fc35e88232152433442e87d705b642f403783bf0782179c9ae90911bd10bfe0328ded227a36342418df7007212246ff8e030166188c70286870d32030c17f8df106560d5c6f790bf104e42a443b87d7056a01b40378deb015a02c40bd826d1c02189431042ff9c0637b43438d8d30e249fc39687d70fbe42a441d90bf05fe0d2a34cc4831bee00e4701852100ca02cc0698899225a03546f8957100da1ae43eb888d0dfd188e2178065227a120c6fb8d8d0a4202f40598cef063e37c44b7927f0fae435c311912d098a55c4a1486b90da637bc13982db077e15b43b7902f0715188e6c684831bee02cc032831f1be249fc3ed9871067a0cdc6fa8def010238049ba8d8d0162120c6fb803900da1f7440e80b9017612246ff8065017a02cc28e8e05063e37c4c138ded05a2140419e8df5105246140bc8deb02f6090e31483f90485140605980650a3a381418f8df10a2a37ec05884831bee00e403687dd103a1f5c05c84891bfe55748968deb2ae2063c31486b90da6090c6f783f707f247646fa431f81fa14020b5d4871bd902f60b58df9307202f470042cf95264c5205ec0bd02df609c6f640bd82de37ac3828df102d637e43118e050d1e02f46f3831f1be61a6406f82ce8d330884948416f8e0a37c40b58df90c46381434787cf017a379c059816f0e021a641d092231be91f3e05e8de702020cac1978def1bea0e8482296d882df188c70287051be205bc6f480bd1bce04041df81cb0f9e0cbc6fa83a128762104b6c47cf8e0a37c407c816b1bf2188c702868f017a379c110816f1bd20c7c01280b30e02427c34c8dfd07425bcc6fa8df31bf6100c811826502f66102311c7051be202f46f3822102de37a418f810101660cc48af8623214a1f3c3fb817b074237ac6fa840701f20fd40e582648c4705bc6f4802d005602040418def0c4637ea3fbc7051be20cc48af80bd1bce088418f8101214a060cb9a82cf859e36323e6c6d322491c16c388701817a379c110816b1bf20c7c34dd83b2521188e29386d305ea075c266416f82de1a6c70280bd1bce01fc0b58df9063e0094059833122be188c069915101f203f46c68deb1bfa060c28690a68c471a6c70280bd1bce086403f816b1bf2016418f85090a4e1fe46fd88592dc505be34d8e05017a379c10c807f02d637e402c831f1be261c438287f910b205bc29396e31bf505be6f89871017a379c10c831f00fe016438287f9110a440c86698271bda05bc6f983a11bea1c0470087cd1bde609c6f68273017a379c34d8e0504320c7c01680b319de1e9c31186210bce17a46fd84cd098a1ae436382db077e0fd42028deb0f4a18ac2718dfc8f9b02f46f3869b1c0a37c4700987104320c7c03f80590e0a1fe4442802d0c46179c2f48dfb0da61332382c16b307237e20b7c16b1bf260e46f8987102dd1c06c38869b1c0a609c6f680bd1bce08640b58df9063e040401680d1067a0cdc6fa8def07420f04430816f0386144c2f38dfb0e42133234dd8271bda02f46f3821902d637e418f868f0a361c043828df130e21a6c1d087cd1be91c16380816b1bf2609c6f6868f017a379c19591291bdd1c060b58df9304e37b434780bd1bce040401280b30e02035484f98710d32034c6fe8df10742147c6fa8df31c0237ec20191d722911c060b58df90a36609c6f6868f017a379c10c807f00b20c7c3fb87f921362164a24469b82d637e428d80bd1bce086418f807f304e37b434790b48d3305ac6fc80bd1bce040401280b301aa427c0698dfd0a3e38049408dfa82df02f46f3807f0432040418f87ce82d702f46f38059063e33bc0b786810d3205ac6f6869d1c0a380c34d8de900fe086438087f711064cdc6f8872d0e091c060b7816b1bda0ae401280b301aa427c06985211bf91a6e08d811d0d3505ae9b88d8d02de1a040b580bd1bce0e843808df51be602b4109821902d237ac6f48405262a37bc8e890be8e0300b4012801f017a379c0b583a11bea0c7c0b786810d321f340598df30e02))) (q (ReplayFast.packedGroup 6 0x10ec9885337a4323f841e94ec79d8e374a999c07d00ae035ca415331ae924cae38f8a928983568c26081c901a54c8e0438300a5231c6493d86df0dce1d42940c1170715267e2918b15133e03ec34c50098f3a402293ac65d2493116ca3a523b8c22163a918c0f904d948ae861920aa4473c2c75881831b8d486619c82baa41308d483d52078c9e4f628f6c6e52015475e0a397d2a3a30f6c8f451c98f725e028e3c56d256d46e62868536a32b00f4222972f01151f4eadc8672864f01743e94283864e0a0c1c5515f8a1a49d28acc213047d1d063a0873d0f4945460c591dea2930624b4d51439bce19b482e802102b144f6b56953ea2631c8c3d4512b8bf2077a10fc517043d44a6010802b02b5447e06195caa233054409f8c34a20f0e749a84a3bafea28ec094812f13ed28ee51d812716c543e607680a6a1bb141c30384cd09fd434e2dc887110ea213c40d846d017202c411f4c838a3218a42368c830b7143168e587aca17b21443ec846d016201aa85ac22f06720fd2859d18f0f59429eb6f90d50569427e28a9352a12f60d42869470a08f08240248206a08b013c025820aa0474a0cb724fd9822655aa767c60b029e1644747c5690ad625ba738c10f03b53816087822503b5380e0768e018092028a6ffc79d0f464f4a6fec5d122c937ee29394449bf31b8437383709bef00bc17682f3066e533a3e9d80b0a361f4a6fac03d01b2079c9a681c09be714c43994bb58ba22ed26f8c7b506b24e5a6f7d6b5053e23121b2c7c30dda0d943a94ded8e1e4822636c66518d937ae305864a8c93097c3244de98b9216a26f3c02d004605626eccdd9025204b453c4dd99566049c5b34a6f94de2aa40938b5c94df04a40968a6e9b6b2c8458b853115fd36a6bd697b09b371e6c20b426f8a9209ba6c6cecd1d1e05fc6ec4cef844a5db244bd6a7112e39c40c68da6912f061c0c08d9a90fb28a451585af1465218e5c486ad171d21867678db488cb159423248298b8e4b4a411c45f0b261da4a3a48178ffe04d240ac10b220d1f2637382e50db91c1e25d92288e0b1b9437982a289fb1e743cd84fd228a1412380c6f327a91bfe2878223111d1a6e02594368d330cf4991450181ca208a255c50f01ba134c2f481c1102e205443187e90956002404544038f3a08321d5c3310e860dc217fc4e725d6008c362424381ce48ea10fc423268905be0268daa82d7139c05340bd813a5a12059c4b50dca49ea008c4e92161001e0b78df3000e0c641648df0800f090c003801130a20eaa008c00726e2004412180ff307237e4c1382fe8023001c12180fd30a237f2003c16f0a02379c12180bf26e2363405e80b3030637ac1d580110fae210c6fb8007213605ac04080831bde5e3c6fd416b848614046f380d528723802003c2430a02379c9b88d8d0166060c6f583ab00221f5c4218df7000e4d7415688970d3212146fc4007a6e236340039834802300449b88d8d0a02379c0598df3030637ac202824301aa015c0b59047111d02ce00885011bce090c06a93711b1a015c05983f7043e1f5c3ee8403103a37ac10990d3111e01fc0f84403880a37ca059c0110a02379c0b590470165087e12180d526e2443c6c640b3816637c42808de726e2526c6c640b3802237cc20180b302d7020403f95f6816714046f3824301f237ac10980d526e2363402b9498802314046f3824301aa4dc46c68df5043e00446f880f91bd6060c0b5944f0023090c06a93711b1a015c2808de71bea087c00890c7104a42dc0598ded07421c1c00a942a816714046f38df5043e4dc46c6805704860354008888f0fae02cc6fb869b006609dc12180c3017e4dc46c680bd05761a040188dab084e37ec88c8df88d3714046f38df5043e4dc46c6805704860354008888f0fae1a6a059d3711b1a00e405940119bea14046f38243017e02f40408083000600446f78dfb04f25bec6fb80b30fae42a4383816e8167090c06a93711b1a02f4059884300d60eac430469ba6e2363438282428c4318ac31045018a0221f434d887b0486140407c8deb01fa37f437f8df90b3a37fc70082171fb11bfe34d884f0486140407e8dfd0a1a60ec239469b8a0221f43eb82430a0203e46f580fd1bfa03549b88d8d308e37fc2ce8df91c02143410b910f0d3205ec1928df321f237d2280c24326e236346f8869b1bf216746ff8e010a02612c70145018d3637e4700859d1bfe4dc46c68df10e0221a42808dfd0a1e189c37f450190f61a6c6fc8e010b3a37fcc138ded26e2363412180c301f637ac10b86290a02188234dcdf1304e37b418c869b0fae213c854983b055e0064238469ba6e2363412180d5017a02cc0bc817b221d1a6612180d50d35090e6778243208e379a121c6991bfa090c3e48df910524dc46c6859d1bfe3804313870110d21bfa677cda91bde090c3e48df900ca20a4c138ded06324dc46c6987100ae02cc67790c7010637ec29280d3066e381423f98271bda610c1e34da9848620a4c138ded06324dc46c6987100ae02048638cefa6e2363441486991bfa1f6c4218df70f9237e42428700908700e4c1a469984861f246fc80651052609c6f6831926e23634c3880570166148434c80d3066e37bc0408843218e1f6c93f84831bed210e34c87c91bf2019429080b301a60cf4c108df48d3338141218829304e) (q (ReplayFast.packedGroup 6 0x55d25d1c0511745611e3b783d12e7d61162e39302b0771e8cc215083876a420a981c14f075e4c0cc10c05f00c206ca981d3030eda0ebcc1d9820b0871b5c36e83372e7d61061ed953a8873128c21c5821a72e5c442279820b0770e0c981583986f60ddc59552fb88b64fd22ecc45f0bb241843cd879d25f560de309859695bb1dd4ad3858716ad2b6e56e85af15b560ce2e6824cb06349cc410860d22f560b63cc87a10c815fee043800685572a4c1fa4013aff6004c1554e1580fa020c70a582bb0d205b2bc7c62b2f1d3fe623d8ff8b0531bb48a658278c16165a76fcfed0b293b5e23d898c9da73b7c76985151dad3b7e28c85131dbd60962be8c82b04705342c944498afa00fc22458219fda5c2ac0fc76f0aeb15d4c0f55899bfa15bcac4581f8ae600c2c0ecbf918b20f74612580d87ba2a5ac04d14d0f465502b3ac7692ce95fd610991eeafc314443978538afb303e42038370ad371edcb4d57c58f92149c95857c184be03fabdec6e70cd60b8c36c57b18e56294cbe58a5eaf5b01b4a278037000d5e7e1729174a0d741ac32349a78a4e269abcbc1d70aea047a8cfc07f233d5e3e28580e70c46458abc4c22d079a5fc2889c0e1222649fa90ac77524295e060238468aedb15b42d24e8b800e3a2c17c8e8caed737644eb812f13f55d9e7ee872d1f2942468488204aea740d48df544b806e037c0c4806aa123512c848574b81020c5c863547da41600e4bc54e39810201f471c5141a8fa4504b72545b8f72516ab67c7b52d9d38de5b889530bb6131c6f38e36ae87149ca2157398baa4dcc2cb89b72e6b15ac0ac572f8b625ac2839c561037a41cc2c0862920f55cb622d9224ae4b128cb8bc71924f55b8e11487acadb3149c262538d8f5a4e3411490c4ad7b0f749ce4d97830a365ab5ac065093d5496144952494df29bc51a812f13e15a9e2b292fead371eb49b4925927195a3eb4797890252049c5b4568f9482276409789fcaceb047c61a565981b20232b27c0df296159161ee91e8abef0ddc9e555e59d0e370c75755e3afe2417c0ec4c5b8b66316aae5ccc10b623272adcc56d1142568e93685a4ab370c941908f36ab332934512823913ad54be660952f15ad55ae7f082bb06765b42a45c48f0906522aab4c56d11421eb43b7822d2fe1548e93688a0a2571c2c3d44a919672300c6088a912b2a3072404d1e9078646fc40490be8bff44ac2ff414d827a05340184b4984222d22948c66325212dc63028b70a4b303ec92c4711a3da1c428a4c2112291547601c90a6a23710dc88d54e181ce6022a6bc7752c1d530e25b97d8a9370204bb3547d8a2651f2a4cc4d130b14e5e2ed9396a69b1f149a646498aae1922a4bc69d30ad0eae07e83aa8563089c158504183264102a43c6632ed5520ebcf9796a89f00d4ba5544d83325cb297ac51f25e951260c096eaa5c3170c9704b8f8c1a2e3aa1dc7b72261254e30289529c0707f47014e0583ea3812912c6e3244950be3709752a84f01f4b9c5091845642429dbc0f12f79498e1f89426a497017492551b58dc2578a2e9c42f0ba5466e08d944ca1ef53448cd4b1384b22c4a83ac3ed2cb141ae3019598a0a303849434071831e01c2613c01f23692f46303964e918f18344634b918f6a2f425c7c7c5285d024e049951c935f1b5c36e8529135d2e2606180f9170753341684b7b81da214a5b2c0ed29852d5e027907496930364bf04825a16e2094c1b926296770be4ba14457809e00c40ac9351054e115cb804b3180c208ac7f94ae388121e924fcc3370da64aaa48fc18521ed218e11193b690531f0483548238f0e1d543ac8671072210ec09085928b97053c41443b9a68e2e441dc8b8f10c6172c3748b830d5625a45c445cb87722e3c9a38b910b962dec4b48b890ef2208c96e8b6490472b8c4fc886307722e3c9a38b91123e25a45c486ab0bb62e0c411813d1bdd2b8e9a38b910b96309c5bd4863a68e2e449e18b308773172c5bd9347172255a43ba8729268e2e442e5891f0772218c59d86af1706196cb60845f0f460a3414f8fed0ede41442ca81110bb60564151838a87731ca49a38b910b962dec1dc8b49241a2d5c298873315c617baa19c60529a655c44a953d38dda493a388cf5d05450ee638893d30b5a0ee45b2856528572a4c3dc87ad158e16841f6967487734f4c2e58b7b0b5e16c41dc541f86d2095c20e53d3a9ae4f4a9ffc7c306d64bb2388c71117064ffcb9153d98f864f629ffc715123e44f43e1871117064f661b7899f8dd25e4a388d5b51722267c388941e933f1f0c3d44365ad86267c1b253d584f244929e9d40517210ee61dc8b90a72f0534230859287730ee44fc537d889e163a9bac1212d1d2cee5c786af16754dc623f95228b971edc2e5535d86a64fca9a9c47f0aca16829a6c60f2f89178e2f183bb0f2d2dc697c903f12a529de37987a48b9729dc2e58b312e3229de48f8a7716e25f045a44b7196e21eb292cc5230d312dc653b95e50c8929de307860316e251ac5c88a7716921eb492c8ae387b62cc45c7877b0f0e4d843578ae316770a645c14a7794ee2cc43d683db07d64e7459d45cb8b962e4292cc55524b21724ada87c10aaa19043018b710c1e29dc3058b650c8645343a4910101f22e44321891f2a8627e412680d30a52127c0cc85a8a68b1f04306959aa687) (ReplayFast.packedGroup 6 0x1940318029003a1034203841300be0a741cf846929ee5224a33921680bf0154277825b122a0184459840d004e0dac065806500be26c422d937f093e16b444b8d8d125a3fbc4d140c980aa22e4459402791660b24459805506ba0324032806300c2017c01388a502ce3b2c7588da71da23b24210868b007205a4c2582ef1d6e42fc41590a910b21f5c23a80b100d905a645989031379059e032805f114a22a424d852d053a018c4558ddd1baa375c6e3868b08421ce402f80631b8e01946eb84ef03c622cc02a835d0192009c1d0816702d211c46e9885110ae204484d90bf1b960bb498983bf037e36ba455c06500be22cc45288a9093601543bb84ef06d6018c030817f1156488c7a28f431d12101c209825b248a00e498696171c52139406b90231e8d22ae4548055114a0a7402f80651166126c29681830e72059c3bb84ef06ba0dac064806300c2009c1d088ab25723e7cb988ec71f36585c7ce8421082600e4388847105da2144a0b8f5a915722cc45288a90eee13bc02a835d019202fc00e8027080e10244ad94571e4200e4210868b08e2214442c94170fc23c3ca2782ef2626387ca1f91ed28051ce6459805506d60cfc4a3893912861abc39c48a980aa2294459836b075e0cfc032805f119623244b59583093522969f585ad003a0ebc499802502be13bc459805506ba0dac01382a7112e453c209825b2d8d225e1d78975119513be1d784ef112e232a277c05509de22cc1b583af0196019402f8897119225ac456877b12e2245414e88c129b2540c45a85ad241a599244bc05509de0eb41d78025003a225c499815a89df22a400e8025075e056405f88b300aa0d7405084ef119623a44928127000e021c4c0920d131e59bc4a34897818e02fc030805f112e453c2e4826689df24cc27783af11562294a47935889df0ebc2778933114a243487696c5122113be49988b300aa007401283af02b2018402f88a5291e225c277840d1b2d22a600e8025075e0564459805506ba240447688a9119e049c4dc84ef0b92170c48a93b311ed26e62d685b328d223da4b5c3af116601541b588c90d5e0a7446044ef80aa018402f8897081a367a1d7c8b300aa018402f85d112d626e43bb83af260606d402a806500be127c24e94db09de49324dcc96b136322cc02a801d004e0d74153496b8ba20a7402a806100be009400e83b513326084129907702c1240e14e805506d626c4481896b13631aac35789b8927b1f141308418920701541b5829d136122e63dc96ca916722cc02a806300be0ed416848b380c6017c16888b31196251c45c890328d2263a481cea92cde249245cc8cb1d5224942e1966f131d22ce754890326b2172424785c30b5a14b406580bf122a22cc2ae966328c60074012815f00ca018401386350462527c2d5867f0abe0a9c98588a50b0122ce48a85c30b5a0154032806300c21f0cae2949f0b565684351856d2cc624f445988c12aae22e249ed011127252a449e49039d52240a497c7c325d9240e757892f1e1a240a497ceaf1e320154032805f2c560ed424f88ad0b5a170caf8892e9e333abc786c77b28d93abe754892500aa58ac4a38375076a232c032805f093e170c9e5898e9d530154031805f075a0b42751c6eb24293a7e81994509cdf58140f04d998eea182c8c64d979cde365c6cc4e878c2e1e926ddc7730dc61e92458c7270f51228e286846c90c3179c262405590c2517402a93590b5a3fbc49e486180aa454c9ac43e1810601fc74f4055a6b2170c78c935928ba218445188cb1162031c05f806500c6017c02a83e112e209b4757817f1b7636c43458dc29147173c9ac48618b9e26f202ad3590b9e01549ac8f191162232c1f0c23b07c101569ac805507c3172448a4055a6b216b431a80c71e3202fc312826d11624d64032806300c2017c02a85cf1196228c4308f0d1d4636c428680e3128e05a489a83e107f921869ac85cf1e32031c05f862504da22c4032806110c23aa44a383a107f921860638f19017e18941368861004a1a2c8838e869d5f019403180611d463aa43458eaea8bb527ca524d9980c2017c7378da3030236629f5c06500be127296ec12d2aed41de032805f0bb64faa4d5c43b25f125ae35689aa90c321844b58f19126622d278cc06500c253e24b5c861209e018402f896b024225c4b5488bd919622f44bacfef115925ae827886126b216b42e8898b11952186430817b00c2017c012801d1266057c44b85c928ed21864b589751e3241dc497806100be5c64430507792ea453c090806100be21842d680652a6e16aa78cc975229e0484030805f10c216b44b58777209e263c1cd949f2a6e1dba4bac0c7017e05ec13689718b924d624b5c17b018e02fc030805f12d609b413285d502aa225a4b5c06100be170c430496782aa5d544afc76d073d256e030805f1e31242630586409163242448a88b1309225c4a2e896b00ca017c83b89750ef21274a54896708be4b72484c8b1309225c402f85552d6922c62d685c90ba2170c48a88b112b661244b895b512ea5b144af93ad12126144a2e896b0d560a744b35851b09225c4ada878b12e9613e37c8732b09b117c9125849a68e25d4c2686ad309225aac26d4c126b1612e03280630cc61c64353584980ca018c357945312cd4b7696e895aa8db4b14a36557584ae)))) (q (q (ReplayFast.packedGroup 6 0x3b2470f9080a26f1f0489b55d5a5b627d28d8c7b92362420c8988e6eab83091cb7e531f87621ddc1c0967905160a6c09d8c35263d115622a93f4ab6f5b44902871f098956aead3815aab4330541064f659eca604c7ac528b871a4a2c4c48a3aab1336a43568d6a933f0db44cf5583a4de50a43d4555d88be55722b5c56b0b1d4b169628464aabb4dcc2b5c5690ad6536aaa9cc95154a295aa9bc12d276535ae6b58c870b6a28faa92cb59077212945b9550bab2a2b3aa6dc29f051a00c2a52c1132d11527e06180d10ab9418e9bf90630ab9524e2e4964aa91f268c462867ea8ef117caf9503b88be176c81d5453890e0b04a29546d86aa0c4a81dd6a10cfe1da4330903aa7db4174ad34cc3a7da5a8c250497b92f64f5a634cc691985070e08281c2a8d3291c2d78a389b1b113c6c6546783724de2a32c6ed06ce1d4aa31c01f014951762ed9068a8af15942d55143a2865d02a23c56d0391366e3e18d9b0e9537aeb7086da8baf175c1308deaa87f0dbc3a947138f860d6c38980d2a85b571c9369176a8470d6c06982633011501e23084a10086165a9f8c5450ab2034a9f5d43109354dbe0ab936ea7bf5d6c2c8455b8f8253942ad987328c94f763d1879d0e954f2e1b09828a7571e249cdc129281d4e1e227803083bf043c0ef536f828600c29acc7250e46034a998d36116214b8e5648c8f2b2a2e1261dc3ad2cf20e04145829b052a1ddc7cf931f18763e6c331814302764b8a98fcf9f0edd4c0e2b78c3aa5ef098c84052e387020eb414d904b2cf24b3e087815aa4b30ed492c48ed8c2a23b2964c66329ad4ac638492e2a26f1bac89b529b8b825a9a94ac60b27bd4a463099294a51f1824450528d813e5faa93dc6eb291149761ae90e78f8a439a92cc7c527b924963068924a49b1854467471d8e361c74069523b8e36511c292927a85e74e1c1794ecf8bae3b3a8f1c7b525ed46c61da92a2a2ab44c48a9d0831d91453e2da9502a2831814adc5021847252b4398840086a70d4c1af80d29f57030c8104fa38e321ec27d0c0c5019e0992725c5e9228139167258fa109a613447224fa19f42135c7244e4b9c963eac26a8fa2a27f0c5c79b513d8e4e1eba031c063041544d6ae386c70f5144b674187aca2331c6480250b9ace25caa7c0d23f1f013b461b48ed0a137183c9b44addaade13fa00ec01d15b93b7e00e8ede930f00744c34575803a15d283bc01d2ce940ee00e98229fe70074ac44b57803a2d5a747c01d1d1d3fb600e9524829b00740a649af803a26ba260c01d09813f6600e92589faf00749984365803a0d9222bc01d08ad2b3600e8acc9d9f00747674f9f803a3f627cec01d284530d600e8c349877007461d4f9b803a44626f6c01d1bd93e0600e913c817b007405e4f71803a42e20b7c01d02dd3d6e00e931e9e430074b7d431f803a0c7a34cc01d0d313c6600e97d6918b00744624f0f803a554a786c01d2f193b4600e91549d930074ba44ec7803a5c024b1c01d12c53ade00e97509d5f0074b134ea9803a4a6a737c01d2d59387e00e92ce9bdf0074b5b4ddd803a55726eac01d2de5374e00e971e9b970074b884daf803a49726d5c01d1bdd369e00e96849b3f00747c04c15803a30526cbc01d2c51364600e8daa854b007415243e7803a0f9a6c6c01d2b6d29de00e95d488cf00742334547803a151a4e2c01d285926f600e912c93730074b0449b1803a58424d1c01d27e1263e00e94069303007489f4975803a4dba1b3c01d06cd25c600e928e92df0074964496b803a4a324adc01d23c50d6e00e835a8527007414940d3803a034a4a3c01d1fe500c600e8030928700747f649398c1e364212fc01d247e45e42e689c107e6151c069825f0c8524ce11a91b0925b19a4b2649258de64e6a48ad50320f9244627892b0921b29dc8f68c54920761049c54901aae21802064c56d019123de379903a91db007404f930b20b649acb79820a91d30074a1d974891cb110447294d8919f027c935820b09465702465c5b32d5d2326472878690130dec1ee877b074a3fbc1d385b3101123063db88bd8c1a4e3245ac37b0ef61d82459d777290e406494848ada44e594a455c22f218922a638c95fd2e2d2296220955e912f5a0c07783709057180c27747bf8f6a44aa39cc01d0aea5bfc01846778ede13c600e8fd689df0074b4d919688e304ec20444538e322712204c01d12dd0ede00e828b12de19a4c0f43af87e21c843d541698dc25b3a0b3c7190f51032e37387a48193072486240c7803a542c95a82e10ae902fe3d687a907b61bdc1e1875d0d81019633187191ee21b62031d6930419018611281f504c9017e229923a80ab380c0fe815902ba044c8424029879e0772013c01d02a25782012c7c12b55007602a801d076e00743df8054803b032402a8063019213bc013801d126600a403084690c2a01541d7802500be057c1d694931166031c05f8ae3234213c49d580652d7e39ba032c8b3004e0074499802900c211a402a84ef0c2a0ebc02f949315c602fc8d080c92756102401280c70e225b140f040638f72586a030c01d075e24cc012805f053a057a02fc8b30592017c013843b00aa22cc1b583af229e232c46480610cee2302030c933075e017c8a788b5004e13bc459805506ba02fc00e845b014a49dc45e405f804e24cc02a84ef1166) (q (ReplayFast.packedGroup 6 0x1bb40b887b5249d05c64cf813b0dda25a41b0854b25160a5c14489430ab20d5439f854528da5d8c7f091252b9e0d9c0e88fed089e05c4168807b092a05642c94171933e04ec7f6844f07e6083c1df89691fc20a2414b836105ee1ca43c083bd059a05ec0b890b3232236541a68d8f1b260e8401a80d71bbe52c475243a1864a36f46dc8da31b6649e41d088249b27363c06c8db71b2643eca588ebf09aa3b0a6c9c3251ba2373c6d2803d09aa0e84b2c8825904a1f9a6c7cd931c0e38746c78f752961364e6db8e092c9e364a1a6cdc91b8a0c6c7ba834b069a20e46d887db2435371679e8dc526fa3cea1a6c3f90699372670d8e271b6f0fe47ba834c9b2b083c4b48fe102760d8417b87291b6e37246ca80d91b9a00d487d8ddf1f0e13547c24ddf86325c726e6c05b1bbe378c6f08dcd007a145426a8319224136567288e411b2a0c648894dc99ea638ac7aa937d1b9136de6db8e211e4a3c8c9bec4d521f54a2e09d854b12d215641b0899f0dda1e049ee828928da0a5c4a18fe125160ef41688491248105c62ed89430b26113c4dc817100614cde4a1928b02b200c42278edea517176c2c885db26fa05324cfc13b133e1ed4be3506788fe258a4cfc13b052a267a08fc7690ed6047c548c22f0f59267e09d8299133e04ec1b086ed152237c63da8752982741a49cc89b6885710ac2d04c0586ce39bcae04a9182764f2c4b48df123c2419c54886ab21a230146094a91a1a22a428f0d5d70d562ddc2d78b60a0cf04ec2a2954b06cd37c64b496fe97231dec3bc8be6933f030406285590f6a51924cec49f094211ec234447788ee0a249c4912488ef1bb4a3641d187e600b400f8eaf13620b740e880d286cf1ed437683671b5e1d2a1acc3890ae205dc0e8811e827748fc09d84772fb60d642ac86130eea170c2b289a1280e05548e9435988ee04ecbed86130eea170c2b2835927be474a23bc13b0f6a5aac23b86e9133a267c5c88df10ed2170c924953e88ef48fc8f08477027648348338269251615641b6807901fe170c661528b827647841acc5c30aca54fc924871706b24f7492089a1089e050c2045067a0ce4a2cb3251e188ee25a409d920d0f6a1e04a11923f23c2030c060855906da01e43a987a3266e1dd42ed945d280e11e42b29433134226e47389384a84711dc09d89690f0248fc8f080c306da01e49459337877a2e0a945c5590f6a0db43a987a300f248342ed8cc301fe26840d29710a3c304ec4b485c30aca54fc8f091430f4637c4924d2390b4947862b28775272e474a38ad239279911de2ad896908ee4784b5f813b0e2a1e8c8a1c7750b8615944d093df22851c563da8f810ab250fa09dc13b0f6a267c09d86e91b561c545c88df10ae225a43da80d32a7e05dc1ed85a50b5616b424492ed067e576a588c139182a17440b995349607169424285aa8e2b04ec2add3d91f010dbe374854b08b649248dd90f30cbe437209dc52b12d204ecb7996ff12d204ec1b796f30f6a46ec19f953f07b6576a1b7c96902765bcc3da8f8106de46ecb7f413b827625a42ad88e705465c7cb808a91302a2c0c2d7983919662c4438a938a9523304c2d78c028e2b5b3c1ee8c128ab725a409d82a32df65c44b7f87b5059246ea09dc13b0a57155491f91970b9245e42ad86990c8511de2aa836b229a1d343d187170e2a508a09dc96925162a44b1896f307625c441c083b100f659e409d904b0516102499b82d106b20db4b3183f3159a36bc73893f1097a11dc295563192d258c4b7fc7890eae1dec3bc962f2dfe2eeab8fc3b12e2301ec3da9703abb24312b18c7b523760cfc94589692552576e1fd96310f1157662e896e32d292a464b495db0b5a5bcc54895d91382552c9f89167136d57663da86eb0a9646ec5c895d91599576e4b495db0f112a464b4928b2bb61e245489701160616bc55d92b316ed2c0e5e38c8d1606528461857018d565a5cb634a918f022a4460986ab180b16bc60255db8ef61de4b1796cf150e565459755d98ba25b8c0ba89b7279a54d42b897fea51725a4b5f91e12de64a2caed55418ef65762609cc110d56304aa11d423049e5502b7fd3d717cd5bf650385b317895bee4b496beade736a43559468a633174498c4c33aae240fc24e4a23986616cc511566587625992b70ccb10b6a2942b67cbdf0d562f72b65cabb19022f747428b76abaf575c5b156c797be16bc5e456c587125e5aa34d81728d15afe03d83b51b3547868f083ad2f0608a4b818d9b86d60b44a66833b0672366a0b1d789045a058c1cf496782aa259cb5bc39f08c2113c53b402785360a2c01356b5a88e15b40e695549bfb05d46fe56ad8ade16828ebc3b123ad5aa67cf85a0ad4f1db42d04c9388fe30ac64996a6804f009c53b839ead4f31b44c68027073d5a6e11785a8ad27093c323568588fe30ac82496710b51218e28e8862aceb0ec49c3566580f6053c2ed81b3836e06cc113826aacc70e0495583d2ac67013c018538780f6159423f97dd272e2ed46159386ac57176c97c5629a7e21d32b13d70d13d1330e8a38cc2ac2f426436182d5173557ce04395f2ac233fbc5f856099fde2f9aa85cc952a1632e2afecfef1666283cbf48a8a817f0b5405f417183a205c2af9c129000d57860ae8006aa2b45e45c78e6e91bf04bca8a88dea10310ecb194e1faa76) (ReplayFast.packedGroup 6 0x399a46fc6af02763fbc5ee8bb9141214c42ed945d00f60ed4bb3949705a1209626d86ad11be2094597877b2bae1e22412c4db11be1abc412954d1451209626d88df069a20945018a6d2b7d280e46f84db069a280c5af85b32e1a27ca536cfef16562c94b4682372c4d28a65b095f516ed26de8f48b3891bf237c97489b694070a642d68cc30f0216bc2da96412e1a592c4f089d114520b1c9c749b7869a3facb868989adfa16bc2da8a02904b136c35786ad0f022094b938aaa904b136c357834d1b4a3fbcb86946889b70d344128e0908be136c09d8b7d1666404453644dba5d2136c4128e0908be0d3409d8be3131216b42da89b7141d267e4cf8fea95432f8c2d78bcc94e30d34b864a6d9fce26dc4fd4825827620945998b7d1b9a0d34808970d13f5209626d882491a332d43558cb8904b04ec9748e0689bf176c4db44dba5d204ec1a68be309be16d426d44df82762a2c1a697e909b75c345074465ae1222821a6c34d2d56137a1d0cacf0d562b221a6c4df0276136c1a692bf07421ab45bc8b2f1702117c8088a7113ed0e8609d84df1b9a2ccc5be845f20223f9c41289fa869b136c26f83a1069a16b43c184650d5a234422f92c525f2238e9748a8717be2eec5778bef14da2f52468c6ad0d5e04ec3c08be719622b1458c8c79277e31ac090959725ce31a2232c34d0b5a137c1d0852d0276238c22f92f908ca4ba45798a8b177e2fd44688bd891c704ec1a687830b5a136c26f8e070aca0dd447183910f7204843d692df07b6120c1d381650b4d0d3626d84df07422a84356920d25d22a1c5ef8bbb15de2fbcacb84a5069a2f52555c6af0d5a5822550c4db131304ec4c4961094e3176c412ca712075136e26f920d09be0e84296813b104a2a8426d86af133e29cc1d0852d16a62ddc56f93110b6a10ec9e889f489b716b45ac8ae514f2021ca9e84da9543137c3ba8aa108be5b0432d87a3053e0a3476f95a7266d2a8609d83a109be209455086af0772301456f87b9271202fc59c4aa18a5a2d645728a79010e0d3426dd52509b529c63d1856a94db1294acb499f8b5a196c2b289ba904b3fac2d6935309bf04ec26f854914da267c41295d70d5a364a4cfca6d09be15342a4853d0a5a267c53886ad16f229d4a568ec9168d29c609d964294db137c2a488df104b15342a4853d2a9a3b2441248df9be21ab446f499f89be14f42a685492a9a3b244cf44df8276150c26f48d1810e234226fce1b0d5a0e8429684df07722a84aeb8adb155629b42d78a7095572aac5a88b5f262216cc21d847f176a5dba555c5ad0b5e2d3cacb953d094a2d72554cb2b0b5e2c9a550c4df2b7e137c70d813b1fde14b45958b25295a5a34591823715261ee44f48523076a418a26fce1b0d5a0e8429684df156e16b455f8aab15622abc55085b5139a54f423f8aa9176a129463f4abf8a5a1ab49748bb317922f1457485b52622280c55ec43b27a12ade26f83a1156e3fbc5404ab78a5a3fbc5e58bc515d252b45d287b927121eb45ca8aa387b6583226fce1b0d5a0e842968feb0b5a16bc26f8a8315462afc55e83752a7a0e4455b857d22b5137e2d7812f277e5b1cb7e8bb715d6021c23f84df08762ed270dc13b1c12150e2a18c8d1b61382609d8df11bc337845994df1827637c2703cbeb0d562fc246fd2e9150e2f24b6388de9be337c4559d57f156537c69748be32b2a2f326f1c6052fc937865b3939516f931e67f785ad18f1377e130963e98f34a5ca4243a18742150c2ab8c791cde45e26e7c6ab2aa5373695f8b849833155c474447786ba49621d0c29918f204ec1d087750aca4834a4f938930ee30641ae847717060ed48a187a3277a03c4a364c198f7248342b285c308fe44c42d3937f0aba418c07893bd24590e863c08dcd18320e8435686af28d236dcb9343a182760e846b586ab1b6e542c95f4c199b9e30626e6cc790f02373435686af1bbe51a48d897269bbf37346e7c6af1b9d368e23f8da29ba3148c1554dcf9fde36926e6c13b293e31e460c8d6b076a01ec1ae82d12362533260cc13b07421aac63c852d1b9a2df495f8a79236230644fd4dcdaa1646c4afe4da3a2ee2b1c2d585d12ce131e663c96ab053231e46d188e30d5a1abc5c08cb1158a2f9c62593bf20da04841ed8dbd1341238e09d856511c61aac6e4d2bf1b8b4ba45f848e3996a2e146268ac917d641b447183db1b7b1e743d64da398f2368c6dc8c049b4731e42968da31b7316b49a94da382761e243bd8baf17c652b45454c7998f2152414c8825904a368c357899f28d236de23f8bb51856113422e803102e63fca63cc299027631e44128db38a8636c68bc91e7232d209609d8781104a267a63cc52d18f232362ab847f22f2465c2e4918b0b5131e623f899f0b5a534c6d186af28d22ed421d8c5d0b5e2aecac88b7698bb323462e915b18f136965ee8bc7165a56545424da38276267c6c78d95a5d2364e5be85af16cd363e0b885af17c5267e4cf8c058d5e1e243bd8bdd17524084542499f82761e243bd817116662f8caca8a8a904b4784bd4950b0d560e8223bc5c30916124496f90410b510e869718cb486cf06dc08681b4869b18144a9851f1c6d05c65e686af178d04ee09d829502e107462e192de82e304ec37683611be204ec2a585590a8a05c460296c306c211da0b8c13b133e))) (q (ReplayFast.packedGroup 6 0x11fcb5386ad0d5e16cc61588b51442202450b82952d0922d6b5383ad073e0a6cb54487da96629922b5c4db0ef610ac35686af0f02322c2b597270f1115ae21584db02761ab43578fef0b66150c52844db89b6238cb6087a308be15aa26dc13b116a238c14e84db10fa268eaa6970d2c8211fcade949f0a460adc4d18bb490fb3fbc2d688b511c60a6414e84db054655343bd878113c25904ade82a90dee2aac557901110fa284c51e82d5200254f451a4aaf96be28dc1ba97af277d2aae2d785b32edd238e45a829d09b6238c22f86130ad75c642b548e388561ab445a829d2d2e3fba45ac29d0abf2a1c1a6442b8276157c45a88e3155610ac26d8b3320de363c7f5442b8276238c5558beb1c0e2fd445a855f076210acb0c8295004e1dac559847b279e1a7a215c13b11c62aac2af83b11c0e22d49c3842a955722d409d88e30abe0a7426d947715420a747f58b32945336dc46885af2f35238e471855f20de04ec2af88b511c62aac5148aaf0ef63fbc2d68d931b6e11fcb868bb50a5a10ec9df8ab70b5e326462f84d9094a54f463e4ab7997a32d46438579298d2abe468939520de5e6a514caab11c622d42af813b028e0ec4b0c80270eda28a423d898d29ee0cec7f7807b0b5a06dc83496f7182928a61d889671451268e58889a2955704ec45a829d0abe238ca3b8d951fdd238e45a855f069a238c555967508552aae1a688b50abe01ec1d88aab0bb6053cc229665171206da555c8e3027622d4514c8d1272a5e6a507cdcb005610224f2c7b922a5238e14e834c916b157c45a8939069922d62af8ecf0abe22d412a91d6916b157c4ea855f0276150e2f08db10a8611f4b3b849f0332190a2afc13b116a157c514855f155622d409d970f13ca23422afc55f2c2622d609d88b5155635ac4718aab02762abc55b8be3141e54dc5994ab79ad63fba557c13b155622d42af8aaf17ea381c5f5865119261bdc360829515672fd41518af305aa2e7a412c7b7104929c63078a70956350ec3db91970e4a3e7245ac13b116a2f34557c77b155d22d6555813b1ad60a7445a8aa52c852abe09d8aab1ad61e22555c55f150f183c09d8a718a862d0a536c30d261d28662e484ee8abf0d3414e855e904b0eb4412455f94325aac2af4a5b989a1aac6284a198abe04ec50c8a29ae1e381a50cc13b0ef62864468900f12f52866b87855e93cb40444bdd7cb14a522d609d8fef141d2096a1d8e1e8abf20941a6813b0abe16b451d897b0b66326464786ab0ca2325461d847f116925ee1a6813b14b6294c3558a5718762864536829513c9157e09d88e3145220941a6813b1fde283c7038beb12f65abc5df855f0ac230ec23f85ab17b2181ca914a6d86f6240a514c13b2af1280e2e4847f22f2465cb53833d2d365a141fa482594062094536813b14064954514813b147616b41a68a870b662c2464c8c8f29421aac6048a7119292a1e1a6813b13ca296c52994a10d56286452b8a7187025a12536c295069928ee5e685b3141d28a609d8a2525b630da501c13b1ad628a4abc813b1fde283c9cd8a02945305c4b2b8c869407403c5f149d589be237e646970c88e30ec4238967889bf0d3414e842b0d5e137c55d8aad272a2a1226fc34d08561abc340813b08fe5c346db931f176a14b48b584df11be60544cf8c8102e243c4601499f8b5e2f744048c1089bf5c346db847f07620a6c61a84df0d3d237e7f78bdd295a2ea2215c13b15665c341a6813b085605c46478c990ca211fc2e8931f116b302445a855f0b4110ae09d834d0a5a0ec4340847f1b6e4c7c5da842b053611a463684df8a461ee4831442b827610ac6c785af188e202460b442b9fde2f8ca568bae869b10ac09d84df09b65eecaae88df069a1ab44fb8b2f2cb62d8a1a6c42b0276137c26d97bb2aba05741a6878116ce27ecbb585b30b923a441de9179080a190a46fc4db0276137c1a6899e89bf0d3426d84df11bd262e2b8958b0edd237e215834d11be1abc4c5970f16c1262e596877b2e1a575246fd70f085604ec26d9255069a2d9cb8692db13f50e861d086ad2ec910ae21596ab09b510ae21584db069a04ec46f86ad13aa58bc5e48789277e16b44c58a3a93ab1ab45528a0314163a144ea4a0389b60d3450148df945204ec46f813b1452136c92a842b14e21e242d98a5714da296a538c13b1452136c92a92db141d29b61ba95bb0f1128a61a684db0856280e09d899f8bc2262e834847d1b6110ae21584db069a137ea49945320fd10ae26f86af14e223644c584db069a16b435d842b0c1a2d0a4c5c98b0276238e7f7817091bf2f3451f8dd9277d137e26f84db0c1a0d345a148c78f8a098446344df89be136c1a6842a904b04ec83e442ba926172423f842b2f01137e26d813b24aa0d343c485ad0d75136e46f834d104a238c22f84db0d5a267c5bc8b2f2022137c4fb499f904a4ff4471c8df09b61abc356834d16ee2cb45c090112e1a27d246fc82509b61ab41a688df133e483447192e9150d238e22f829909be238c97c85ad2fd23fbc505499f91be209426d86af0d5a0d3409d878119622f9c63c8fef277e31ac2d696e10242137c973843b18d2224246fc8df133e209246fc825241a237c2d693531049237e41284db0d5e0d34a8d97e9180a237c1ae8369014e3fbc5ee8aed1772282404385310bb6) (q (ReplayFast.packedGroup 6 0x233c09185438f0e1de42a14ad995522a667f487868bdf17bc5008a99029e4b8254cc1231402233c2f7906f15d22b6c54c957316562c94534956115b12ba614c85ee95b72c8cab98a9982424b822f7c5ef119e048c3c3878b0ef2150c09188cf0f1616b43c387790bde28040a792e725be10ec57589691531150e2a196c68eb357a45e345ef919e280409187590bde1e1c3c58da50ef2504455e96c68bdf233c56d875902461e2c2d68ae928662bac21d92df024255cc5348b2b164a2ccc83685ef1be52baea088bdd17722facb058bd28bdf0f6c2f74ae98f0e1de44b493b517cd1d66467812315d21e1c3c58759071e2aa245ac5af0afa504445a4ae9a0de280256dc8cf02464ed45d44ac58b5a13ba540c1a9032a5db209dd36328f6048409d4a1f8c0e49ba308c6072b71172e30885ca84bf1f042aa983304be4312506c5490c1a4da2502c3d92fee39c2500c4df1402233c50685b30b6a2f2c5f0860b2e1e5f945f794a917d1280626f85ad0246233c50f8a8113121e1c3aa919709de20ac37b860d140a1afc2528a009503233c50f84df02461e1c2d6877926a6282a50fc8cf09be16cc50f8ac5174a2a044998988958b137c2da88cf0b5a048cb5587870ef24d4c5ef4a1f89be233c50f812b1311287e30997e509be233c2da96ab17ba5c3cc084a1d943a16bc50f4ac193de16bc4f9498d846a2632543c235150d2afe0a08fec95770c6c8474ab7a7da056a559d1971b62148c7d09160955f5dac6ec8a3e955b1ed493d4aabad4e11e453b4aa1a23e25c254ccbe728222fba53ec7b527a526364c68a7c950f2a7411d8ac0933f267ca6a8c071885275606b89d49507180cb494a718f3644d2486c6151219299607497e0947b035c59d46218a1e1882120c0e7048128e606f915e946b161ca5245d78f8a175a014c22d0051284e19797d8941f181ca6144558cbe1152503c07f1c29280e02b932493c3146cc2f49df819a498a4eac03d2469274e10e9704898315b426049cb81ca60fa121c2170485188610b86208957087425548f58b9223d2120c2170481268e2e68dee933f2a644e9823b15752636541823b1395119630384648a870a542a148cb80a211a22b5c96f040d150e14e8969131a232c4c6931f0a8645e43db91cb191a60ca2a1c56b0a86048c3c593c3154115ae4c6906f0ad526362a1970f09be11fc2d6898d1ad615c48bc85a92d3605e24c6c5ad158d232e3dc9154916b4f0c5ee469f89025a9a2a1c54311960eb4013866508f654ec34f83ef07da1c8c06982570cad176e3b685d1158d150e46585430f72176c14d9083133a3b243328ff88bb7209445a81232a06176a45ac5ad08fe30ac45a493787e60fc4069446588fe15b423248cb9196150c0918a030bc226342968b0520d224dc23d845d133b0ec4507498d8e661bdc8cb4937a2d601ec3bb89370536267249bc52d09061ccc61586f7131a3d6a467c1232785232e09188cb0ba25c3429687330dee4dc2465c5430246137c404d3c31311176ea3487850ef61d5c5e38a0911962a122b5cecf029e176c471966501f65c322afc461089e4dbc4a194e68a87048c6dc878a89bf048c3c544db82461e1a254c25b0c1e563493b442b8b924d321a6cc1f0d56306a09dc43b2499048e09d855f0246150c091855f09be24e44ea412388561ab426d81230952137cb638feb165d048e09d812309520d344d1855f8ad612a42af456b88561ab426d84df095215ac5e48bdf165e54dc50546578f722a4ca9d841d0e460da4737456b89520d3409184db09be55342b5880908fe5ad432b8bd7141a2f2c9d683b890132ecc59295371401195e09195bd0dee11fc26f84db09520d344c496b50f121d5435f84a51fd62ca22b5c989140e2cacaf88bc489bf048c2549613069912a614e812389b610ac35686af02762f9c09184a909be29c44ea44a989b610ac35781230d5a2f9c09d8bdd0952137c0b889d500f617446db847f2e1a2ed4619843b28f6571c5e944df8856136c35786ad2e1e2f9a254c12309b610ac35785af0ad62f1a091c42b09b61abc3568be7027628244048123165a12a4af88170895310ac35784db0d5a2f9c5048123165a5aac5ee953709bd048e21586af09b604ec3568be702462024504970f02e24eac542812b8c1e2862091c4db08561abc5ee86ad17ce2024504813b08fe5c3c0b8899f13be2a1464986f702465ad45e941238c2a133c26d842b0d5e2fa45ee86ad17ce2024504893712764e442b0947b024204ac091843b119e2bb41519617173612a416a84470d82211432b87c693bf04a4b58823703da519c5e9499f88fe2f745048bb92d1a08ec11b8ba9150a0eb4013802d0ade2782404ca090b66137eb878bc689b7136c26f856ba0de15941a693972e16053c2278a772609136e2b584df09b610ac35686af0b863fbc9a996e08ad75aac26fcfef09b615ac21586af28d21ab43c0972708fe2ed421d8db700f616b4b868c330a5a137c1a688092a7a3172404d4690b5a16bc5bb8cb318ca4efc26c8121094a508464f98150ada4a944cf456b8abe137e26d842b0d5e04ec2b588091fde16b4a3484df028e0ec403d8c932e1a36dcbe989df293e37724f0d53b07de5552471c3b125a920262b588df150e15ac26d8fef08561abc23f85ad101228e45568c2b116a24cc61848098b5a) (ReplayFast.packedGroup 6 0xf4c17583b12ce209a4169887d0d5e20241668cb329522c149e18a0a90130e041ed83d305d61ddc5d486af1012540a43eca25076259c41d68269133e21f41668cb31fbe278c58c86ad160921f609081b903da21f2512c3b1075a2e9c5d78a252022311a5d3c3ad076259c451082690d5e2e9c1668b0513fd2e9e5108ba707021ddc5d4c92d26dd2e9e2a195029443310c5d49011144126361d68ba7131a27763bb838113b92e9e1d683810eee2e9c4eec92d08e126364ee8cc3131a2a1c1fe498d8d5e0ff49e1898c9987267c1fe49dd997a0ff4acc86af26c24f0c4ee4cbd94a64d844f14ba793fe32f45d78ba7229e2ea265ed0110ef631749668c46983f1e2c3c485810ef6307a659c2bf290d27fe5128a211b0627fa631c23b046a2b0a5f1cbe3193208ec5614585a6c616142208c62994b28141438c9fa09232347384c99944e2f8c54f4c978af651ec6534c8d819a0bbcbfb4c8b8aa2315a411c8232c89321eb2281bd19512fbe23c8de897132e244bd8c0921da32a43558ca497672ecc5f7897a97671ab452892db19152e965d98ba49903326c5858c0b179e528461c4c7faa5e0ff263ec23514cd31e633193350ea21a82639cc4f068e2c6a634ccc926c2313a59dca551922329cb588aca96672cec4ec4b0596662c146d04c5f933e0ff462741b380f617440d94c5d98864cc465a4c51ace2537261dcc1d05aa2c6a61bc66d2f49287650e8bfe80c70a6c14a860f0eda0e141cd8c372c6a30ec0314c3194da0294b518c30989b0e6c14a855f870a018c2af96351877029406081e0986f4984013842f2b0e5ad250ecc2d17822bfca508c72916b326c45a8c0a9133128450e949f11322e0a613c49f293e309c5c14c3181862e0a617d3c30eb103de07b855c8af716142bd857e9857009c3348df717910dc61988370984f03f41b84c1f82e22f3a60bcc89193a14c46304c09af363272579c6e524522ba436b495fb07617fa2c8c39f0ed61db43bb859112be1e8c5799842980f180ca844bef994a323caa18ac897d30b2c2504be3846e08d46244be18d52297a5e6c6af12f52cee5278239144d287606684b1170520965ff8c63241230b22afc38114ee37dc5f744bd8dc246d436b44b1819a03041b843ad875a12c42af89a30979157e95c83ed07de251c47d44bd8eee0eb42588a1d104a4e2414e829b097a1024145855f14ee0e7ca9d8ec92b560fb41f78c0720b912f61d684b1005e00b4011855f02b62f341cf44b197c612c412991d689632f8c9c48be1053626743dc908316760a5405084bd089a54ec76483ed07de374425884fe897b61149c487b921060a7414d899d052a00bc1d6877717d215d4a9d8ec902c612f25f4c6f51d0d2f8e1d6829516760a2c14d829d0eee2f8c0188a77184e15c43b790ef20b92f8ea9d83ef17c52cee3dc83ad2a760fb44f28be91676489c73783692efa2e0a4f2d53b07de0fb49c489e5180f1c7c1554c058eee1ea42ba917709861b3c601ca770edd2fd64bf8cb697df1dac5e48a76967701e41658b3b1d912fa61d6953b07de009c5f1c02d08f215bcaaa4439a6ca426421d84388e3b15849f146a58e3a1a925f0c07b075a25a46cd4bd997f22b5c657939d18492f5e2e484a08abf182c2af8e8f27892f362e48aaa97971db4aa74bc9897248a25e2cbc519812d762e1844f16b91b7e33486de978b32246338cb7114a32ea5dfc97f14a92ef624982d0976f01e41684bb394b2325c2d88cba975b572c52f4ba595a2296464b96b119552e7e63a8b6319922e562208c9c97131abc3568a51191643b46514b8199564d8c64b4b7795ae32746578a5f2e5e33025b1cc9d28f632ba5aec47909392d4621885a6969f0b5454b4665890219925a1cb430b55199633294d7070a10225a1c1970b412cee81c87b908392ce6b38820892a755c44a94b33abca06240c18e76965f1b843a94b25aaa24c0c0184b238a522a4a588c7c327ba105e20e8fd9082d2c166e18dac95e70a6c2148a0194ee28024afc95f0b252bc67a581871d612bae57586870d163ea2575cf450d0a3d42574c33705d92b6e27886d88fd7405c8d342739d363dec7998de51cd23d5c7cb827303d62a243f544bd897a180256cc4e30d892aa6016802302b50c0e1819648951300dc01a8006943b1f1497b46658ed619943338a01a6de0e7a4a0c6f3299122d616a8b0a90472b240de8ca48b97503c3c24543943a16d42d98c2e84bf22d4467825f17c2280441185430b9625022a1c823119e097c5f0854315120ee4aca920d179525065e585af09bd208e12f88cf175a150c5448be10472048c4118af129661e1c5fa877912d22fba411c29904be233c5008be91046048c5de8be111ca2f2c0a785650b8e164c21d88c89047097c4678123177a2f845f488e5179628041dc85650b8e208a2a1c543116b097c46789408a87233c12f8be11402048c83796611795032648e80c884bf233c12f85431402048c45a85cd0f0e2aa48cb925508fe1bdc9d2906895531e1c8cb87550ef220ac37b86bf177612945ea425f9402097c2a14a0d86761eaa45ac543140217be2e68a0c8a872b642f788cf0246150c26f45ef916a2b642f788cf02461e2c3c387792a9a5b1a45acad9119e280409184df0eb22aa4a0895730f0e10ec45a93d12c5d2b6690685ef919e048c2f784df15b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x472c116948d07b60ec4520839d13ce202456b882519392d0e5a18bc497ef2e845f68af517b64ebc5fb4c05979e326c58594a118152fee33a93650c9e332a5f8d45f1b39283615d92191419151e2a3906a93b3276451348258252001c51080871049290652f8a3314b229044528a5497cf2b443548aca93cf2bec54f8c2d2be630e24ecc9e714662764ab08a4e963b5b142044a1b97ce1aa46298a1b16392f9e6278a1b16352ea65d48c4e97b32f34aef8c90979b32442d88cb697771edc8bc8db3162650325d9cc59189e322c62949158eee245445e838520bd2ebe80290950f552ea66538acb183a5af45f64823949e2764411906c974f5b8c8624b9d8f6e36c48bc80cf23952e2654f8a27188230e4b978c4894a7294c57d4a87950e202257bcaff15ee2c725a1c635296636d257bcb0b114a2c6a404d36110120ff2577d361150f2a1c52d4a1795ae309452f8a1718b12a1e631882294e35cf4ac787aa92cf259c6274a5b87fa52cc57c83dd15e9294e54f8c2d19325062510cafb15f2279c5339209161d286e63194b2942f482465749ddb03a2f624b3cc53185a229461c46db8db21b6c33484c4922b15c445ec82f0f5922a63be837b27c5208e50d83dd1421202663e89e680c70a54031475780623e7c08685a48dbf58bc3c444bf897e1c7c36b4691a4aa1e1a33bc82f1b7a548a301c7b722f21724913924880c70a7403145cd8f6a3a8a277c479186d10ce2198b42874b37b436c406380c60eb451142a98eee0eda0f6c79d180905562e684ee80c719dc1d6877704be018c1c0880902aa5aac03183810cee0a2c1d6825f02aa0a6c3019679140a1ddc0f6815b022644bc8cb41ed875a018c4ee825e80c705543db83ad04be19dc3bb81ed0c1e26340318967150e0aa2031c063260d0aa648a875683db0554b5583ad04be05544f18a530b5a1edc45e83ad0cee055412f89e314a61b7c0f68b910f0e2ecc1a6869100f6267c1ee83a507f60aa486d41ed8b5a07b236fc3ad02aa097c4f18a530b5a07b436f83a1069a1a4435786ab190e381a36fd3c30f0e1d543bc962f0ce211045dd41ed875a27fa0aac677075a097c0f688230d4e05546158a170b5a282c3c39589004e01ec23c8c268d4f1c643318899004e1a9c017842f0dbe41544544a17875a097c0f681550cee208c61596fe9047208c1d6825f0e32198c0f686a111331d440324823875a097c0f68155104622624cfcbeb0d5a2f9a411c25f238e294c50587810f0e0d34348899f2e4e1d643568822933f1abc355979b197232a4bae857d276522661d6825f03da055433b899f2dfe16b403d8c27113211e48b5840894171de43bd96c693ff56e4bb6879d15224312348ca5b0d5e1ab46254155875a097c0f686770d2227fc3098155073e0a6c62649ffa41a0eb412f81ed0cee27fc0a785c70b230a2c2c8434da9d60d324ffc3ad04be07b434888b3133f294c4cf8a2113fe16d4a548c44933f285c5058a71133e5edc1fe85b507ba2f72538cbcd29521abc526c5b51971282e3c393c30ef22f7c2da8a0a942f29345778a16949b1e1c9e1877917391a461d6825f0cee1a4451dc0270986571a348c3ad04be07b453f4677875a097c3df86912d560eb41d886911476293412f81ed14e216b4948825f0eee159433b92d325be1e8c3ce843b244e510cc21864d0cea267c51083fd142e0f7450485b517b919de2b287770732050c33b4a718b5a4a448a04a3b8d222bf41d6825f147607b4526869114fe29c2577c6af069929fe30285c32b7129c612f88b314a52936906869094775aac348c3ad0d22288e3df825e8d230eb412f8a23076229343db86910eae16b48cb9179244e431439080c1045e49245f7882b8ae210223abc82b04be1ddc3ab96ff2fce29c4459482b8f6e097c372860d29122a1c3abc7890ef61d5c5048a8502522f1a348c9150b5a1edc12f878114fe28ec8bc882b02ce43141ed822f0d224f0c1fe8b89031625ea53fc7b704be1abc3c387790ef6465c0b386f7175629fc5774a878b5a4e32526c3ad04be2bdc1d88a23149a51a412f87890ef21dec58c8be6949b0ec45438af7075a097c5118789149a2c6638c8c7895ef0ec45438b18942f285c5fd8c1b182258ec57b4b19875a097cbbe96fe950f51a46b58d831311294e3c487790ef62f9c526c7790ef6540c5f847578f021d5c60f4a258e16465a511c77703da26341d88381075a0a2c14d8cb32dfe16b48cb9179125a3c3c81588ff21ed180e3018c070e711a462d68a23232e16a43bc86ab0c9e1bdc235869093c71c648cb49d78c0628624c6c6e52339202649680268cef055c33b4543859205a20f6c7bf03da150c40480268a8707b430c854290fb072cb0a461985360a2c1c083ad0eee24b46cb4543873a32cc14d828b075a0e040f696190eee150c6b596ff0c2a58540e5892d0811150e2a18619295236a4a81461990fa0f6c4c645438a86540c30c498d925a369a43eccbd20e231720f6c38103da26341ed83d52cf2043c20488098eee0e0449641ed870226341ed83d5076259c41d6826907a60bac512880910fa07b41668cb313ae2c14703901111a1275ea548a5683db0e041ed83d507a60bac0dc87770242275c54381ed175235aa0f6c1ed2af1275e4eb952d149921f61d88a5317d6404465a4809875a0e044c683db07aa) (q (ReplayFast.packedGroup 6 0x29dc0eb41ed96ee07b44bf8ba483db29545e68b3a83bf17244604157852a055a0ebd1c7141e15b49284157827e1ddc0ab87b50dd641941d6813f02ae058c0a883b100c62e241d68063027e0ec40ab87b502c646ec19f84ee829f16b48dd833f09de053a0b1d19722f21c5c1fa82292689055e14e8151076204fc03183ad1056050c8e38c111765050e5438a9f17fa3264620814320f50546906813e829f2a7c5138c392d6231020a1ca9f144e04a461c413f829e0d640a19679027e0a6c14583812c32009c3bb89c302f2158a0a1c29506b2413c0a14147a5821c9a0a1c063028e0d64145829d0286254c3da923f141a054403d95d9159a0b420a8c35905360eb4031829d02a2050c0a38953029e1ed40648c31174e009c0168479225a5ab452f85ad024224520a8c777029e5f9c3db8147053a1bd48cb923f0e2e1cec7ce41478f7e0a541ac904f029e058c09f8151028e0a740ab860300c60eb40ef82a903ad077e0ab8359029e058c0a38151024228ec14e83ad00c6180c5d38aab0a8616b42a38b810d5216120b1c359029e0e7c1c183850536077c0b1900906b2053c1cf8383070a0a6c0ef81630f461ddc3ce876d0ed6610c5388adb0e4244b414e81570c06018c1d681d7004e12fc60a8c310409077e304873883af08ec5d34163873e0a6c2af414f86b2053c14d828b02c615d414e967907021ddc0ef876f03ae2adc219866c83af0a6c14583810eee0edc0eb81ec83bf058c1ac814f05360a2c1c087770c0a2804a1a926e82c70d640a7828b2cf20a6c7cf8381052a327c5028121053a018c1d68777125a1dbc4ce8a0111fe1b2c8cb861723c61e943d98a530eae27642d68c630765053e14a8359075a053c3da87bf03be15b43d6816322ee55c445585aa83bf077c0a1814f0f7e0a7491f87b506b210c403d85d1029657646098acd27e20b4419c953e88631ddc14d8ab683bf050c0ef8617029e1efc14e923f09920d643da877705160a6c506859115562bf420484312d59164614d87b50eee0e7c3b58a770f4a58b439e8bbc83bf14ac0a7414383be050c2b285c30b4211e420441df86b216420a7c359209e018c0ef814f053a254a0a7c06303be20ac1d6835914fe0a745d985910242053c5108aef142d16462e185652d6e164a0efc82b075a0d640318157053a59b42c8807b0ba227fc5d4896715a2238c0a5977503be257c3548b131826309c2418b0c92bf0eb403181572cda0a742c885d113fe2ea44b3930915a116162c28af7182e3f92471c07b075a238c7d5901f170516461ac8157053a59b441583ad00c616442b6895f12ce04844ec8c6314b5257e3bb839f0ed60e144af84c3081116465438ba682af0d643bb85650b8616440a181570b4213c423c8c028b23170c2c8482b875a2e74301d179232e0cf43db83ad239603041178bef1056180a568cc2115a232acb5e8bf2963b2e5463a4b1398e231ac3548b94961b32bc56b8c751642309404381bd1c25290660e83dd17d9254e4a98bfb18e225fc6668c7529d232724a9ccc7199233144a9961c93cf06f4a894825904a313a4a9cc3b198d20964128bec9203149c3d44825998e3074a508b1a90471b7436b872126d519deadb842924090d6614a83588ac73e7c2b14619ab8e55c4b5a45ff8ada19dc48085ab0f3a55c42ff454798ea32745d69557195d150e5ec8a5489df208c631840086b30ec43bb882507020d642b6891d0a864e14b38976d0b56254c2188b1d22520a742774543904a0d641d8839d0eee0e042b6876f0cd624b458e829b081259c40f6c1ed2a1114fe652960f2252327a1acc39d06b10ece5a18b9e86b320941c0877705160a741ac8c8d20962bf44ef81db08121edc8cb917917762c4cb26853f11fe151a1acc619104a0a6c14e828b07020ec41d98063075a1ddc2a1892d1e1e10243b48359177e279c0e5960307b21e7447f87a893cf44cc52089e718c62c341fe4bbf8ed2465c8bc86d121ee445230cc825053a0a2c1c087772d5618644efcc8d0546412c57e81da8c335aac1d683b30eee20941c085650ede018c14e82c9059a0a6c14583b10c3224b4278913304d20d644d0879d13be2efc07f49df93be489c0694bbf8c9a170c96f843b29165be41ed867518bd2e9e6278a27185a30e4620968b189120961ce8824922b30142c295de904b20941d889152b8e5ad40e6842f0811245614e8825075a1ddc48a87b50f7e0a2c166839715fa3d6c204912d0862297cbaf849a95fb15c482f4a5f8f6a2e9c10249158766018c48a829d178a0eb41d889670477296c52c823b19762fd46604a5b87fa296cc0e496792ce316252cca5f177e296248acafd104b2f141d883b300c60eb4899829d1836301c3da87bf122a24041ce88248e7b1cf43d4482593ce209441149018ada43143d685ab045a2402412c9e718c60ff46028a1d17ee2094c0649e793ce289a603c3b3053a306c0318bc5075a0ec46038a40950f2a1c5bb4c1b853a0ec42b28c1b0f6a1efc48a978698370ecc0318a7f178a0eb41d88c1b0242285c5438a5298370ecc031829d14fe0eb45d485650eee0e5c3b7864d0cea10ec0e84c07980e30465438ad7303a41b46604c07953e30e40948a52823f047c8624bc5875a1ddc3db9179174e472c060822d178a500cbf34bc58a5644cc03183b322f20a74b5583ad0f6e) (ReplayFast.packedGroup 6 0x43449c48a9490c7218c357866514f1218e9e18a6890571f64037482589460b4c36e480997ba4f0c3df8cb50d5a5df4658476993c65eea392cb910f0d1c7eafa8b608e13097c37ad77d257d1b2e4b48baa8d8b1aac12f86c50d56009c4b4816914ea574c5bc46c5804e25a45a346c193c6097a353ca2504bd0e9637080cd066a0e9234fcb910f0919b63c386658f7e048a326d70f1ad5180e37b8a928bff1abc7f78e068bb71b8495845cdaa821e1a2e5c98b02f1171e3e28a828ad319a45e4405f8ad2017a2d5c60b2e710a0e01382828ad7183c2b54591804e474a2c2c32910c515d6073901a80ab012402a4563842237d22afcc2f0f15153e3ba854e8aaf32141dc454f8dce4f8203bc55700ee5f022a3c33d0835150ebef94348a7f29bc4e744ef84a6107225fc161036d12a61b583808937518c232448184b6183ca004471ab4e53ba232c25b0c1e12a4ab144638f72493a21cc46308a2369a219d1311d9110c62288d9e88130ed44d143b7825e172a1d9c1d727120e2a1d8c17513310eb608b876e804b1b84384802487375b4444982ed01a2510a1ccc0c12ca90e1621682a887072ffc2528c0e87031ba48a64359948a129451943458b8e4b7a19cc5230f5d075678c844d03a90b3e07f8dae855340bc92842a180ca3e8c38c82ce853b4114b1a429b8e421c7c069429585aa4e2c9f286c0851f012c536428b8b6a3702102c2050f1508ee3dc83ed2d7507168e381c4840b282c3c341ed8b6628520efcc6718c216c451941c58ada1ea43d6833d0e4e4d5c293950483670b4c251920482ef26f427f416385420a3c500414ba2e61c2c1f683ef27e2153a0a1ccb7159608e462740f7892e127428f80f6827f4894091411f8f72033406783ef227901d683a936a80c715248094027852a1ddc03a806307020d1408f814300c6009c1c08075081232ccb12411f8eee01d40318381068a047c1ec88a122ee414c3ce87a8823f047c2b6813f00e9050e0a182950295055e644844118cd052e03183810eee01d408f977d0a7d050e3bb807500c60e0408f83452cf20a542048cb3209615c409fd67121dd047e03a931f00c759b403183b100ea047c2ed9306823f018c08f839b00ea052c3bb83451339047e1d680630762058cbe98fab07625f4c03a970d260a1db43b58dfd1bba58e2031c075023e018c2b68143027e055c2328aa9053a11fc6d188cb0b56537c24d97770d89055e03a866518a2515a0a1c075004e1204b5a413f875a018c2b6811f00ea0e7c1c2829b081212042d590672a4642d46de4063852a055c0908063023e01d41d68777047604fc3538027068a1a7c2d68c8126c62f6c6078c41161e5284656413f827e018c11d8142827f055c090807500c60eb44b4919722f2278c37b83db053a04ac102813e82af018c08f8075075a0a5414e823b12d205dc3538027073e2094640869f09020dcc0ab85ad192e53dc22082c1036628720bbc23b00c6058c14a8143875a01d44b4814282c701d41d691790f6e472c117822d02c60e145e584810811058e03a877705160a6c0ef411f80ea0eb43bb81630ada047c1cc876f0cc63e6c23290ef0bfe05dc8e0411f82c601d40e28295023d071623f96b4823f058c03a83ad08ca15b43bb847f02a216ac2ff96712a460e14aa8879d023d058e1ce829503da018c1d6807512d208ec3bb814305160a7414d8cb3059a0e5c0b18b25186a32043b4864d0552324c21d844108fe1c9424d8a1d0c2a07144de42a98cea058a11dd70f00e907b61ce81ec840b202450b41eda2f21edc1d691cb045e08b403a877705160a6c1cb81dfa0ee2c920d9c76b0eda3b5c226847b0dee126c21c852d163e55ec62b41639636077c63441519132521a09fcafb189e2ff4bf18c5680eb59b403a813f02a21ed4aa5923f159a46ea0a8c295027e054430a807502c6286415141638702586430a83ad0eee2634496840912b621f20a8c29500ea0e0409f877702a20ec4238839f125a5934a1a8a1f19490546031829d075a01d409f877702a206cc4c691c702c62e220d9c381027e0eb43bb8afd03660a2c20489df286a287a0ebc56d0edd06ce3068ab282c701d41c08777125a0a740a884090ae20a2c14d8f0f00c604fc4c683ad238e06cc0318777027e01d44c683ad14b20a6c1458269070259e4166816307b625e4b7c95fb0daa2c143d584fd143610ec5d68b62836706cc1c091c7140a1b94a79810f03b64b3c86c87ad00a21ec43ce94f10a09075637989791e32075416e89bd17a106ce1ed8163901231fa03ac29500c606cc1d6829d104a01d414d899d17f610ec23c8bb480eb0a741d6813f00ea2ab40d98b9d00c6058a0d9c13f00ea2ab403183ad0eee263414a8c2b07620a740b1c23b03d9055e6128b21303a4e2c666414fa86a141203ac1d70f6a055c1d6807500f65c0a03ac1d70eee04fc3da86eb20ca01d43df8205053a10c203ac1d702ae0eb409f81630f6a01d48dd836d036501d60eb8157040a0eb409f81630f6a018c2a5814f00ea2aac1cf420583ae173409f41df9482313a0ebc1d7027e018c1d6829d0536077c507899c83db313c629897f18b1077e4ee81df136a313a0efcad103da25fc0ef8be683db2b440f69309159507b6568930903bf30745f696bd194d075e09f8063075a1ddc14e815105160a6c0ef81ed141e))) (q (ReplayFast.packedGroup 6 0x3a2254ec8431e852a265418f4901aa14d42698e2901de2a7479c400395063d247a6850f151238a407580ef01da3ce454e8dc71e162a0c7a480d50006063c556d223155716747a5400380ae21a443287db0486000c0354a8b95062a747a44a8995063d247a6850f01aa01f45458eb100b208845444a8b95063d247a6850f01aa03140618a8b1e1603ccc2d8dc71e7200d403687e110de2a763fa8f4e953706347444a959b8e00d45418f490a1e5772545cf4d042e01f45418f490a1e03545458a89911e528c43285e70a6a133c2698a889517015c03c8dc6951340647a34a878c523d32541c0fd2d3129fe10b8f4c94ef3c2c6e39223031247047444a719a0e1e92388c7710f661c420a3d1c7283a051a537d3d527e529b65478b9294d706b4134470da4ea1c32170c2e105d63152531c3dd14c60ff2534d3c926c1298e118870894bf183450c4953824e08dc0f949098ee6254a414c82925d22fca414c0271719190646c84192d1d12a6546812f179d09363e086410c1e2424414864314be5394531824d0596127c213980309525b8c132424d849a297ca72833122ae41a2531cbe914bf1f0432087a32299296e2c5968891cf239c5c34a5980425d12529c7810bfe0ef2191c08106451bf606f90ff222112b637e84ac949b1cac29b4a4591da2b9a50ac7c314292906449901929c528063b987b92ba126263bc84da8b6328044c48bcf0b622f9251dc27b250128a69b6874a944f2a240354a21a2e61054263852722e1287602e80830a26431a50bc6a9088d226615182f088b317fc12f44398872283c022805308b215545eb44598f7e285a21cc7730dd24b5c13c8a17244a2264241848f08b25bd421c969b27e1116644c8279142e4894029965108b2405244cca170dd2226250dd045141d285e15190e4942b1b843a54a0f84f2009c1534a0b82425682471c6e30cba489414c8dab08a2174422d817310465db4471498d8f8a1dcc4c64a01931228424efc4d7203a1f3a4eec0db2e95276628584d121f9273e01b9286936b03a4846912705ee133cb5149ab879a4c9a4d1c803109e1464bfc94b4853b0c4414e499d89c650524ccd435098926363778ffa92f33a046df817f1d5525ae02b805d1bad259e015801f054d257e7a285191e99051e0a3951e92b71dc44ad486390c6416a4adc7b31eb9254e371941286df1ba43e1854b08b646ccb35922508fa0dba496c04b2b25245656a812f193523b6585812f14cd19a633481cb1fd9231e0de90de82a7170c463815308c25d52473cb930d522e32471d019202641a2468c04f054d231e6c68ec691834214b9a948484ab183c12a915c91331ed495d4783a23a443a20cc4190bfe1e0a431c09f0c2a4c2c44c82088833106439cc12b0d811bd6153827923b910760e583d88833502435786f50832107225cc4b900611bd633786c128121abcb3d8a290dea5022362d02f0061193672690fb1bb517fe01381e088b318240e6873883c30784a04812310fa1b040f0841d0b5a4d320f0d4090cca1164a0481e10d82048c37384632efa4afc3578dce88b31b040f087b911550786a04866528121aac357866f03c210743268a4d12f51076a0481232efa10720f0d4090cde0784360906f0d8a459c9e8441d8cde17fa0f0c8c12812048c36081e106ba4fcc16f841d08b249ac47684b9157d107604f861510c65a4220cd20d1ad50786460940902461b043dc841920f2048c37287b920ae118c0f087ac88331b94231841d0831230646386c111ce1b04a0482530d561abc337967b076a5f4c6db81212f364ecc65c46f58cde36dc2ff441d848e095c37287b920ae1bd476444198dca18543dc9605236e106420e9057201a0cbc1f781e111a22304015813915e612d478648d18dca1ee482b90590dea25aa460d2b71d0522ae1ae84ee9133043cb4441e187d60fbc0f080970dea39ba0f0c61503c25312431c257048e0d749f982df01a612d429e87008ebb533c99a82eb00610a2e56085b30b6a2d7a0f0c209021e5a249fc81e083db0a2c0f68c0089df0ed42774709a1d64dd486f449b8eba369a240c4810936078237ac6e505365f3a365c5ad13551b0601386c08d1f38cc3478e5e8d831b0497486ca8d831b0412f940910c61bd2365d4090cde1abc1a286c104be1c2436548638d820d143c1c70904bd1d761758eae8d83009c36046cbaefa381a360c3452812048c37287b90d82485433786af068a048c384875d2efa2344365475da38e048a384c70b14d51b0636081228d971aac35792bf19522b3cab28c948d8b1aac3578dc88d831f1491395148d4f1f147ff9372868b19bc01386a70d820d14a0486af12d24ba44608a8a868b5024a548feb0f061e049748bdf2d8e403c1c7839514c61d74090867508760d12360c6cb0d4e1b1438483f70d811c26a0486af29523712362c3f704be1b847f585ad229a15543e093cb0596128494a91668d4f1b2c1fb94090d4e1b1438446a78d960fdca0486a70d824afa353c3f70d4d1b2ea048863113222ac35588e311824ba436548e3a5d22eaa468c12311a216d44f2897a9157218c44c94090d561abc4558dc51183048c73e838f25d20dcc96481709157048c2ed8781072a4ba409396bf14c52266a0481230cca1bd243ec6e106d64532431c86328121abc355887d153a25a454d487d8cca) (q (ReplayFast.packedGroup 6 0xbb60be8f0b044e06147a1817b23823a24176859d1e96063455b42ed9c5205f4785822702f64704744803b2ce23bb40f48047031603747a2805d05da4a247a342ed82fa3c2c113817b23823a2401d96711dda07a40bc8101005a007c01585ab1e82086c3e88f37065626c417645ab92ea496c3db89008ac70cc429387468703043452d404785a2011c758817d1e1606147a184931e96060474484872a31063e1368d6b20522eb2023c1851e860b44001817b1e723d3c398817d1e16124c7a58047004e14b4113818f1d12158c33e828d0532117ca478115070216ac1369029125e1fb66b58bac8b57116c3079634870305ec13383811bb1158e0be8f0b044e06147a182d1000605ec2438f450a1a3ce47a78731008e38a406e856304ce099431283f70fea21b441d973306a23cdc17b8a0e8ac705f478581851e860b440c781e31c5206147a18f39000605ec1688f4f0e62121c7a2850d1d1200ec29b84cf02fa3c2c24992891e8e10a4c01889b25a514de06e90f50115063e24384932a3106167148185031e0cfc6e3805709ae00f406e817d1e1605ec0c5884323461f643f087db0c4a1f9443791fb112a14dc0f182f70e5244ec509820f1e8260f417d418f830a371c79c8e29157e135c3f3885f10d22254a3f82f705f23d4479b827913f20cdc1778f470d7261620c2c04505963d3c0138e2909ae00f421d80dd0a5a05f4785817b00063ce439881851dda08940c5853710ce1f948fd808d03c60bdc17c826704ca3cdc2d587c5141e54c49768aaf1d11061639884d701ba05ec0c285370317143c7a6418589ae00f406e886910ce21243f291fb011a078c0f482f705f23a2479b815d141e15dc337844a82fb05ec0c78dc703163ac40c2817d1e963a242468493008612547a28f431e921084286802701ce3d3c1ef8eed0216277c71481e709ae1d6c8fd82410ac629dc31587ed247a3ce443791bc93bf062c758817b02fa3a240c78dc7008606147a584931e8612547a4848d1e8a108401380e707be3bb4085807f0a1a084c02c8a6514ee0c5c4ef91a894ef063c1658dc681d703ac4224a658006133c05282cb13bf3d3c79c8731136a0c2489f431780fe3d3c79c8731136a14dc18d831710ce3d0479b881104f20c248ea905487bf043c0ac815f03c607e42bb8e290483135c8ca418b82f659c40c78dc713be3a240c58f4b09263d0c7768e891e9a12542468f491e9e3d144af805d0c56039c0f2821100fe5b9c42888552186204440e8869218e460c12087f507bd277e0bd818f1b8e010c013810d2e5205644ef8a65092628d42d04a65821a05ec0c78dc70086009c0ac95012e51277e2439500831f08c4033818f24463d2c2ce89de949b009c0ae49df80ce08c40c78f4b12be3d140c48e892446043406f817b004e296c7a180392506482a176c07d05da1f3417b8f5101120ca486549dd804e057a432c4211e2e11b2419c057042e143cba587db22211d6e26b875b23f520c68a48eec904f44446e347efa1463a2230fc02702c112b62858f4681f3121c7a240f5a1865b9a075c84f2dcd00a62888a4c8007000c5418f491e9a18ac78580f301f20b42001cf4d00063d140148e2901ea3c2c07980eb152a3d1a075c0f31b8e00d40758a831e92143c8d180f91e7203cc6e3807d00ba2a0c7a4850f01aa031406084cf09ae1fbc7a18f3708520c5c26386b9095a20c486688330fb6440ca1c921d043a3ac40bd8ead1dd912b617c831700ba0b641388f21157e277410e82211dda045475840f580fa01745418f490a1e035410b861f0aea431c2568dc701ea3ce43988f4e8c3f03ac5418f490a1e187c6e380f51e720c6c18b8f411e6e2a2c434886721861f9441396e51e8d209e5418f4901aa030c36987ef04f24aac3e682f7079e2ab404747ef899e135c4d384291e85187e10b8a831e92143c06a80c5095a21a443f8535099e134c26b8f471e861fbca2144ad80ce08c406087db243a05ec53b40eb80ba2a0c7a4850f01aa3d440758f3901f23c2c30f8f47084a134c29a978f10d2219c532885d0959187e7a880eb1e7203e4785805d15063d24413861f2142219443d86208c3f03ac79c80f91e16085c5418f490a1e035406286fb13be3d0c532886910fe14d430f84cf1513179ca214a65a18660ba413cf0b1ea201f45418f490aea03be3958f4e81d701f402e8a831e92143c06a80c1063a1cbc532857510d2219478587db111e467c07982211dda371c758921d022a209a014c0ef01d60b42001ca831e923d34287800300523d1c2178a891c5203ac0778dc71e720c7418b8a8b1ea23cdc43489a70fb613a454e4a899e9a2a0c7a4850f15121f9c3f687db10de2a2c79c80f901ea2aca544cf4d000600a47a3842f1512371c07a80f31e723c2c18e83171ea23cdc4d386d3099e410c95e86071d125d5c13c963295132a0c7a4850f15823ce407c8a8895832a2c4348abf8fb6513a544c0291e8e02dc5418f490a1e035454487d70fc221ec43790ac955b079c7764a899e1600d40338aac80532a0c7a4850f151221a443387db10ba1f940148f3901de03e407a8e2915673c2c6e38035155b487415a8aac80532a0c7a4831b062e3d0479b8ab31c5200a47a1944f156f121c6e34029a59647ec2f385e903c600a47764ab381d603b46e38f0b239a512c0bd9223220a) (ReplayFast.packedGroup 6 0x34b38820a801b006c7a4817d1e16011c0fe8e8900aa133c27384f31e8e3d0c211800d1b8e12542458f4b1e8a144cb6b946f1089003600d8f4900aa139c7a384f7099e05f4785804703ee3bb40fe8e89020a08040f18d2902fe06347588f4b05620bb4b6d92431e9a3d0479c85150bd20c6c070800c80ab0a3c00d8f4902fa3c2c02381fd1d1201546e3818d1e9612247a2848f1e8610847a7817f1d62257c0fb8eed05da089c01b807f020a3ce40708a03222e4a1418a8ddd15d5015602a817d1e16011c0fb81fd1d12080400d8f4902f6000c24896a3092a60dc7a58f4f03023ac416582272e563ce41b2855d031e148c3968f5080ab05f4785804703fa08040fb801b1e9234a431f917f0539011e00d8f4902fa3c2c0bd8003008e371c02a82670c763d2c0c68e890a92380a02ac0471b8e015c00d8f49276e3d0c0be8f0b041e089411482271dda3d347a08eb100fe05fc74492451c063ce426784e701c20c6c7a384230a2a1fc484f404780363d240be8f0b02f601049398495004e15247a588c102ba409c74481811d61006e0be8f0b02f6000c023801b00aa06146e392731042183444e835d04d1061602a801b008e05f4785817b0006061413386370c1a3d2c7008a9a830b015400d804702fa3c2c0bd8229044e0c14758826902fe45bc9228e8880ab05ec001801b02fa3c2c0c2830500aa0992182c01b008e05ec182927310421ef49068299004e19040ae8e88860b05f478582271d62006c023817b1b8e2bc40bf863d1d12380c85789250b82057202ac1850c4a006c02a8f450a1a011c0be8f0b02f6000c694824f04ea371c071830521f2564c267804d0a6a3d0c9158868860b34a402381850f8a0c4213ad273128220820c2c01b00aa3d1402e804702fa3c2c0bd800304ce09a4107822504520fdc7768f4d1e8201fc0c2882122d20bdc55d8f38830b05f4785800302f6006c13382271d6209a40238d291b8e05fc7448e0311ee42ba00dc0551e8a1434023817d1e1605ec00181fd03ee08047448eed0036371c0bf80371d62089c0c2826d05da09d47a1842106090c1e2938f46860b00dc84b42ed843a3d3213acdc700fe34a413a96db24863d0479c831b30b909d600191a0830b011c0be8f0b03fa3a2400d8dc7031a3d2c10080031a5218f43d2818523423d0a0c2c04702fa3c2c0fb8eed03fa3a2400d8dc71e9a0874312817f1d62089c01b8055020a01fc7a2842101c6143403691172346280c3f0831509a24a1443789711e8e14e429386fb1ea1006e023817d1e1607f474481f71dda041410081e300aa3d142868d2900820bb40c28eb103023d2c2498f431e9e006c312863d1e9a1e94b7389d3218617a44348f470fea13b41878f38803705ec02a8f4500ba000c023817d1e1607f474482ed030a3ac40c08f4b09263d0c210804103ee3bb410c807f0a1a0414532803f03c609b41148f412dce214440887cb00364d2490784470ca60dfc13a42ed808e05f402a82cb04373d3c7858f450a1a017479c81f71dda01fc10081fd0e620bb42058f4104360c6c4da42ed9e7203a47448eed020a078c694829d099e3d3410e8316830b05f4785944d0b92011c0be8f0b289a08040c241118fee3d34050c5e91e8d01867a296e508e63d1c6fd8aea80ab011c0be8f0b02f6000c030848d004e3d2c02a8e8903023ac40508201022251340c2c52d26d10446023817d1e16000c0bd8061091a009c02a8e891e96060475880a103ee3bb403f8487306e089c7a1857d1e9e096c23e87471da23d3418a8f390a1e08743138731130a26d2050c227004e010493980a1118249a414c864080c3011c0be8f0b02223a24857804903fa380c6e3806102f6000c0c28227244240943538266830b011c0be8f0b02223a2470190af0de60bdc0fe8dc700c23d0c01c80e300ae14b40bd80031a523ac47a68f4f0a1e08840c284eb299208941148eed1e8201fc1768f39063631da176c305048f566cc354185a15e07f4701917b21e62272088c1111b8d0186023817d1e16000c69480611d1204460bf818d15563ac2030c17b1c0607f427c84fb2992089c2428af0808f06147a182ed0656371c57884851c5205f47858061044a3bb47a68f4506560bb475883071e8e06147a18dc715e205fc744858b00a2042c1148f41008e062c067805901ba01f40bd8d291e9e044419781e303fe091c3e887410962556479b432f9e823bb40ae815b22522aa4a79811327021f3435c924b1e6d0cae1658046860f134c725406185da3ac402381851e8638a4296817d1e1605ec00180611e962bc46e38f4f090e0c1c7a0840704ca426c9184307831601647a68f4501ba01f431381110fee3d1c2698cbe82233d44575872b0b0901860c28f43008e0bb475880591c5203740be8f0b02f6000c69484931b8e05fc744805102223d041978265246201840f181ff0c7a3bb43d28f4d0216143c25587d11e8e3cdc21486cd06560c1c4d882f0865f34a4001817b02fa3c2c0c28f43008e0bb475884931b8e05fc74481110b160cbc95c8a4c865f011c0be8f0b08260bb47588d29000605ec0c28f430926371c0bf8e8902223d0402c8e2901ba099c0f181f5261a3bb40858f4d0a1e12ac3e88f471e6e1b34195830711310446197840726ce009c132923100c2296cbf3802b022237e41ec83072c01)))) (q (q (ReplayFast.packedGroup 6 0xa7402a800d0006371c24e80390a420dfc03787d7100646fc77692cf2a6206d41128e0524be54ac6e987c307ce15740ea84fc80df371c006806e86ff0c147a18039001a078c4ea8e2903fa07e47858eed23e20ad2182c29d00aa0034028848f0922120c6e38f4506fe3ac41828f4700365b947148855276e40cc0fc80a0860b371c7a283051e9e000c81f84290a3e11a42ae8a212d3606121bfc29d00a20154001810d06fe40fc27084290a3e13c42ae846914420e9491c437f9e8e0a742488dc700aa0dfc78580df09063d146e3800d2dca21643f0910e86ff0434028819113b90cbe427880308da005c0b6429d853a3d32152c4cf09d23d1c2859202853b0a947a58f4900aa0a740f1832f1d620f7c6e3844906fe3c2a224c32f0817428c758437f842e4802197c29d03c63d2428782a51e96189c0068221065e371c1bf8803081605b47858005214d0cbe1528165065e11247a1429d9e92143c1528f4b0c4e0cbc7a1805100aa0a7478590251d62102c1bf8dc70893121c2d4437f801a0dfa205c221001a200c43d91bf0c3a3bb42f38e0486ff038c8ed429d854a015414e8a4d04624f6a14ec32f1e860154086829c865f0a947a58f4900aa00347a686270a1e0cbc785837f1d620f7c6e397992a3a1f840f1886f080e43f21bfc50f0c4e1884073800d10ee2214435881f0a6a0dfc8ac432f9e923d3428782a51e96189c0068003065e3ac420582211dda07d470282250bce099c30e81a310fe371c3ed979888173d341528f4b1e920cbc758850f0c4e10ec02a800d043a46fc205880d20663d1443c88850fba16f430e97990bce17a46e38f470346410c7a786bb244a5bca197c0550006064411383df04ce0cbc6e343df821a010c0c989dc854b1744152437f83c6101a1adcdc7001a46b2152cf4900aa00341528f0b01ce0dfc7a1835b1b8e12340218f45004e1084b9483df021a3bb4758840baea65b9a1c0c0e7001a45643ad881f1c5221bc532853486b70e041ad44078006133c26b8e011c510e06006837f1e865e643ee881d1e16039c0f192371c5207e47768211047e18ac7a6437f9e160dfc758802707010dfe2428f45092628e46e3435b80aa2932152cf4900aa00341ad8f4300a2124c2428dc71e8a0a940ad90251e9a04047588e9f29690a967a48dc701c63d1400681e303fa38a401a921d0fae1f643f2808b26aa133c7a3842928620a941c08eb106cb268c7a6435b80aa0d6c6e3848d1e8a3d3c01384210a1a05740f181fd1c5200f426b91fb0a6e077c3f387cf1092285a1adc00d00065e643eb8803065e099c1138225068b0284758432f801a078c0fe92371c510cae3ed910a862f257c9054305801a13cc2708e2900363d1a14ec0272ffd05268518f0a80ab170c7a580551e9215dc0068003053a052490687951c0238a48348317108e1f7490e8dc7090e068c97c92411e161e8c316903b06090c5e0068310860b49cc80c8e4518ce0d14632429d80aa170c906829d0b0e3d2c7a48577060a0c5c24f80272082169a18bc00310a638a400684871b8e48743ee8847062308a42dc43058b861e5402a920d053a117c7a78f4b1e9200340a08311093e592c18283171e8e134c7148e031e1618b45238a490d56293a18bd019288e05e4bb643118282170c3ca8055241a0a74227845f00a23d3c7a58f490aee003424389631e8a0c141888f4729a6131406791c10b510c4600696e509a6215471488471c0616e43168f0a860b28b451986ab145d0a767a58f49001a3d0c97c849720323d1c2688a2b0453189c7a641dfa18621a41658f3901d21cc48dc417d82fa5ed452a417d8d562f8202ac17d00aa3d1c7a184230aee003492082031c5200f426a8445108a213442787e12dca48740d8cf45031f122c6e3405580aa170c7a54055a41a147c0be85770b5a4be426296532032008c20f858f1e8a16b40068d29093a01547858c831e9901560d1805482fb4834001858b0b0e120c7a7817d202a40fc28f855d030a537411585a2830b1ca435c8f450006034c6f683151ea22bac28d81b082fb12446e3920d09063d142c58f4b0aee3d1c7a68425001a320c00d8f0b1c0638a2050d1bf1dd9011e6e3801b884a144ca38921c801b05f478580471b8e00347a58af1031a1fba006c00d1c52011c6e3801b1e9212242478f4512be21947a1404780363d2424a801b1e9205ec248817d1e16011c31c80a1031e165c02180270309063e050801b1e92011c7a68f4b09223d0c24585550f7a3d3c7a284212dd221443e5802702f605747448dd908921abcb4740a19e96006c7a484911e860284744857d008e609c0be8f0b04923d343128003091615547a78f4508425ba442888550f96211c22485b7024652a435786a5192902860f1801b1e9205f478580471e9a18e40bd84911e8607d42458549004e3bb47a2821d2dd254044289729157220440809757202602840e0404780363d240bd849102fa3c2c69480471d12010c245802700aa0614a809729022604342d3418582ba0564089858e80ab009c3d1879d03fe1fac134903902ba08a44608b1520c5011e7a5801b1e9212447a1817d1e16000c09081811d62089c813944d306e011c3ce861500aa3d1c7b8851f293e0d6c58840559e960034714817b09aa316c3c981de808f05ec090817d1e163d2c0c08eb1204e) (q (ReplayFast.packedGroup 6 0x3be1018f4b02ca011c7a18013000a18940068f0b0086371c0da80550fba211c2dc85770891010e021929b0c3d015601c82b480a3001402880472535014600980511c5201541bf8eb080ab080c0b2846b0b51014623580551d62257c0284055808e3d0c009800d29be371c90e87d7109e0152028c013008e3d0c006920b10aa40cc8df8eed021e065a023c013001a03bc7a282111e924edc71480511e8e011c108821e80a308447a484911b8e10a42708013276e38a4028800d243a1f5c3ee8803108e0a942bb8469068a0a4c0b042a584063d2c0028625001a16e2108c0ef04210a7600983e68423080c29680052a32190a077cab701de120c7a440ef853a38a401a8211000a1894006921d0fc221bc15284cf09a63d1c2929019031634c4394830701de3d42183c52d084e18940018f4f0fea3ce419880d30b8e3fb41b842a5801a48743f0886f01ae0014312818b0a690a76009800d276e3d242438dc701c61e0c14e4211802600143128003042238a470093b704323d2214ec013276e3d240018e01000a189407180a0843300342438dc701c60a92108c10d1d62043c776800d090e47cc6e34203800a175400985e11499052600980050c4a00342039799223a43f2009c0050c4a00340f180131c5201240fe81f91e163bb403f821104323d0c1018f4901ce08fc40d87db2f32371c14e8f4b091a05247a28eb100ba14341c0429d800a004c714820303fa183c2d687b70c95080e10c8f43002638a40fe8f0b03f23bb4108800503c61894006829d1b8e037c101429d891600147a2854904323d0c0098e2903fa3c2c0fc8eed042201240f18005000602941868625001a3ce4072823f1036430c02a4219802638a40fe8f0b03f23bb410881e3000a0864241829d060b12446e3429d8c4a003406f823f103a4324c0d83091e723cdc4af949a8433004c71481fd1e1607e4776821103c60014312800d1e92039c11f881b0fb6209c7a482191e8a14340098e2903fa3c2c0fc8eed04220014312800d03c6039c11f881b10ea124c7a583271d620f7c2bb85b884332adc0098e2903fa3c2c0fc8eed04220014312800d03c63d2407391fe8143133c27484ad0a69004e00281e30c4a004c6e380a11e1607d606b800d243a063c3ee410b891e3d2a050c01303ea3bb4205810b043200348c98dc7001a1f5c90e401381423d0c0f18005001a0a741828f4906563c2c0fa8eed090e3d3c7a2850d21463ac410c810b002640dcc15831525122bac183896e86570c1400280a11e86124c1188642864f084c8ac832f10310c1605084911e850a7606e821f89223d22050c0a101ae036c6e381b185963ce2050c1e3000a18940508f4b043e3ac40d88495091a3d247a2850d0eb506c60f18625001a371c91b8f490c763c2c0d89158843f02847a5800503c618940068f4d0292371c91b8f490c763c2c10b8203847e06c6195881a829317541ef40a1887600140508eb1040605240d88dc682933bb40028625001a48743ee881d16920522101c0a11d6210ec0f1800503ea3c2c10181b1a5360f7a0c7c81d14fe08fa050c03d03c6003405088550fd201548fd808b1e8a3d2426784d51e8e40642f3818f1dda086440a418f83c607d47a68f0b2a3a063a050c1e3000a18940069033103a46fc8ac8eed03ea3c2a02ad6e91e9900160068055053a0c147a18005043e078c0d884cf09ce38a401e81ff1b8e122c1ef8f451d62028404583650fc5028614e800d043e078c0d884cf000a139c71483051e8600f40ff8dc709163d1402a83df1d6202c406c920b1e1621540fa9033014107fe90e80d7246506c614e80050a3e000c2ae821f1a5206c478581ff064e0e942459518874b147c001855d1a525202193c495290106c67a7829d000a147c001855d036238a410f81e3060a3d0c00683271e8a10841d28f4b092a371c90e889f0fae0bdc42793171ea21d0c79c82f908723cda1d2c3051e86015414e8005043e147c19385ad093a0f7cbb485a6864f078c244848b1e96080e1d28dc683631ca410f829d000a147c1828f431a520124101975903fa07e499482f71e161e943a28eed04223d3c39f8f3900fe3d44072831d22260c9c0d8421f800a0a74001821f09ce380210fc055043e371c1f3c07b1499087e714800d243a1f5c401821f068b04340878344843f01540cbc02729dd001602a8005021a087c7a5819707ce1126027815a87cf0c147a18055000a0f7c6e380391e8e00340f183e71c52487406b84d524650f9e002821f1e9604340cb8055004e599a10fc21f1c520154002837f00aa00141ef8305043e38a46e38f4303c607f478583a5aa3a3d321bfc10d004e600210fc055000a0f7c18285ad093a371c7a18f4708460a7400689d5243a035c26a81e30fae43eca39885b05ee19bc0279025141e3c2c79b81e705f2087c7768f391ea208ac8c041d5862a034a002cf4703aa3d2c027800483ab0c147a1829d001a12542448dc71e8a144ca3e40059d623d1c1828f43053a00340ea848b1e8a5b9442888550fca40cc8df8eed000a078c0fa81f91e1638a401e80d9294d0016006829d09163d14b728855206646fc77683051e86015496781a31e16084c0b6800506fe133c26a92731c510dfeb728855108e21443e583051e86108c00684470d822a1c2de41d58b5a3ac47a383051e86) (ReplayFast.packedGroup 6 0x3d24313850f00d634c43eb87dd108e06140b78162830b213c3138f47001a14942938f451ea21cacc17868d0f0e16f20b7cf4b01f23d243138dc70a1e00340028e89006e01ac3f0886f0a6a133ca2185e70087371c7a58f49000a3a24006803700d61f5c40194491d6205bc3f0886f0c4e143c24f80431e9d05be0028e89044e08ac4188f0a81f33d2c0028e891b8e00dc00680030a3e03e40b7855d00d61f5c4278803111a5124758818b207e120c7a2895f1e9e0614239820f045e2bac3f98f410da6566a0c5c51f000615747a580051d1200347a1857d2dd23d14ab8901925ce062c78581b70c5228da0c5c6b90e52000c3a383150e1e3d4428e870282df147c0028e89006e00340018d29099e139c27184e51c5201ac0ff87d703c607ac0f4883f10063c2c7769449130e54ac758831507ee5b6c9368f41077e088c1f140f98c4a3d2c0028e891b8e00dc006806b0fae1f74401887b108e512475880f902c74cb47a140f98c4a371c80a85e7000a3a2401b800d00063d3c2418f4512be278430e8f510446462c7a040f5af8601aa00cc16f05a205bc07c82f71b8e03d402980051d1200640818eb1001604040b18f4901ba00ec006800303fe487426987db1e8e364413c8f4d1e6e143c0c58f0b0ac6284c7a88f4104460c8a0b7c0051d1200640818eb1020a3bb4080822b00f605e207ccdc7001a227a00cc16f0032127c0028e890076003407a80f90032371c90e87d90ffa04cc1c681350aee1f5c407889f05ee07fc26784290a4a55c480c91670cf60b4437185e7000a3a24001968301a6083ca6d944103a63bb200cc0f5090e3d240b78f4b000a3a2401d800d003204d440088790621063e31385b880333d240b781b51e9e00147448f4b0af2006439881b080333d247a2850d02de3d2c07c816301ba0014744803b001a000c29c818f10d2219c78590c30ffe21d48668473114604cc2de868115d61a0c34480190246149ca7886990ec21ae479b8f4106ee566c16d41b584523d2a0d1c2290a6903e607a800d000a3a2401d8f491e8e134c0ff8dc7251203e20b7cf4901ba0014744803b001a05bc6e381a3267e3d1a0d1c16101e905be24980f59e923d0c00692371b8e0014744816f1e9603d42468f4481eb47ec07a87e682df47ec3f387ff01ba15f48ef80170481058e7a480dd000a3a2401d800d02c63d2c0b78f430afa47ec12087e7002e205a0b7c16f02c63d2c3948f49000a3a2401d800d1e9a189c2878d31156d05be7a4872902c63d2c7a2850d000a3a2401d853709a63d1c0c78f0b099e03740068f4d0b52189c6988dc7033205ba0c7c0dd001a18b4a70818f10d505be7a48f4b1e8a1434394800d000656d47a78f4d0c4e14e443490c310ea11cc2de85b915d6048c2bb8527049a5d0c6f689d12ed207220b1c7291e920014744803b02c612347a2816f09263d0a0b7c50d09ae14da0b1cf49000a3a2401d800d1b8e48dc7a181ff09a605847a34047800a3a24006859d008d01860b1848500c1058e274800310a60014a558003009a13a42148469053242c2030cf45009a13a40018853216210a40028e89001a124c24785c31b8e3d247a78469006e038c286829100d605bc3eb884f039a01820b0c00d000601f42428493091e3d146e3896b1e923d3c071921d0a1a1f5c427846d08e6005c57581610a4e3ac47a6818b1e16058c3a34197ae860e6a0c5c0051d1207ac31581f482c71a6418a86ff1e810586006945102b740cca5a8f4c82b301f40028e89001a000c0818221214a52dc18a8805130e1f9495e8f0a82933d1424a8dc701be00147448037001a123c0358f4302271f5c427831681df0034198833d1e723d04072823c80df040ca4e94b480a35ba4ad991de808f5bac7584043800614e43fa872b1e7221047a84013af3244744ec4005800a004c0238f4300863ac40288f492536537c6e3818b02910146023800500a24a6c0218eb1021a011c7a182031e96004ca6f8dc700aa058478540518fb21f2c0288f45008e3d0c1018013000a000c24585490aaa371c7008f4f0f2e00e4714806f083e10bc23d8f4709aa31bc223406f80863ac40868d2900de1db45ab406f80a23d142458dc70006004c00285491c0238a406b80570fba20743ed87d700863ac4312800d21463c2c5a48eed27262cc418a8f4d00de188c2fb8f4680df010c758800516620c54086822b2ec2004c93693930006080c0288f4521463c2c2458dc70a92380471480d700fa015c7a686450bf2085c61990c705d214741e987a71ea1010e0238f43001a010c0878eed01de371c01c91f100dd03be02180050406011c08992ff0539017e2458f44808705940238013000a03bc776819700be010c6e3405f9e16011c7a182031e96004c0028625001a000c0338055036a1f7440e8b491c5201248448e0102b6056402f8162832f03bc77682031e96004c0028625001a46fc406903310f21f742dc857702c2371c0d18a4c82c3011c7a18013000a00340019799243a3d24714863f21123804492980081df01640238f430406004c7a6822101de381497c84490346371c0b08f490a1e05220b0c013008e080c70292f90892068c6e3800504c2179c11280511e8a189400680031a52148431f8987062a013c8e290171c5201f490e80d70fae4ddca518f470a3a10bc4ce96c91ea1))) (q (ReplayFast.packedGroup 6 0x4edc42a8f43108e4cb2051c0411e16089c0058f47000a3a2400681792ce24b4c93081171dda0e7c2f4853e814301047858061044e002c7a38f45084a0014744800d0006409c1338dc7033a00dc7a5801b1c5242f49db87cb1e865b5c267835480df0104785800b1e8e0014744800d006e038c009806b1e861f844378535099e134c5bd8e2880c33ac40058f471e8a5b940028e89020600340ad885480833d340308f490c56039c0058f470a2a0014744800d00de3d140208f43007e108c26880130a6a371c434848d10925b547a5404180de3d1403080411c523d347a4862b042e00147448003090a121c7a58dc70146086489c406f80c201047148f4d1e9218ac073821700163d1c0068003084a02bc7a180a11e96228c42a90c3103a21a403791ee815f002c7a384251e9a01847a4862b01ce1454268853510d2430c45140a180c201047148f4d1e9218ac0738217001a000c249835b103621a4037823e80c33d3410b800b1e8e0014744800d01423d0c01f80af00c212542448dc71e8a037c03587db143901867a5800b1e8e020c0508f431e9a145410b80af00c2371c0028e890afa108c006848b19063d12057c0af01d6371c0028e8901423d0c01f800b1e8e3d3428a800d00d61f5c3ee884f108e482c7a284891e9618a499640eb80163d1c0508f4308463d340028e89001a122c24a8f45304a3d2a050c10b01423d3410b80051d1218a418280a3806e0ad486a91868143001474481e303d64edc714406f83c60284429406180ae037c845805480a304147764047a176272c41a4041800a3a240f58018801701440238e2900823c2c0028e8903d600640a4800a80a3010478580471c52001474481eb00321224005404780a2139c7a480411e163d34315850f01ce133c023916280bf1b4c802405180823c2c02f8f4901ce01447a1800d1e9a085c3158061047e078c9398dc72f32011c3eb4061808e206202fc0411e16002c24481488083001474480511e8600fc00580031a52018471480410a3e139c31d84890aba3d1424a8f4f00be03340518f5100de602a051c4e70a3e1cfc39d8ded2dde56b4263406f9b8e0034bc5405f8016010428f84891e8a01447a180051d1200340018dd50e8e3d344af8eed1d62041402f40419e9201447a1800d008e1f5cbcc80411b8d011e0288f430016213c40196e71e8a011c7a6404180c238a40288f43001601042468f451e9e0174b73850d03be133c5b28eed00fe0bb4532406180a23d0c00580051d1201840d5806f1e8a12547a4801901ba135cb73850d03c607a48618eed10d24cec677406f80c212340054061810a01447a1800b001a371c06b80611e9a011c81987dd221501866e380511e8600140068f450226289a02fd4b5101a21649054051801601840b08e28801703ac028800b090e3d0a005c06f03c60144217852500163bb47a6821d000a3a24082805f1c523d2c006857d23be1fec400880f10f207042f384c509ce063c7a4406f80be38a407580411e9a002c7768f4b000a3a2400680030146139c2748f491e86189c2be85b90c4e143c02080030146133c0028e89020a0034439887110ea1ff4401886923be512429a81e51d6203a478592571e71014602f8e2901d601047a580051d12000c7a280510146133c27384e91e9201bc7a140519e9a3d2c7a280051d12002c776810500be38a400681e300a201847a140eb9e9a017c71484a31b8e03e40b180e11e923ce4273828e80df03acb6b400b9e9a01bc7a4805f1c523d2c25180051d120034313816302de062c0fb8f0b042e0564073823f1036206440f90b710ea21bca248eb1045604540058f4309d242840c2800301a603bc263400b81ce189c0068217047e207c437881b10ea1ffc40c84a3000a3a2400191512142002c007818503aa090a0c5c16f00be38a4251806f1e92058c7a580051d12003493984e91e865d1c2be807b139905be02f8e29094601bc7a481631e96189c28780051d1200340f19273099e13a47a1803f0afa05bc29a8869109221d422586c10b7d05be0378f4900be38a40f180e921e63ce20b1cdc701c603e2037c05f1c52128c0018d290a3e139c7a6806f0bea058c0f192730146451c6e380f90046038406f84c71e723c2c3739243202e54aa0b1c06f0bee017c7148f4d09ce3d2c0b181c9044a49cc9db8f0b1b8e54747a141638006017c71484e71ee20d54037805f1c523d34273851f1e96128c0fb81cd1e16085c0ac84c701de371c06f80f881df1ae418a80412d4600c417b82df04e25ef479b82d92a8a03ba0acc629000a3a24006841f085210bc7a18f450afa434a037c05f1c523d34273851f1e960014744800d2da6511480c84c503ee3d0c7a2841f304a3c2a02fc06f1e16017c7a6406f894601bc0b18f4c80df01bc245806f090e3d0c29280051d123d2400c84d703c607a4776816f1d623d3406e850f02b101be7a28f4b000a3a24006806f09223d0c2be818b1d6206647a696e910a21ff4a1e96711dd9062e7a280051d123d34a2490352dd101be7a28f4b000a3a240068f490032078c0f48eed02de3ac47a686270a1a0884037416f844a40b481381152ec24b6202fc4a302c600147448f4b001a036410b81eb0c52006411f849110363d0c86196e900bd058e6e380d701f33d2c7a380051d12371c01b800d01f2) (q (ReplayFast.packedGroup 6 0x87e0be8a5714a208763578828843724dc1e9421980a61642108c6ed2a51083ec26825e84074aa41fd4201a2f2465c3d396e32b0216a4c1685ca83ff092c1d841f5839615a48f684f10dca3abc3d386d883c3085c28e8500822304440fb8fa083171f0c374877303165ae20efc02707790446112811083ab00d40ff40dd81ba4d520d5c0cf035505ae078816a83a7181c25941c9809a2e4a0dbc22d135502ce38d80b2836b15bc5a841b1b02e2f320d5c0d11ba1068eb6882d31fbd06760ce934716fd06760ce81a316f21de43c381a316f21ab43df8b7c83475df40cec8cf1655066681e8825122d063e84c873309a219c20a9c56502a5062e3708773087251643864185aa0e1e8caba416f98b23304a568ad682b73a6c7cb8de51cd23ef40ad8f3282c7117c33f41619732009c9748b3682b707aca7a41598d1e39b20a4c0d726725eb209dd68f0d822362088c1f71541042e14d891080874ba401f4041a93e15740678dd1067100fe0888043008227f401f810b13e9010602085d902750106a3585df00810446088813b82b227d2088c149022227ec4b489f702764d7c4fe4149827627f4088866513f504ee08895b513f50446088934713f904460a4811102461ab409d411182220a2c3c581230d5a1974bbd89f68223584c0884159807e27f43d99061007e173c4fe403f807e11620a4d3c313d100fe01f87bf13f500fe3c085ff083200fc4f6413b93c627da01fc9fd2f7227f4357803f13de23944f989e3029100fe09d89f113fa1abc01f86cb119104eeb5589f30a6227f4357856502b604ec0ac879b0f3a5c5c2518891137e00fa0adc6f70e3259cc1dc415993fa1abc4f5813b0f560f6c8368fe51392276c373924e829327f41dc8651024619ca09dd19702461e2cb87828a8227114478741118532044409f89ed13e614c44e489db0e6640f437b82d32da2565c35e83b8822327b44f98531139210ec14c931113b5042eaa689f70ef21e1c35686af13ee55344fa40f98cfe197ca6d40f5873a53ba077c0ef0a2a14747e440ef9f8e145c7e940eb86b22972073c5550dd217243e0824d0e91038e3708a292da102be3da86eb0c0e02bc25d87a50eee1502057c6eb0c0e1e9430387650bf102b663689b8814b098c127823b2876034a051c5890411028633b813e80d75a3caf0405197f21aa45f6404d809a3784030806b00a2028447189fa8143495402692db16cd01be3dc816680d7048c026878b0f0e49546c9406180d601841dc804d16ce590c2d989fb0f6e45e491383f307e21924069406b809a3782030c04d00c2364c35c84de80c31ae4091869080a32e1402894a917150146030805116fa2e140f085c9009a2d9c46f89fb0b663ec43c083bc80c301445be8769024501460268c2316cd0136028804d28122e12026c299009a29e49068b5915ca0a3414f894308be48941dc903d05a60b5497085c31bc62cf44dd876b1409014602686c1170a117c09f404d809a584c5c2404d809a2df483789fb0b6a1e2c337970f2f750136b87955d0f022e2c3bc80190f0d010e4fd95c50086288c4fe4043809a44dc021404d86d6288c4fe931d00874abc020c9ef13e64d1ca5789fd1fde27a201fc78b13f900a62b0813a803700bc01182a680335eec473401381360c4a006c0270aa5002e3dc94fa800b065488340039e9a000c7a1801909063d240058f47000a134c714804d099e01047858b651dda006c6e380e3002617a40214005801a006c6e380051d1200dc00c80031e86120c7a480e300d61f84437800b1e8e142c00981a31e95000e0028e890036371c01b800d1056001474480131e9615f4006801b1b8e002c7a38423006e010478580030f961ff422284cf09aa38a41aa81e303ee01448ef4013800a3a2400d8dc7006e00640208f0b00163d1c041800d000612242428f491e9e3d0c0719799002613443eb87e110b621bca4c92cb237a00a435c8f391ea20c0c29486991e9a3d0430d82468037006424380611e96006c7a4800b1e8e0014744800d1e8600fc21184d10afa1114422884b10b6211ca4c86b91e9e048c2dd4061891a006200dc48b00330104785800b1e8e0014744800d1e8a144c030801b03c6006403784911e8612547a5920b10a21ff48ef810122f901be6e380051d1200dc0058f471e8a0034be440199e8a002c7a380051d1200347a496e510b21f8400c932f1b8d00660058f471e8a5b948618869003218947a485131e9e1fd40d84019800a3a2400d80411e16078c00c8e2903ee3bb408282011e9201841138f4500163d1c0068d292dca2144408806f015a038c07481c11b8e3ce40cc87d5289a0444921841306d643847a8830f0f1e3d3c37797b080df002c7a38f452dca21643f0801b00823c2c0f180191c5208040fb8f4900c20014744800d00064c846e387d5289a01bc26780a506ba086a037c0411e16002c7a38f452dca006c0f180191c52214442e81f71dda5a947a6401b80c23d140208f0b00163d1c0028e89001a006c7a4806f204e371c01b80e301e901be00d8f4900823c2c03082271e8a002c7a380031a5218940378199014238a406e84d31cf10286939827509f260c2037c01b1e92002c7a38f450a2601bc6e3401b80c23d140208f0b00163d1c0028e89001a0284312863b0c723d2c7a680a30332371c00d8e292dca) (ReplayFast.packedGroup 6 0x31c3699722818f062c899865d0dd250bc36b83c72e360c44bf693fe816b0ce4974892a801f031c2e28027024e01fc041800f12264a4c08e400f816a031c3d9812705c6003c0db8129116e4f044984129935a264c4b097131175003e093800f00fe020c46e929311b502d601380b50252031c3d98771260104a60138127001e01fc03e81f10252237448992c7130507c600782e300fe01f446b81fb121504a6013800f00fe01f40f8822d03de04a411a88b6845b26b446d41f18bc6031a093c127001e0b8c01389d711a5049e06382e300fe01f41c681f10f66049c19581fba58e2572093c1f1253e031c0fd81f113ae4efc7428127001907ee4eb893503e20b8c94f892a83e30b8c00788d713ae238406387b32e26229c0dbd3a9018d049e4eb8027033a048409392e70bba22fa08ec027121d031e08e82e312ee003c475807f00fa07c40f7929f024208d44d488cd27de031a08ec00f11d60b8c4bb807f00fa265c94f89a903e204844d693b91321031e4c892c70609003e0078949001e4ba4182400f85c64c740078247209e1ecc06389932e260eec45d40c78f66009c03f8083016a493c06392e9252624c2063c07f01064a4c487400f818e003c1518965023a25849a78959004e02d497992a712e5047601380b5023a26b44ae411d8f66493a055c4e725d5003e063877100fe020401387b3001e587c05589192a3e446c08e8ef923f2150c34c8ee926f6509c03f80810d8e1c2c97a88971dea3bc4315896511f20d1c4d2411d8da62eba055c919258208b41fa400f8f66009c3b8811d036e07ec06387b3004e01fc04180811de62ebc19a800f016a37aa007c08300fe020477980c703f64154143828500561d4477787b3023a1dc40f180ab001e401c88c8f032dde3bac77d82f51e02247c1f083bb105d0bd61e3877100fe020cbd28efd0d163c120fdc0c700fe020c04088fd03f63bcc13c8ae883f70c3c08e41b783f602d43d2411d923201f404180811c764c5450340c78ee2020c03e8081018e091c18583271c76281c48c951f25823a0c0db802b023a44bc17a4327ac3e091c0638771064e509c4ad8919036e2662193c30b048e563ca8f430b8e220c2c0638a07010601f40408e3b079e2462185c247018e0c2c067832f05ca5f14334942686171324bcf82e5284e071c1a942478ee2009c3d98246818f1dc401387b3048e031c3d98027061e027c3b8807f010602041938613249e032c18596211de50c9e03f8081064e26b44a790e912250c9e03f8081064e2532063c30f012a026c04f807f010602041a280c72c420c2477940c78136031a1a2d2d105ca0e241eb83f302150ce6013890a861f1ecc187432f8ba6132a187c1fb0ee20c3c3d2412980fe01f496381f1025200fa195c0b52ec50c9e874890e82b30f1c03f807d010205641938e0f1c4a38b4a4a86851c6905661e3831100fe01f40408e191c7e52540ac432780fa1a1c3458e610da638e2188c08300fa47dc717430f804e02d2182c027124d0b8e0139405124e4e24a7f8956848f02d4a2c42058452081211bc66f0f0208dc123940902461efc7f585af05c65df411442e3846e091c7f585b52812048c3df866f0d821abc837970f12f5091e0138781048e048c35787bf0391027630a86e5301e141c04e84b8848f1e2c01382370b6a00fc2d787870ef61b048378b26846f17fc51194092952048c357977d197107465c38b692f3a15ea0c0d2b913ae0fbc240414b848e06720a0cbf112f103aeb8780eb028217fc9a388290c9e5a040e8414181d605042a786e7268e009c0e8845f027a170c2b282a508c6052c9c482e3062e32dc565823703010b8e10f872514a906065c38acb194e3074193907a828303ac1ae80eb0b861594a1580eb0f721bb4bc98f8081d75aac9a3813d004e074422f85c30aca050407587bf04be0caa075c14114fa48349a3814105c60c3c0e8845f027a077c230844f0b8615943ba8269060a3c7c188858d1cf61efca8780eb030240bc1c28ea7022e00c2188c6ed0eea4842187c6ed0f6a5d8a171c6ed241a1dd4360825f0c26054c17197bd0e1e0c443a083e90981050609e85c3241a1594187832f0d82097c1c9815302820c44a23817930310cbe1879347004e074422f843b027a20a4197955f17f24fec11e93be865f557c0e4430fa68e04f40e8845f004e170c2b2830f06572e1c52a8bed06ea0e44193c121024e0e4c565430f861e0c8e5c88cb5269632c2187cb910f1216d410f878683a3009c0e8813d0b86013ca808a591bce1d5a075c1df04d2097c07583051e3904f603d8b5d061e074409e8fec862300bc188431797221e1c12192e92f750c46373866b06210c5612e8fd686230b8c183430f889e15949cb85c30eea40bc01881730b490c3601889b92ef10c1e36c96d90db90c165f18b32860750b4a2a42ed8cbe588a174c79d20890b6622c9468856b1ee41b495ec854b1ee42b6976d0f52534c9c487ad2ce208bc23c847d285a22849bc8179098e1b3c3d083ac853b33fc3d24293949651a213ad5a90339099e8c28263822e5542127cb2d025e2a12126c1231531092e01381c8848f43ac0b04241843e009c00c812d0452049c09082408487381c357899e847b087c0138019025a08a40938121047a090652583a0847b292c11dd7a1159508a660497a71a41))))) (q (q (q (ReplayFast.packedGroup 6 0x9c413b8f3f045a1f8c04584cf18a24062116d0d721520b6c1ee909283e348bc74681f11e2a07ee0c4801483e303ec0cd90c0828f00d47cb83f7028d05be01a8f9707ee1ae40a3d571099e513c3ec87df0fca220404581e32af6048cab8904302de1ad2031c5190a2a07841fb851d05ee0d1c0f8806305fe40fc82195711cd2395c091927f0fbe220435a86b70d02152c0a390991999018e17b842f13f20fdc05886b90d9e07ec27387071c7a08bc11f8e5507f2388c07d822700c609b20fdc6b905ee27e41fb80b1203207ec116822f047e39541fc8e2301f6089c13281cd02f108fe3d38235a0c2077a117c3f702f6066c0ca8a271c461f5c1fc8e55067a08bc15f91d91c61070e2f39671105e385c72a83c1038508b617b975e83f738f407880ab2316007c8c28f6483e30bdc28c851503c227e428780b101720be40f886cf03d307a480c8483000b021417c8f6725f249fc3eb880f03f63a2c086800483f7179ca208ef72ce205ec0cd80151e2507a604282f9006a133c27087071ece49fc3ec87e50116078c9c9922f1dee07a474541f19ef600d481f90432ae2048c7b384cf24fe1f643ef87e51102022c35a81e302df1a042a58549028e05ba0f0c2f71f8a3e3c0f08e5d05f227e47b641e185ee04920dbc129223506c60f1816a82230fe40888fb4826f0fdc099c1a1024f173c0ef411187f20bdc0888e53024b012c055411185ee0be44fc8f62820f040c28a85190a1e1424083812702663e9c7e5965f1ae63e340d0859b02221dbc08b8135105e0492088c3f705ee23fc88d8f6b29a20be47db8e5b07f20444794413387ee167c099859d1f5e3e546bf81371e620fe47dd833d231e08bc1fa8e99077e512c3eb880f23063c1c1e6876f28521b3c4b680af0e4d04de6bf82f7033604d43b788ff22363de408882f91ccd04d608b9184824f14240938fc3026716747ea4127824e3ebc7ca8fcb085e1a5c6bf83f70b3e494c1338f3107f23eec19e822f07ea1c641e6937a824f0bdc2ce8fa71f1a049c47f911b086e199c7b5811500620be40258e5a824f06846b98263095e20bc11381259f6e0fe4794410787ee3b340838ee0821342fc4fc8eba820f173c2e881de82070fdc28c850f05ee0eac08181071d9a3b542cc85cf279a077a083c2f70756146428782c90b3a3e9a081c3f70a1e0bdc1d582c91f5d00ee7728fdd002f16747e74015801e049c10b81eb01b2512c3ee881d047e18ac3ec87e5257a5b7c3ef88810ffa1f5c854889f007601a43ed8125026604dc00b801502060424083857f27ae55ec26a813507f60be41a086c3221a14640d883a707461df415741b1a1520ab40d84135842e01a4315957b215220fc86b805724ca0becc1e8519026a0f7416a9093036306c40db87890d6e1a520dbc7550ef21adc34941b18d6219643c5877f0ec104d619082db07ca4f9c35f82af0eaa0ea2092c21703d60364a2587dd103a08fc31587d90fca4af43fe87d7107e227c01d806900ae04941fd82fb0642434497483e4824b003c06c81eb00760d0409a838f0c4604941bc84d9087a1f1a09ac135026e041c1c7418b8b3a3dfa0acc4891d8104a60d09670824f003c10b81eb289600ec03487db00ae14740f0933306520fea071c0c305de0bc41c382872b91031e10f87ed2de606c43548828816b1ebc18f8646810751ac0ef408187d61ebc18f945a80ff3cd474e81eb1cd501f6013803f25d22842030cb5b14f6021c5734025873a48bc027815d14b2250c2d2400f80fe003c01280610ef61e1c356977d078d0186012807d00c224ec14c92e511e1018603f800f046e52a44f183c6804b01fc0078061128a020449d8237295200941e3408180c2251403f808107b645ca040c061128a039c49a807f0dc21974b3f9475051a01f4040906d20e2235421888ae80c301fc3df800f0102009c97480608103003c03e808112521dec3c3807f01060fec1ed80b512aa1ed4385908701c60f1ca548950816b003c04089290ef61e1c03f86af0d5a25441e3829902a1020e03f807d001e0cfc0b48955068e1abc479829912a10206040807d1fc6009ca7f890480ff003c03e83f704bd01f603e800f016a17fc49d877b0cda031c00780b500fa17fc4d9407d804e031c03e892125d2251203ec07f016a003c9ff9723053201f4091813f0bb6405424190c9078e5c6c188407d816a4ffc14c9723010601f404081272ebe38fc4fc8e64824f02d4b9193ff0a461ba414687c3053201fc041808108aa049c26695271eed031e00780b50bfe009c09480c725d224ea063c00f02b21e1c35683c70f12031c09187730cc616b46d5847f131504a6094891a82b3003c3bd8159004e24120acc00f0ef602d4a7f93891251031e00786e309b501fe03f9389016901fe013807f0102031c482890706f60f22094c29925e223ba063c0c7001e04a43bd815929fe25520acc0b5001e1e1c09186ad00de0f1a094c07f010243a44944127816a04761b58168818f02d4ae280b5001e17fc063893b0ef60474091887d0bb6266cb5f9011118504763c3800e818f1f0c007877327b21ba4a2c835505324ffcb91828d1b5600b408e8123027e19742ed80c7090612f4b8d8158823b020c03e80811cca269c71f40c78cba062c3b986e90f861e9403f807d010244cc0638415023a0c1c2fa8e10823b) (q (ReplayFast.packedGroup 6 0x3a2c1df946104e6506c7f5801880ff0cec34e828114c101a636786d30a3214540f0807f1ebe02c403480a281631b3c11740a39c863d7c78a81fb1d16043491791070c262ce203fc2f702d6139c80c9671251d01a635c80b91ebe01a403f84e11cae49fc3eb822f1c46028cb388e16814738f48d78e8b231e48bc72a81e3242501fe71e82f72032179cb388e1729ba120c72b922524fe041c3eb8e8b101e46bc08281c10386388c0f1811901f65c84b6e4069816202e40f4401581fa005c01d85150a32147428482f70222040c03f80e301463ecc7e88f99002a03bc0348e6b05f204cc7be8f350d9a089c20887a5133a1fac304901880d305ac9a68068826714747d985191fa2142417b82f903f63df474e810d03e209e47904069942a4bd200ac51d1f66146428a8111017205ec0cd81951e6a3a7400a80371cd606c403440ef9f6603bc79a80fb0e8e4664a9c863f0f5d03be0778115021a3c248d78e9c81df10bcb388f090b3e46bc5ab8e9c8147146428e859d1f52068409981270a3a14642ce8fa90a1204dc28e859d0a323ea40d08f2b02523bfc17b80ef235e3a54bac9107014648ba09bc63b01f610444ce855c826716747c881331d2a28541588f2b025246bc77f413385ee5d6473082f91ede10e491740e38a3a146407e80e31f523f4409b836b026504de07e851d0a32038c7d48fd1002e145408881030a120bdc09b840f133a17249bf41378a3a14647d48fd1034212c44038f2b01de05e2071c51d01fa167409b407f8a3a146400b80fd0a2a044417b82ff00fe038c2ce8f7d1cd60be47cc813785923eca071c01701fa01fc17b851d0a32145408882ff1f5239847b782f905923e4203fc51d0a32040c28480b10a3a146428a811105ee01fc7d48fd101c600bc01682ef019a12ba071c51d0a320bfc7308035016201b43ec87e51f5206840718509098e133c2a4808b03c65b7479581e72ce23bfa03fd03f05ee0bfc21790432ae2167c56c85fb099e13942ce826f0a9a04541158fb31cd60bcc1518981006a01fa088c13723f9040e6c3859d1af101fe2ce8e6b1f823e6493f87d9245e1f94045918500fd03f600b85190a3a040c00b851501fa051c76e40fd802e146407e8ecb02220b24760411185ee044207ec01705ee050424480fd02b23b1207ec3ab01fa3f5c9384141802e02c405d850905ee1a0434e8141006e05bc75a806d0fae42a485f818b066e3af20c5d0bf055e5d3475e416f8912005a0a0c2f7091239d4bac8e0d02123b1417c89f91d79042617b83ab01fa3b22031c33700c5041e883839d23c9005e01d85150a32143c28e80171d9a3b8476d8ee51daa041c739842f1a22166408495a716ad0426688911b021e2d5a083c50f0a3a3b9428c8ed50a2a3b6c7718d110a120bdc08381091d5606b40a086972f49050621784852f4a173ca1486cf223625b430381410cf21a6c86e41418be608f40109437087d042676d8ee31a220624bd285cf0ba21b3c091807c820f00dc090850f0a3a3b9428c8ed50a2a3b6c7718067016202e428482f702de041c7558141021212142e785d100d201f40f18123027e0904bc4917282131a0434e8eb3289642740844107806e0bdc08386810d3a3acc08490a923e9041e0d6876b0eda3b8c68884850b9e041c11290432ae217d49fa823d015e10fc0fb95e2820f041c771416f8eda10bc7509381235e3aac38c81ad1dc612142e78107a44a077c11e8411081a2cba00bc5150a32143c00b8faf1faa3f2c217859f02de062c0838e98831735fc0868b56820f143c6bf85151faa14747ee81071e6204d43b796712235041e01b850f016202e405d8189264201a43eb81e303ca20fc78394d1020e49b20b7c5190a1e3f2c2cf8d7f0a2a3f5428e8fdd1f5e02c405c80bb0a1205ec0cd819502ea3cc474c8037264201a40b787d703c60794929876f107e3c1ca1486cf12da49b405783bf0e4e0f8c19e8fba82df00dc28780b1017202ec99080690fae078c0f2883f1e0e5fc4bc48107877e0f8c7dd40638da65dfa00bc5190a1e005c2ce8fa72cbe068428785191ae614242e7812903be446cae4811702f2030476440178a32143c28e801680771464287851d00c600ec03181070a3214740b78fd11f6614547ed850905ee120c0c5810d032a07c6217839d26a2115c97c827904fa4d6c821418b82de147428a8fdb1f660fdc17b8e9d024a39ac0fd8f3501f6066c113826d0c7e08d20b7c3f70a32147424481331f5103be28c80ef0a3a007c08680ab1d2a07ec73041378b3a03ba083c0630a321474081cee709123b62031c5150a320bdc081810700c604dc7628edd02b327e475e82f9024a383209bc159026e051e2448ed2826f0bdc2448111822227e475c411185ee0be40928e0a80c7041c08185150a32018c09b8fa503160bdc4fc81110b3a391a088c3f7056203c48c5859d02223c6a09bc2f71f5a27e40928f5e80c7041c08185150a1204dc0318f93028e3dcc19b816f01f603c47968e6307f207ec7dc918f1d2d05be8c587472c0e3ee20a3cd7b07ee0bdc17c8e6301e25d7c8c584f71f720fe4796819b044e470a031c2f7024a018c6a485190a2a07841fb850f0a3a02c417b8e43006a05bc0a386d30d9e3d640f881e3045a3a340fd8f15045f04d4530422d816202ec086918f032a0e7422b91071f12) (ReplayFast.packedGroup 6 0x2d4596901113ca00fa084c70b02120dacb1440b5816a17fc0818b9b1fae279412b82b514120f6c55287090c262f1a08ec10307d60ad47eb40b58ef602042ff803b02061e043c48787277e16bc090977d052641bc11440818bfe202401dc10311f6040c05a811d04b603bc3dc808100761eb40d58ec8823b0fbc92e40b58f7202d4078c3ef0f5902d6081825b0c1e047407780b507d6120423280f122c102d612d860f0f7202d4873411d82061ee409a87af07da047209ac7b904b604dc08ec46711f5040e08189e502060474081977d0bfe009c5c887810f0e087cbdd899f27820e82081c123026a040c052c5c91832029432141038bfe009c09184df0b5a05046178565020505062ff812301d630ba09bc3310a8d04d62ff8724826710b40a7412786c63b2208ccb19116503be3dc811901de17fc549870b004e059c18b41198bfe03bc4eb8119026606e4a6e812702464ba45428759076e2f1a099c119271217fc07787b90f5a0f6c099411982324e243dc81350c0e23dc3b281d30bf61eb45498e6f06c64c6c5379532826b17fc01380ef165a1dec4eb8027033a048ca6c878516c216b4a194119a71203bc2ff87b9004e046409381b90f5a0f6c09989b7165904ce09193c321be2e6a093c6090f7217ec54985fd0ae6149c3d684c720b239ba08cd389004e03bc08c801b12ce049c8bb84c70a4e2a4a093c7b903b25bc41f7961a823315b430393890bf649b409194c12ed903be07785d1023103be3b987b9004e4e243d4976d285a03bca148a3b03ad03be50080ee824b0ed4a6d807b06cd04663dc87730232516450086e30c3103deab880f682331dcc3dc82a5271215b409295690f460462092d3890f72196c092836f0389049632d865d0f721eb41f687a92712560ca14830326ae12246ff872682331dcc013867f0ede28ec5814117a8da0a248924115822a55043c4984d2bad045609185cc8223009c5a0401dad420534330801d0cfd04261f68717242d040e3ba902f043223442c940fd86ee240a07cc0272c6d03be9c48610808f1dcc238400f801e011a071c00f136902ee00788828173003c37f40b1801e15d2057c00f222d02ae00791268147003c3fc407f801e223a033c00f218d018e298957b0dee068a025c2532121008e011804b00c632bc98e940519421ecc61f946b0bca5c4c52140638046012cada80270885017e1bb82948097012c02f855b0cca009c2ff8a9916d9012e013804a80bf009c12f87bf00975a1c5b9403b818603144e2402380764d1caf78022807700ec011805f04be1c64025405fa816097c02f8bd327861ab4bbe8ca280bf097c32e889325f64064bbb804ba5d2012a01dc023271200ea025d58517a9012614686e30cba4894411845b032d00ee86892e9172d008e013934716ea00ec01381230d5e1ab40118b6d16de5534520403ba68e009c5ba803b0ef62ca201dc027268e1e1c5ba4023804e048c356871916dd005e2a184c4802b005428e850f1f9d00567e685111fa50016284803b002e03f400a8109000a146428485150046167402481a105ee012c03186cf00be20bc0bc91850182019c3c68fd703bd019e20d812680bf0bdc00f8117023202ac02f876e80c7146428485150046167417b804900960bfc02f81a100c60cec094911b0b36572408b8281050620bc1eb40638a12146428a80230b3a012417b804b05fe017c0d080630d46019c39f95c9022e22f2033c1a10e4e030c9608ec903bd018e28c8515004616740db804880bf33d469b82f91a85012e2ce88ff066e1b4c02f82ef04fe00bc26689a7015e1a8ca78404985ee27e417b81251c8d008e7d2859d1f16008c00f8101022e046408a8efd1ae20bdc3b788ff1ed20be472c80f1219245148c58fbf03c63ed490788130fb649fa011c59d1f16008c2e1859d1f1635c417b859b00923da417c8e5900961b12024c59b034220bc2ce8d7111fe0cdc034973f308e53cc77e8f270b9e077c20d91af0f3a3a4cb34815c8047167417b859b00463da447f848f2c45008e0118d7105ee0be472c90c905da1642002c51505ee00147d68d7b1f26018c0338e6301e201248c58e971f7201fc796819b044e012cbaf892d09ea50dc27b917f0f4a1044b01407f8a2a02e405d91af289653d478087d703c620fc93683bf07c5012617b80671cc64324024406785ee0be49568f7280c7145428c81e1000a3eb47c9850905ee018c0338e6304f201a4796802703f63a5c086819508ad01a61138eb680cf1b2419b88ff01e243244d7874704563cb478091af1d2e01260ca804925d6009c086949102bd018e17b92051ee60be4731804b2ebe1b9401386f4800b146428a81e101720bdc0318d49000a1b4c69c82f9024a33e2002cd491ab20bdc82182ff207e33e44fc800480c7146428a81e10a1201a4033957109ca410c5b8903f05ee0bfc217859f2702152c2a6811500c61c9c8c58f5f004e4b0476487ad16ae3a2c03f80f9055101fe09a840304be506a033d04316e20bdc17f8509085e019c03f876d270208ac0318f5f026a499cb38839714763a2c8cd92b502b64e9c1da8123283501fe34b8a6080d301a428c851508fe0782034c5190a2a0784367807f00d21b4c241859f244a1c843b7817302ea120c03389bd1bba3dc49f8901901e258ac7af802728d62a048178a3b0766))) (q (ReplayFast.packedGroup 6 0x105a062c43b00561e643ba879f05ee0c4ca7887cd0022127434095e70b5a35747b880d500561dc43ba89bd128e269c20f8d3d19b6354c679927f00721f5c3ec87df109e1f944408475011a1acc35a85190c5e055a061c2bb016b1a040158d3d19b6354c6aa803920a1029601587a10ee61e643cf877705a21a74a4b8277014a33cc69e8cdb1aba49fca4187d909121f946ac857d053a234417b917524f253c46aa40a584ee1dcc3bb82fd051225f2050d30b14f502566a884f319e500ae0158763057a442203bc7a10f325ecc322402b80561dcc3b88777014201dc00c8095047a0e52050c771010220a401587730eee01dc00c94830ee20cfc3cc80a10d522fe43be83751d0a2b5c064871d195d02863b887730f32080c62740958ba201ec0ff97951da101d647a823680570b2c015877100ea0dac040882900fa0d8403b91cf0f421dcc3cc87750f3e1ddc66d800312ce1a2c9a88d532e0e601414e40818eea004203bc2c91ab901d603a8743270501d61b6923f0f3e1e6488087650e2a54fa015c2c500ea1744161836b058a0cb43d087730f321dc43ba879f0eee336c15d80210056057c14e813b00ee34340bf801100f901de3d081792ce242e4067856a80eb0cb416182bb00ee01d4bca8acc80ef00ac01087750eee057cb834075af665a52037c651031d0126b55801180de0044024807700ea009c3df80810d825b2a040c781012a02041d0959504510256360871e810713fc281843b28f6008a024c299012a16b40418011007627fc024409580ee1b7c840922481070a34371865d0ee659fc089867e80ef5df403740178c2a025c8b68208802301bc00b86e3002200b46d5401180de004403b904d002e1dcc32e829f1e1d01de04a829f002f01d403b806f002e5df411b8082812b00440e381cb00ea08dc03b806f004e13c404a875d0e320a6c04b809b0ee60c5a04ac06f0022072c0e7809529b648943b9842d07a219da04ac075046e01dc008809500de283c00b806501072e4404187888137185437281cb03ea0bac1e88133006102560378029812a5e7c1af82970051025604a809b00530d140e581c70215004603a82370022182401480a50f1201d411b8029014102960378b9105422282014c011053201bc371865d1046130c0e694da8023004414c801100ea01dc11b806f014a005c3c4877b172205c45e980291165029603a8237014301dc037977d016a020e3c0808280231e0403a807700de08dc008801702322e443c4808381065c9c3568cb4802f01d405a401180de19743b98027002248949b5973725f656da008c06f004e030c06887210142029406287730cba5b4444982e7002e185473f84b92b4e15c43b7811b0416004491240c5804e01bc39080a1014a01d403b823702320c5a05ac2370abd029606886e72f7a0b7c80186db27e6416c02994ec814301bc390807700ea527c05082df26b902860378c79009201d403b8237064601d411b8b9100ee1e24041c7810b5e081203bc7bf00dd01d60958a5f004e01d403b806f009a020c3c389e32a81020e01380e70f02072432e86e3027e1ab44f1843b15c22d540cc8a74809b1b04037802700762b7c5a28a7316a64c8c19f834702d2013203bc07500de1edc05083af226600ec8bc919713c6489c1f9971b1fd616b406994e500ee020c5db40a180ea275c8bc9197067a4dac052824d13c62a6405090d106990296512824c80eb1edc037912b0532009c3c0806f13c601d4040822907423a14bdd40818d821c9203ac2990d82009c03789e3165a2f1c127899f2ae501be01d825e8097183c065404580de0114202953a808b012c022828d2ad601d416840458f7201141ae92a307da2e0c025c0f31fad011601d904f10521efc35c802707ee012c03a91c91f06020416896a3008a393c1538a0f01b609c47b093e91059020613b875105fa4fa458d897f164101d61b48fd680971efc8278315047a009c020c395003100fe17e88d1000d00ee01d8299007d005e0138016807f00ec01f836f00821ee402580c3018a5534458404b809600ec01f80ef0082280454986ef0ee6116c97e876b219e2b72025c04b1526148c764404b8a9a00fa020c03f2e5a00ea01fc03b0ee603bc3dc8027271200fc371865d104622b480c876f147651e201fc03f2712048c3dc80410f5a2c8c0d5804b04c253041004041807600fc07380411b61012ea6086428083029401fc03b008200fc14f828d27121dcc013894300ea1dbc025838b08be1e8cad3859480eb196c0918027153202d2025c041007e058c01d404181de00ec9c480750ee6009c040403f8076040c14f828d00964e243dc8027021200fc03d85d1022a22e412e82d100825acc506411586ce12fa084d389076a00fa081c0ef0096185cafc803a816b262408a404b81de00ec9c480750ee6009ca9d83ef009602d4040c6e30cba208c2a195b6809700ec14f938901de1ee412984ef076a0a3c16580810f46040c4628139009606ba081c2530ee6009c33f97370ba2049205ac03b27120a3414f803f0ee6009c2318613128619f433c85952b4e56c201fc123004e1e2c14590d103d900ee3dc80f1007617fc081803f024602d40848253076a195c617869e8213048c16c878a816b00fc2ff81230f0e5c3c5c840818412438c106403f8bfe047401380810212) (q (ReplayFast.packedGroup 6 0x2340089790811b035404681ad19b50236029803f0012335418c805b0066339466980b119d1014e01f803300a6339203ac0112f3900060198ce5007e0004029c73119d5000601f805300ea333c052800919aa0c640198ce501d21dcc3ba834b106e20f43f2886f011e0a2400084cf09a645ac7908ce2800300ac3cf80750066339401f80e9199e014c052800919aa0c641a588370fca20f4437808f06265bb4046947f0a1600046768ce30d0253c2047c7710eee07243b9877522ce2c2459084cf011e565429d40a58ee60bdc17c8a0f19ad01d6675807500663394bdf8ce30a1600fc0048cd5063203a43b987750e625bb41a584cf1072600c861842719c21a2cb9d4075af7e014c3b9879f0eee0bdc37a843b0066339401f87730ee233ac3988123199a4d94664407183fa057201fc0330056351c66c942500ea1f7440e80091a4e029401f807103c634f4057877100561dcc3b18d4d2212087a057c02b035206540d28d491a165fd468d4071807e00cc0158d4719b200246939425014a1dd43bb815d0056351ca128d3d035206540d28d491a16346ca58821307f601c201fc0330056351c66c80091a4e509405287730ee21dd43bb8cfd015e037409d80330056351c66c80091a4e509405280af01ba33c467e80750fba20743ec87e501da1b0404880c31a9200fc69e40dd805633c403a87d90fca1dcc3ba81e3246e075406e8d41099e35142149802815f00ac67e80331a8e33640048d27284a039c05740ed8ee21ddc3ba80330056351c66c80091a4e509405280911a9234f40d083b51a16506ca5883fa81cf00cc0158d4719b2509403a87d7100602440158d3d1a9206840d68d0b2972346a061c7730ee21dd43bb81c9191e04bc56440af805633f405287730ee21dd43bb813b005633f403a87d71006015c0578d0b237e52e468a81f71a3502be0158d3d19fa02bc09480911a9102be0158d3d01865d3a052c0750fb21f943eb8057005605ec69e80a519fa06340c4817f1a92346c6858129015e030e07691991a7e0c9405c8d4a815f00ac67e87a10ee61dc43ba8777041604ea052c17b00561dcc3ba8777157205740f180a519e200d48fd808b1a82133c46540a582f61dd43bb815d0056599c0fe810d1a36060c685407580561dcc3ba877710863504a27806d221e33c401b817b19fa34f40838ab902ba027c465400984ee029400482bf1ab900260158009057e34f201fc02b035206b40d08cfd1a36342c95e81eb0a624562004c03300121cc40614009857e00fc18e8681015e00cc15c8d5700ea357c44488870d3a213c3f08d53306a0024237403f815e00cc15b82b90eee00aca128773018601d4445888710721f841a59835289e0bdc01b803e80eb1a0435880750d69035e3cc87770d8208dc12a8a5281870afc6ab40af857e336a04ac6a90439014607d898e808700ac07080d719e100ce3cc87ad0066010c15f876300a6120c35180810ee220a402887770ee6030c04a879f0dea1b7416f80e719d60c2467d80351a5e00ac6a6831901c235dc6be85131fb236246928217015d039e18485230876520c3bb87730ee2006441487a125ba5644abb817d141608ea061c7990066010c15f876309061a8c3b880811052014429192c280a334acc0340438ee61d8c02180e700a2030c88482428187014406180911fdd014602180e70ee61dc43bb80db10520144974801880a31dcc3b8805081cf0afc01940db8ec6442206ac09119cd030e06180430ee21dcc3bb8040818700cc23f80c2818b1a2c41440898ee61dc423f821e808700cc01587a10f321dd43cf877701121224bd58ceb1a9a361401c80c514e249f43eb87d910061f9406a9107021a043c6898d17030e010c85540d5876a200c0158d4d032a344c15f8d2f034a3494070817b2962359c109877502da46fc0808d1701ea07e498a81e319f628f469d40c5811212240488d84811300cc01587a10f321e7c675849d1a9a35bc6bb80390842022453880c51a26068415f80d50fb249f206ac02b1a9a03846bb87a10ee61dc43ba87771a5e3c446c580d51a76505c08091852ce259a409d40d58ee21dd403480d1802234940c4807c811300ac6a680e10ee61dd43bb82bf0352041c0ae8d2f220e0bdc0f1927d02021f64a0b87e51a7602241848cfa818b35dc0bf802b1a9a038499087d713463622061c76316d502563b98775085213842344033806600ac3b9879f0eee336c6a880c304ee3574b8a84831aa6025434086851abe148c19d8727018a5efca788312818b336c0158d3d01c21d8c3cf8d550dba0c246798035204502566a884831aa600ac69e80e10f421dcc3cc87750f3e1ddc04a9803085235544e7973b053a216455c87e102f6473204ac02b1a7a03846a884e1012a4e846aa40c380560b4205ac319056649f2052c799141900ce019802b0f421dcc3cc87710eea1e7c3bb8d3d19b6357c18e803905a2357413b872d24fe5c743eb82f7109e0bf4468980b19e60a746a982f90a42122469a8d59066615f40c68c8f193a28fcad086c0806700ac16880a50a461dcc3b1879f0eee09dc19d803305fa0c2406186dd016a1c9a061c43b23564bd2019c33b04ee029421d802b0f421dcc3cc87750f3e1ddc06180c5054e27e446880331a7a336c6798d35053a0be40a481e3176a271a064c02b0f32) (ReplayFast.packedGroup 6 0x1e0dc820b040e021411892a10bd25b32002c049018603140088027016e00ec003920d150a2bb45ee8bb9165a021c4a98005006d03260e68022818f159c01140c5802203ac008803b0057184c2b2802a807700ec1078010818703ac008407b80f617846ef409d9746027202cc0392f8a1f24b2987c905ca016205dd177004502e62fc8022816f1ce411b4005827a15949cb8005071a0a9c13e827b29ad00163608007000902d652288b52bfe04bc5a7891481631ee41da94cb21060fbc1f6829b055502be9bc802281572fb401392e9170d02964eb802280030004099409b8002026a025c0010095028e0008542814300040654091800206d2047c001286902360008b2481130004bf340818002504a03fc001121901de000919c80e3000447b406d800247b2034c00115c5019e00097f280bb00048c6405b80023c3a02cc0012b99015e0008f5c80ab0004ad3404d800255ba021c0012c9900fe000900a807b00043d2403980021dba01bc007141100d65fc897f17d900ce3038022805700043dd8590802b0ed449e400f80023ff2004c5d7253614b49a14007800e48340084007802203ac974804c800b009c5964003808e001a000c7650f3e1dd43b887990f42000400180050b5a01ec007848b25320022007c0030ec658e40008003001e0b346af400f8eea0004001802b0f321e7c3a7807b000a1dcc3b880150fda031c00740158f422862007cd4d0e5e3602004c5a701220f7c6848d0114e21d9c0044005800600ac3cc879f0e96001400180010ee61d8c3b88775001e361403d83df1ab2341416386a10479003e00082cd000600042469299033e1e843b987990ee21dd43cf8d5d047a0f7c14e40098d0a20a2002c001000a1254ae14005800a570c001802b0002124c2468d691aee350c6bc8d0f1aea35cc00a872d063a016411080e90156135c0718cf4800b11aca5e400380020b34000802b0ee61dd469e80031aba001424a848d09265f346ab8d531aa203a4398850d00f65b9c42b90c3107621a48dc8539099e135c5188cf32d460bdc1a58351063641c2002c00100f635646ae800100561dcc3b887750eee1d94b839729021a169c8b2848b2f9a031a001cd5d005634f40028d570c4a0004004848d1aa6202c1608002801360b4002c0010ec61dc424a848b1aba35646a9800500061a8c345882900f61d9a002c001092a0cec03b89468003003c019800900021ca401587990f3e156401a8489091e1d2c0028d4b1ada038493f87df107652f40158d4b2316359418d90bb069e348c1fb82b0800b00ac3cf87990e96123c24485ad0a9615542ac8729297a05948c580051a82350c69f803908421464111846d10a2216440887e100da037c0218d1b2dba01a470181e303ee34cc67e8d15078204140df4005800a146401b8d612416452c93f40378a320384111831b0175001607080571ad2358c93f822306361f6c889800500cd00d63b285a5000200ac3cf879900121d2c2ac918b18f5003e019800900021ca401587990f3e00d469e8d5b006e34742ac800f1ab25e8c2418d510e9601543ef918b107642ec6a7400f8ab200ac69e80570e521e643cf84890e96354c28c918b001e353a01bc001001200d401b82b1044e03ec2aa826d03225c1a01bc02b0f321e7c064874a806b1d9401a85a480671d9401985a5006600d60048489297900ce674802b19b2002400087990ee21e7c019803519ce1674670805d0a3215642a2848f0e9633ac66f920b2316216466e831b0446028c0728cd30562089c6ee87131bda0cec09180c519a900d63ba87770122334408693508067336c0d081952ffa339a004c00100565f32000c765007a00d49a08081006600fc02d803d014a002401a83b52faa1dc401b808d06860004015942502f6443c3eb80570ee6022465b8071028608cc03f852f2632340c09c8fec81131d8c3b88088811b1dc43bb8081169a4efc5d84037807a00d41da80332faa05ec02d8001007e00243ba8011014a00dc3b8802b284a1dcc04682f7011e028405783fe814304843ba87730ee21ddc0ce8091047202840e840af92fe1f4c3988d2d25d202d2052d7d11a3d023e88787df10761dc43ba877702222d341a4812f016e0c6437e8d18811b1dc43b18071011325fc884882880e31dcc3b88c72806b016c0198001007e002401a80710ee21dd4044873101a102263b987630ee23604884823c80e300d401e805b005600cc0009425007e1dcc3ba877700e2347c6818d81157205749a88107021a218c68893eb03060222038c7a10ee61e643ba879f0eee1cc46928a7102ba4d440839691021a0c246898d3b030620cc6c44035807a00040198071011a00d4681408d811a00cc03887730ee208f46c0408d8012036a01ac02b284a1dcc3ba877702ba041c0f181fd05ee00d467b4071807e016c398802b00660004a1280090f421e643ba879f0eee34bc04687d7289e01b467d803700e229c2046c31900ae362428780b9233e01fc6b38d1704425344689405b80560024168803300b61dc43b98bf901ae2faa02dc7710eee014e97481c8806b00d48d2403d80560024168400199b600f40468cd1000200cc0d484a0807b023466880530002337c01f800919aa0c6402d803319ca1dd43bb815d19d2078c28780b119a607f466784d7007a14da046c0530eea)))) (q (q (ReplayFast.packedGroup 6 0x5d2024c0af005e072400587b901e202ec063808501420ee405c8079152602e439180488177048c01781c9014a06743dc800b020e040c54987ad0dee04141ed8df323d206e409383b901321c8c05d8189a9d202aa05dc6f12afa02ea04cc02f0131049e3dc8167005e072454986f7013237ca078c7b9015e048c0058107018a06f407881890c16040c64283b9244e04140058107008a1ee409391d10835063614c80aa8313002c08381bd0f7202841dc80eb0246321408140f18016041c06281bd0f7202bc09180eb030e040c0508556815f002c08380c5015e1ee40388033037a1eb48e88104815f03c40c480ae8317020c01141898212002c08380c502f706f40c440f18016041c0dc80f103120422078c7b900e200cc078817a8313591408241878bce185a0c1c5e7099105ee2f381dc804717ec01141778bfa008a0bac601004505ce25d80228277073c011411f8ae6008a066c609004502163028022810715b40114073805e047a037c0cd2189013603e94af127d002e005804d0c0e287ca8484b71fd901360058077033a05ec01781c901d6040c03785ad295e01cc026926b0e02113422e853d0a9a367c4dc82e1043501ce0058077033a008c075810300de52bc2b0802f039205ec00883bf05ee04ec0629389021208e403985ed0bd618cc0dd84a70a5a14cc08280832e1a0562041d61d27ce10041be82d680e7002c03b819d004600bc0e4817b01d6040c03794af2712031408482390b5a0044313804d00e617a40f78085010611fc0ac984f01330a6400c4083a9f216840b9817527261db42b783d9061a0b7422e817680e74a4c9fb81b902b2553423f85a101561db4ab3404d8022128c82193f70b4256040ac876d009a58e2037c02301d6040c2b0800b00ee06740bd806f018a060c2969389021218c42bf8581087604fc2e880830946410c949849929f216840dc807302e610d418640838a5a01dc379808322f6021404c879d253a1eb42f483f304d63cba0c1c0c5001601dc0ce94ad27120422037c02301d6040c0058077033a05ec30a8071021201bcb1e926a80df008c04f86150de6133c17b904300de24fc31a807d04621744a7c930b032a064c326406f8a5a58f4283400b82f600bc14c80ab0306067400580eb0246004401181c90a6201d48ad400b80de061c37b800b021200bc0c1819d0246072448e80c52ee254820c3c17b00220a64055909900de00bc0e48123030606740bd8011094a008cbb893890212548448e80c480df00bc0e4812302f6004414c80ab02b200640374183824605ec00889d7004606062528299169602aa0bfc12302b200bc0e480ab0032557c6f980751b3206720bdc02f039205c62298159053225fc055415f82e2057c0bd91c7004505ee0ac815f02f65cb4055417ba41a040c2b08107115204120b8c15f05ee2c620afc1070022057c37b81710f721eac08283db273d05c60e482f702ae3f7c084416b9fc604120afc2f702ae0044b3e80ab132a55340ac411b8a62048a08bc719001501be37c806e81ff057c0b1819c81530e3409e906d07b6543416982e500220a645e180aa80f3128c9fb8158805f045c01787b502d60842017c16b02e205ac3df87b50a560a8c37593892bce00bc830879114d601e4899873d059e1d3203cc16b0f6a00bc3c895112bce01e46d7402f8f6a05ac3df802f070e579c9c486eb0dd2270429582a302f61d346d7807912d2009c8998b832e2a077c07f81ad094100be3df802f12d214ac1518027015205fc3d19049191a046c2a0926e82ff05ac0b8c7b502f61d4a054c16b0f6a05ec976402f851a00bc01089c10a5605ac3df82a312d21ed40bd87530f461bac054817100f203fc5c1938904d206b40d284a1134211a20bdc36d02e31ed43d487ad07e636ba0b5d54b13824fc208dc1db1fe2046c82e8038822f56d408b87bf0021045e013896902b21ae432a811702f605c40ab816a82fb59bc03e417b82924344013811702d90526013816f020d045e013829901561ed44b481590caa1bb41b091bb0e961d4c2ac86f70d7200f408b86090c26426433a814921a201d20bcc37706ea037a0b8d0d102df4ba406f416d820a041c06594a1021105aeb4e8a9280ef1bcc03b4169871210720b2d3bf01f502d687580dc800b001405a4163800a491a055c005015500d6002803481f3001407c4061800a018203ec00500f9057e002827480d70014035415d800a12a20adc00514d90566002882882af0014aff414f800a23b20a6c005151d05260028382828f00140ab4143800a2c720a0c005116904fe002968e827b0014a0d413b800a248a09bc00517f904d60028c488267001462c412b800a3182094c005178104960028afe824700145ad411d800a30b208cc00518e904560028c6682270014553410f800a2b0a086c00515ad042e0028a66821300145a64107800a2cfa082c0051669040e0028b68820300145d840fb800a2f3a07ac005161503ce0028b2081df001458b40ed800a2bea074c0051981039e0028be481cb00145ff40e3800a2be2070c0051849037e0028ba081bb001460540db800a2bd206bc00517f103560028a9e81a3001454b40cb800a2b9a062c00514f5030e0028a8c816f001455a40a3800a3272024c0a3098d00ee277833f2b5e2a4a01bd41f03010046002802715a5) (q (ReplayFast.packedGroup 6 0xf6c01380cd0c2a014c018807d009a41c4088404d80fa00bc01393ad0212014402640538c1e1e8c0098161008743440ce40318f46004c3ce806f0f521eb401786150ba2010c05590c523f2033c548969b048a4924bb49535205611e423f8571028a00c439382911045010e337860f004e1e743d486f7005e1e8c00986150086048486283992e1a01ac0bf40438ba2431454882452a6900860a393fa803f004c000801f05461b8402d8021008602ac0a980532efa0562029c97f00a5016e00f80010546016c33180672cba0232033c001003e0a8c02d87190159016e017801300b60e1c033405b8002007c151801300b6019c33594d680cf009c0ac80ab0f46016c4a1897f160e072202dc0ab02b2193c021805b028619d202dc1590156025498440538286487a021c01f0085014608d81c880871c14009403f818209240e39402803f009c009802b014a183c05596ab003e040c03a8ac528f5007e05592e9003e03ea016c4412bd64eec26e402b80021b9462a401f803e01fc3cd8012803f4ba4094844125dd006e97480fa802f018c055401381760004009804f003e02241518017094600ac3b6876b070e1b5c36e80670dee0b4c1e89389005a014400d86151b4e02f45d18504805b00ac1c48daa80574e240008089054600ac16980170946004c027801f004e00bc01683d500861bdc3d3803f00a200a4029805b25d2042202dcfdf25d2032a021c159005e009c449805b015500b60448001054600ac17589c326261ec43d6829b0f3a00b404b8093013500b600080130112007c027802b05a60a8c17593130f621bdc02886d10396010ca6d402981b6035c01480e68057005c2518001003e022401382a3005e481403b4017802e0004009804f003e022401382a3005e4e242f881b907ae0f641b9876b0db21bdc3d3803f071e032c0e4819d0212048c031817e802f005c0168dab00370004013801a802f004c02785f10372005c1e589b905d21eb200bc0270026000402780890be206e400b801f054600bc1ea802b007e1e9c44980778156056402dc97f00a6035a02ac97f01d100ae04480130002013c2f881b907aa005c9c482a305d60b4c00f802b0f3a1ea437b86d100a259fc02d405182b200bc01380ab02fe556c06d80d71fbe0402015c04f0be206e401e87a71126286a00bc01f0002022415182eb2dea00bc01394f10daa1ec43d483f307961e7401c808f002e2184822802a802f12d40698017012e08241058c15146900ae81880552c69007e044800105465dccb8b801f1f460f2c047401f8002004c05d804f01120a8cb8b84a32ee600ac30a80b30be206e41758719022e198c00f89b90eba126c4e18039126e0154b0182511fe9013e2b080f8803f007c05985f103723e8c8238051013900ae91d88608027022400082a30026613405540298202018c09440138cde00ac000c01300521bcc04f8615009e072c1e68000809f004c01483eb00ee185404f83f307e24a3410590a3009e56940d38139028a2c04048830c809f185404f820b251a1bcc069804f209a45b47cf8b02817704ec020c0cd031500a60758027001601043db80a500260fcc01487a90dee02ec03e80c904b24d640ac93b1025259bc09540c9802601043db860f07e60fc44a38646817724e4020c01307d60f6c0148027001600bc14c80eb006a04ec06680230192047c822830c806b02ac01a92e9025100d62528035026604d40888441112100d62529099006a03a40a383fb0e5a504201ac4a5213241c403e80350082050c05183fd0c5251ea01ac6f911222af40ac4013a7121ec414c80ab00521944b4f8299015600a435c816907ae04ec01a93f30f5a1e6c0098fed0f6202ec9b2843b08f23aa201ac02f067e0f5c09d81c7053202ac014835306be1ec49ac8527063e056438080350aa20462014c029002100060008fec8177149c0c14041a67a028a01ad3b10dee1be4ab68132801303c403d80270082005423b802702b200d4065807b015601a421580c5240e0024093403580f64efc01a4069872a048a00ad4bb085601a401381790f8a02ec1ed841b046200520bcc07b0729029e4bf81588103009ca5d8081010f10ac024408182f601ec9c490eb01bd01ce06188c701bd01ae0bc839080d301a41b488e880d30d5c3e280690f4601ac372807308ce22e4323406b86d20d74035842b014d01aea5d806b0856065a035c35d03c606440f194bb06ba009c040806100d502060f1808680d352ec040819300d2065c1ae808106d2029c04396ab031d021e01394bb06ba0da4053817b0252021c035d6ab00d5065e013807b018a06569df80c280d31834034917883270d740408191ad5652ec01380cb021603d49598c3d01c5063e1ae94bb004e0204030806a82f701ec9df417383924efc06b407b804e10aca5f8121297601ec09f412792fe028a00ac0bb07b601e40848049018a049c03081f302424ee400a813e824f01e408480f18c1a152407840bb80f202ec08440f18b924b6205dc105014a03148bc83eb273a041a03cc049019600bc0e49361279201e205cc03302e605da03cc049019603140ce8239005e52cc0e44049818a01240848079001605ec08340798016031401781c9009204240578123014a0674a9085ad053202ac04180790946224421d8075010a163a03cc5ad2b46) (ReplayFast.packedGroup 6 0x1c8bc919707de2e3c9ac898d0011001e00b87b70006001c0078054800f009c003813f002e01f405a95f701a224cc09b4007802e01f400a80f900061edc02b8007005e57dc070803701c5005e03e8017025a545cb3785b0802f009c00b813f02c9005e00f90d101b9001e0368c548007009c0178021002e016c00180270016012409180070f722a4c3d686f7020a0f6c6f9837b078a02641e181b900de0b4c0c24017804e000c31280070f72002c01780170392048c02680cb004600449958a9302ce1bdc6f987370032011491280390dc648140628a890079008e00580070f7202fa00bc0170016007495980f8802f007400387b900160efc01480170256044c01181248053002c00e83bf000e1ee4017810d01e6028c011d5f700fa02c43d68aa30021005e005801d000e005c05b810b2bee01f401189e50021008e00580fd000d005e00380030a62002c00e80f92bee01f43dc803a800f007400590d1004e042401f8027000e01d4055843b00b204240918023020a489401640078016000c312802700b20424017804d0246008c018915b0022001c0658029002d00c6013803f0211008e013802f0043016c0e44003801600bc0138003039203a400e80a30042014c0aa8062804300bc00180e922f20f6c05280270392002c21588c70219000e0118003004e011c00580810f720084455807d003a57dc00640218046000c01380470016020401090ea8007008c0018011006a029414c80ab1852047402080310016009c091804114c604a2020c0270246002c875801d00d100d601380430015008e001802300b6009c084800b077e055c0b540238096000c01a8011001603bc013819d06ee43ac9d181b90082058c06380850045012e001803501de0454008800b05aa180c80040358016009c00880a500960b5402e8123006a279c062403580160efc01a405d80ba002a025c07b0016009c87580ca805300bc013806b0211008600e81628007000c03080290096056414c80ab012a0074010404b801604d437387192f0a0b4c7f180e680531edc001804b004e01243db800300c200bc00e802901410186013800300c2011e043819c807b033401e4003808e000c030c06100160efc00e80f92566043c0588063abee01f2030c4090029017603d90ea8007009c017819d0006278c004400380f6009c4848061003a000a023c02700b606740058027005e042403580470155016e868800a808f1edc01780471b75002e00580550291016601380508007009c32e9133000500de5348136806b1edc03b803680170164008800b01ca007406e82990311002e9c4801d0002009c0058035014a00bc02d806300ba55c403f8195277e035c08095210106552203fc001004e01e4005405d8002029403180270016017403cd2e902b901760008027001601fc9df80c32a5a020c03c4035804e002c000801100ba00d4252805a806b009c00580350319018e01380fe806b00bc33790990dee303401a405d8002009c005801100ba1bc40558c2900b50176008805d0302018c094405981220074013800b08a601640558097012a023204bc6e70026009c005802f0127043473e80a2812300740138107012205843db804b011d024606e802f01ca0384373818d08822294448972502b1023e06f80d11d0a0372046c02700161f4c055401f803e00041514089827a01fe9df810080f306e40ba405580aa007c62a4055805e015406b801d004a05349df4055804a4e2402a807901b6030c073959d020101e6974802480ab45e41ed805500c601e202ad17907b6015403cc0db26c2040202ad17907b6007403c936100a901e600e811102aa05f203bc3b5002901a6095812f022501560a793be804b009c9c48050803b00bc9a3801d2536557403b401d8b86159456380790b8603ac9069347004e015422f96132fca6134bba87a3010a004407b80690246018400e84a5004a3922034c94b00f101562e18565004e01fc2c7879d268e02ac0ac80790242483402a8173012a01a4a7e8df280ff10ec9a38159243e02aa03cd3470b864b8496f8077815610ecb87921f02b101be3dc8432808b019c022833f0f720efc9b583ed083501ae0e480a7077e0fdc0a8816d0021019e06583bf02bd00fe1fb80790062019c0824007820a1b9c044819d020600bc00f810703920fdc01880672c8a158400381212bd60632016c011094a040c2b083f70062133c7fb81b927ee056401f81071fc6055c14c802d015500fe0008013054600fc8bc8ab107e2251a033c18b037204ecb228106803f007c371801280c7009c01892e900a1014e013803102b6009c0b94029805202ac0188053029a028c0a1957680b7044c73e812a80a7029c3ce8166805300c401380470052035408e8109026a04cc01c80ed00b2434409b4039ab2e06cc81e4029808e009c01880290392048c0ce803900c6032a01cc027009100a69748047005200c402380eb030e197404195470071011e3058053004e1974018804701aa04f408e829922665fec076405380b6014c305806700620e5402c80d1025e037202cc65d2a8e0162033c05b004e1974018860b008e44cc0338119021a0534bfd80f280cf182c3ce87ad07b64d84018810b01ea3a1406d405b804e00c40284053804e00c4868805180f20422026c051033900c63ce86130f5a))) (q (q (ReplayFast.packedGroup 4 0x43dc87ad07b6437c0dc91eb15261bdc00183bf071a1ae4328805f213200140a0810b094641cc00c40078012000400187b9000e2804055908309de2a4c037833f0dee025439a4009805e00049c480e1004e43440e44001805e00241258001005e024c004c00b071a00040448001001e002c00184cf001a0024085834726c252cc86892e9002500260048171001e000400a800a801f002c73e800d8036002e013800100a10026000802f004e000c00480490016009408340098002007c00780b702ca0024006959d01ea02a400b40098012001a007d647000201e40074015a1a20342007c001032a009c000801f0b0610ec9df80070012008400a800f2fde037a010c0070022015414c93d1015615440ac401f804e000408480d50222448c013800102120354088801f0ebe4f1a00fc02700020424003813d0222160c21d93d102b246240804019806605da009c215072a0bec18081310642036404583e5107e1f8a005c02700cd0006005800100a9002e00990d10015004e0b7800b8032002c013810680170064009802b001500660138109020a0f748f481b91fc60b4c00c8003251a4fcc118959e80330424082802f03920f749b080ca802f4344047401582c6052a007c007000600cc041818b24da4f32004c5ef0005001e001802f002e) (ReplayFast.packedGroup 2 0x1ec0b1400580021ee4001800706ee2a4c3d683db21be00140558299001606f4085938b2e5a0042005d0df037200cc0bb911b25f5001600087b90f5a0f6c8f582d3000a000c000931b001201bc0534005800e00043dc87ad07b647ac16990df0372000c1df80050022019405c8159009e556c0394005800e)) (q (ReplayFast.packedGroup 1 0x74000800500121ca4013800300ce01540834001800a0004013800300e218540574005800a4e240004005800a001c047400586ee00141c880070002) (ReplayFast.packedGroup 0 0x30f660002001c78f0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40785 : (runProg 6 (evenMask 217) (s40785,get4 s40785 0) p40785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h82 h84 h91 h94 h100 h107 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z693,(R Z4802 u91 91),Z693,Z693⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5544,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6898 u111 111),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3754,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z851 65),(R Z4956 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1805 107),Z5768,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2613,Z7077,Z2613,Z2613⟩⟩,⟨⟨Z387,Z4246,Z387,Z387⟩,⟨(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),Z5270,(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z1973,Z6142,Z1973,Z1973⟩,⟨Z2848,Z7384,Z2848,Z2848⟩⟩,⟨⟨Z550,Z4546,Z550,Z550⟩,⟨(R u121 Z1268 121),Z5403,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6682 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3071,(R Z7693 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z723 7),Z4832,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5579,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6937,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨(R Z294 u69 69),Z3955,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u82 Z907 82),Z5002,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5820,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7183,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z440,Z4303,Z440,Z440⟩,⟨(R u7 Z1143 7),Z5310,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z6334,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2866 127),(R (R Z7451 u28 28) u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z582,Z4659,Z582,Z582⟩,⟨Z1358,(R Z5429 u91 91),Z1358,Z1358⟩,⟨(R (R (R u107 Z2236 107) u111 111) u123 123),(R Z6746 u116 116),(R (R (R u107 Z2236 107) u111 111) u123 123),(R (R (R u107 Z2236 107) u111 111) u123 123)⟩,⟨(R u126 Z3205 126),(R Z7742 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z782,Z4866,Z782,Z782⟩,⟨Z1729,Z5630,Z1729,Z1729⟩,⟨(R Z2501 u111 111),Z6983,(R Z2501 u111 111),(R Z2501 u111 111)⟩⟩,⟨⟨(R u71 Z320 71),Z4026,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 (R u82 Z999 82) 84),Z5039,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1911,Z5850,Z1911,Z1911⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7241,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z473,(R Z4354 u91 91),Z473,Z473⟩,⟨Z1184,Z5342,Z1184,Z1184⟩,⟨Z2059,Z6502,Z2059,Z2059⟩,⟨Z2913,(R Z7588 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z621,Z4711,Z621,Z621⟩,⟨Z1461,(R Z5462 u91 91),Z1461,Z1461⟩,⟨(R u107 Z2269 107),Z6789,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3304 126),Z7814,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z803,Z4921,Z803,Z803⟩,⟨(R u100 Z1753 100),Z5715,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2542 121),Z7021,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4095,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1054,Z5203,Z1054,Z1054⟩,⟨Z1951,Z6002,Z1951,Z1951⟩,⟨(R u126 Z2800 126),Z7283,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z491,Z4439,Z491,Z491⟩,⟨(R u84 Z1221 84),Z5376,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2089 57),Z6570,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7650 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R Z651 u69 69),Z4777,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1558,(R Z5490 u91 91),Z1558,Z1558⟩,⟨(R u100 Z2286 100),Z6850,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3427,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z702 u94 94),(R Z4807 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1641,Z5548,Z1641,Z1641⟩,⟨(R u126 Z2384 126),Z6906,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z268,Z3793,Z268,Z268⟩,⟨(R u84 (R u82 Z891 82) 84),(R Z4962 u91 91),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨(R u100 Z1849 100),Z5772,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2621,(R Z7097 u28 28),Z2621,Z2621⟩⟩,⟨⟨(R u1 Z396 1),Z4262,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u82 Z1108 82),Z5274,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1977,Z6166,Z1977,Z1977⟩,⟨Z2852,Z7394,Z2852,Z2852⟩⟩,⟨⟨Z557,Z4566,Z557,Z557⟩,⟨(R u121 Z1280 121),Z5408,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2175,(R (R Z6702 u111 111) u116 116),Z2175,Z2175⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7701,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z739 71),Z4849,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5604,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,(R Z6961 u28 28),Z2461,Z2461⟩⟩,⟨⟨(R Z298 u69 69),Z3982,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z917,Z5013,Z917,Z917⟩,⟨Z1888,Z5829,Z1888,Z1888⟩,⟨Z2667,Z7195,Z2667,Z2667⟩⟩,⟨⟨Z453,(R Z4315 u91 91),Z453,Z453⟩,⟨(R u7 Z1149 7),(R Z5319 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z6410 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2878,Z7469,Z2878,Z2878⟩⟩,⟨⟨Z588,Z4667,Z588,Z588⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5437 u91 91),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R u107 Z2240 107) u111 111) u123 123),Z6759,(R (R (R u107 Z2240 107) u111 111) u123 123),(R (R (R u107 Z2240 107) u111 111) u123 123)⟩,⟨(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127),(R Z7753 u28 28),(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127),(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z788,Z4884,Z788,Z788⟩,⟨(R Z1736 u36 36),Z5636,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2505 u111 111),(R Z6995 u28 28),(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R u71 Z328 71),Z4038,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z5044,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R Z1921 u69 69),Z5860,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2749,(R Z7249 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z479,(R Z4363 u91 91),Z479,Z479⟩,⟨(R Z1203 u20 20),Z5348,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2067 100),Z6518,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2925 u116 116),(R Z7592 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z629,Z4735,Z629,Z629⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5468 u91 91),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6809,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3318,Z7822,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3691,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z807,(R Z4937 u91 91),Z807,Z807⟩,⟨Z1763,Z5738,Z1763,Z1763⟩,⟨(R u121 Z2550 121),(R Z7032 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4114,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1064,(R Z5212 u91 91),Z1064,Z1064⟩,⟨Z1957,(R Z6018 u111 111),Z1957,Z1957⟩,⟨(R u126 Z2809 126),Z7295,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z499,Z4447,Z499,Z499⟩,⟨(R u84 Z1225 84),Z5380,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),Z6602,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z7667,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z657,(R Z4784 u91 91),Z657,Z657⟩,⟨Z1582,(R Z5495 u91 91),Z1582,Z1582⟩,⟨Z2310,Z6885,Z2310,Z2310⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3443,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z707 7),(R Z4811 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1651,Z5566,Z1651,Z1651⟩,⟨(R u126 Z2391 126),Z6920,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z284,Z3818,Z284,Z284⟩,⟨(R u82 Z897 82),Z4973,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u100 Z1857 100),Z5777,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2634 u179 179),(R Z7133 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u65 Z421 65),Z4282,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u82 Z1121 82),Z5292,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u7 Z1987 7),Z6214,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2856 127),Z7428,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z573,Z4583,Z573,Z573⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5413,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2185,Z6719,Z2185,Z2185⟩,⟨(R (R Z3119 u116 116) u123 123),Z7717,(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3521,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z758,Z4856,Z758,Z758⟩,⟨(R u65 Z1700 65),Z5611,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6967,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z306 7),Z3998,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z941 u20 20),Z5017,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1898,Z5838,Z1898,Z1898⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7217 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z460,(R Z4331 u91 91),Z460,Z460⟩,⟨(R u71 Z1165 71),(R Z5323 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z6446,Z2044,Z2044⟩,⟨Z2897,Z7479,Z2897,Z2897⟩⟩,⟨⟨Z594,Z4682,Z594,Z594⟩,⟨(R u84 Z1434 84),(R Z5441 u91 91),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2255,Z6780,Z2255,Z2255⟩,⟨(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127),(R (R Z7764 u28 28) u116 116),(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z795,Z4889,Z795,Z795⟩,⟨(R u100 Z1741 100),Z5644,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z7001,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4058,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5049,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1925,Z5958,Z1925,Z1925⟩,⟨Z2758,(R (R Z7255 u28 28) u116 116),Z2758,Z2758⟩⟩,⟨⟨Z483,Z4399,Z483,Z483⟩,⟨(R Z1208 u20 20),Z5366,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2071,(R Z6538 u28 28),Z2071,Z2071⟩,⟨(R Z2929 u116 116),(R Z7596 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z637,Z4744,Z637,Z637⟩,⟨Z1490,(R Z5481 u91 91),Z1490,Z1490⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6833,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3324,Z7829,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3725,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z811,Z4945,Z811,Z811⟩,⟨(R (R Z1789 u36 36) u43 43),Z5745,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7043 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4195 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1073 u69 69),(R Z5218 u91 91),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1962,Z6058,Z1962,Z1962⟩,⟨(R u126 Z2816 126),Z7332,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z520,Z4458,Z520,Z520⟩,⟨Z1232,Z5393,Z1232,Z1232⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6630,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7673,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4791,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1594 127),(R Z5500 u91 91),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6890,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z716 7),Z4823,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1655 u94 94),Z5572,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2403,(R Z6930 u116 116),Z2403,Z2403⟩⟩,⟨⟨Z289,Z3850,Z289,Z289⟩,⟨(R u84 (R u82 Z903 82) 84),Z4985,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R u100 Z1866 100),Z5783,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2652,Z7163,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z428 65),Z4290,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),Z5298,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z6298,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2862 127),(R Z7445 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z577,Z4650,Z577,Z577⟩,⟨Z1317,(R Z5424 u91 91),Z1317,Z1317⟩,⟨(R u107 Z2217 107),Z6733,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3200 126),Z7729,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z774,Z4862,Z774,Z774⟩,⟨Z1706,Z5615,Z1706,Z1706⟩,⟨Z2495,Z6975,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z315 7),Z4018,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z950 84),Z5032,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1903,Z5844,Z1903,Z1903⟩,⟨Z2719,Z7231,Z2719,Z2719⟩⟩,⟨⟨Z467,(R Z4346 u91 91),Z467,Z467⟩,⟨(R u71 Z1172 71),Z5334,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u36 36),Z6478,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7578 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z599,Z4698,Z599,Z599⟩,⟨Z1439,(R Z5458 u91 91),Z1439,Z1439⟩,⟨(R (R Z2264 u36 36) u43 43),Z6785,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7783,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z799,Z4896,Z799,Z799⟩,⟨(R u100 Z1749 100),Z5650,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2530,Z7016,Z2530,Z2530⟩⟩,⟨⟨(R u7 Z336 7),Z4082,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1046,(R Z5193 u91 91),Z1046,Z1046⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5986,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2767 u125 125),Z7277,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z487,Z4427,Z487,Z487⟩,⟨(R u84 Z1215 84),Z5370,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u100 Z2075 100),(R Z6554 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z2941 57),Z7639,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z646 u69 69),Z4749,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5485 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2282 100),(R Z6843 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3352,(R Z7837 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3732,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4949,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z5762,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R u82 Z2593 82),Z7069,(R u82 Z2593 82),(R u82 Z2593 82)⟩⟩,⟨⟨(R u71 Z368 71),Z4227,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1079,Z5233,Z1079,Z1079⟩,⟨Z1968,Z6086,Z1968,Z1968⟩,⟨Z2826,(R Z7340 u111 111),Z2826,Z2826⟩⟩,⟨⟨(R Z540 u91 91),Z4531,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1244 57),Z5398,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2140,Z6650,Z2140,Z2140⟩,⟨(R u57 Z3020 57),Z7678,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z683,Z4795,Z683,Z683⟩,⟨Z1614,(R Z5506 u91 91),Z1614,Z1614⟩,⟨(R (R Z2342 u111 111) u125 125),Z6894,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z696,(R Z4803 u91 91),Z696,Z696⟩,⟨Z1637,Z5545,Z1637,Z1637⟩,⟨(R u126 Z2377 126),(R Z6899 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3756,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z853 65),(R Z4959 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1845 100),Z5769,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2616,Z7078,Z2616,Z2616⟩⟩,⟨⟨(R u1 Z389 1),(R Z4254 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u82 Z1103 82),Z5271,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1974,Z6150,Z1974,Z1974⟩,⟨(R Z2849 u63 63),(R Z7385 u111 111),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z551,Z4559,Z551,Z551⟩,⟨(R u121 Z1270 121),Z5404,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6690 u111 111),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3079,(R (R Z7695 u28 28) u116 116),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z725 7),Z4833,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5582,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6942,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨(R Z295 u69 69),Z3967,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u82 Z909 82),Z5005,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1871,Z5823,Z1871,Z1871⟩,⟨(R (R Z2663 u116 116) u123 123),Z7189,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z444,Z4305,Z444,Z444⟩,⟨(R u7 Z1145 7),(R Z5314 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R Z6338 u111 111),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2868 127),Z7453,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z583,Z4662,Z583,Z583⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5432 u91 91),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R u107 Z2237 107) u111 111),Z6749,(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,⟨(R u126 Z3207 126),(R Z7743 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z783,Z4880,Z783,Z783⟩,⟨Z1732,Z5632,Z1732,Z1732⟩,⟨(R Z2502 u111 111),Z6988,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u71 Z321 71),Z4027,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1001 84),Z5040,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1914,Z5853,Z1914,Z1914⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7242,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z476,(R Z4358 u91 91),Z476,Z476⟩,⟨Z1191,Z5345,Z1191,Z1191⟩,⟨(R u100 Z2061 100),Z6506,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2914,(R Z7589 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z625,Z4714,Z625,Z625⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5465 u91 91),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6791 u116 116),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨(R u126 Z3305 126),Z7818,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z804,Z4927,Z804,Z804⟩,⟨(R u100 Z1754 100),Z5730,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2544 121),Z7023,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4098,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1056,Z5204,Z1056,Z1056⟩,⟨Z1952,Z6006,Z1952,Z1952⟩,⟨(R u126 Z2803 126),(R Z7285 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z492,Z4442,Z492,Z492⟩,⟨Z1222,Z5377,Z1222,Z1222⟩,⟨(R u57 Z2102 57),Z6574,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2951 121),Z7653,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z652,Z4778,Z652,Z652⟩,⟨(R Z1577 u63 63),(R Z5491 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2287,(R Z6853 u111 111),Z2287,Z2287⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3428,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z703 u94 94),(R Z4808 u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1642,Z5549,Z1642,Z1642⟩,⟨(R u126 Z2386 126),Z6910,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z269,Z3795,Z269,Z269⟩,⟨(R u84 (R u82 Z892 82) 84),(R Z4963 u91 91),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨(R u100 Z1851 100),Z5774,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2623,Z7114,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),Z4263,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1112,Z5275,Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z6190,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2853 127),(R Z7413 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z559,Z4571,Z559,Z559⟩,⟨(R Z1282 u91 91),Z5409,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2177,(R Z6710 u116 116),Z2177,Z2177⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7712,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z742 71),Z4852,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5605,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z6962,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z302 7),Z3986,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z935,Z5014,Z935,Z935⟩,⟨Z1893,Z5830,Z1893,Z1893⟩,⟨Z2668,Z7197,Z2668,Z2668⟩⟩,⟨⟨Z455,(R Z4319 u91 91),Z455,Z455⟩,⟨(R u71 Z1158 71),(R Z5320 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2024 u111 111),Z6422,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2884,Z7473,Z2884,Z2884⟩⟩,⟨⟨Z590,Z4674,Z590,Z590⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z5438 u91 91),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),Z6760,(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7754 u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3637,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z790,Z4885,Z790,Z790⟩,⟨(R Z1738 u36 36),Z5638,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2506,(R Z6996 u28 28),Z2506,Z2506⟩⟩,⟨⟨(R u71 Z329 71),Z4042,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z5045,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R Z1922 u69 69),Z5864,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2752,(R Z7250 u28 28),Z2752,Z2752⟩⟩,⟨⟨Z480,Z4379,Z480,Z480⟩,⟨(R Z1205 u20 20),Z5349,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2068 100),(R Z6522 u111 111),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2926 u116 116),(R Z7593 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z631,(R Z4736 u91 91),Z631,Z631⟩,⟨Z1484,(R Z5469 u91 91),Z1484,Z1484⟩,⟨(R u107 Z2274 107),(R Z6819 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3319,Z7823,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3692,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z808,Z4941,Z808,Z808⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z7033,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4115,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1067,(R Z5215 u91 91),Z1067,Z1067⟩,⟨Z1959,(R Z6022 u116 116),Z1959,Z1959⟩,⟨(R u126 Z2812 126),Z7301,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z514,Z4450,Z514,Z514⟩,⟨(R u84 Z1226 84),Z5390,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2119 121),Z6610,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7668,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,Z4786,Z663,Z663⟩,⟨(R u127 Z1583 127),(R Z5496 u91 91),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6886,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3445,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z710 7),Z4816,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1652,Z5567,Z1652,Z1652⟩,⟨(R u126 Z2393 126),Z6924,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z286,Z3823,Z286,Z286⟩,⟨(R u82 Z899 82),Z4975,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u100 Z1859 100),Z5779,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2636 u179 179),Z7152,(R Z2636 u179 179),(R Z2636 u179 179)⟩⟩,⟨⟨(R u65 Z422 65),Z4283,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1126 u94 94),Z5294,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),(R Z6226 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,Z7430,Z2858,Z2858⟩⟩,⟨⟨Z574,Z4623,Z574,Z574⟩,⟨(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154),Z5415,(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154)⟩,⟨Z2186,Z6720,Z2186,Z2186⟩,⟨(R Z3120 u123 123),Z7719,(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩⟩,⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨Z768,Z4857,Z768,Z768⟩,⟨(R u65 Z1701 65),Z5612,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6969 u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z309 7),Z4006,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z942 u20 20),Z5018,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,Z5839,Z1899,Z1899⟩,⟨(R (R Z2690 u20 20) u36 36),Z7222,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z461,(R Z4342 u91 91),Z461,Z461⟩,⟨(R u71 Z1167 71),(R Z5324 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2050,Z6450,Z2050,Z2050⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7484 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z596,Z4683,Z596,Z596⟩,⟨(R u84 Z1435 84),(R Z5454 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2258,Z6782,Z2258,Z2258⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7765 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3645,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z796,Z4891,Z796,Z796⟩,⟨Z1743,Z5645,Z1743,Z1743⟩,⟨(R u57 Z2516 57),Z7002,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4059,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1023,Z5051,Z1023,Z1023⟩,⟨Z1928,Z5970,Z1928,Z1928⟩,⟨Z2761,Z7272,Z2761,Z2761⟩⟩,⟨⟨Z484,Z4403,Z484,Z484⟩,⟨(R u84 Z1209 84),Z5367,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2072,(R Z6542 u28 28),Z2072,Z2072⟩,⟨(R Z2930 u116 116),Z7597,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z638,Z4745,Z638,Z638⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5482 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u107 Z2278 107),(R Z6839 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3326,(R Z7831 u111 111),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3726,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u1 Z823 1),Z4946,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5748,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),Z7048,(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z365 71),Z4199,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1074 u69 69),(R Z5219 u91 91),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1963,(R Z6062 u28 28),Z1963,Z1963⟩,⟨(R u126 Z2818 126),Z7337,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4459,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1235,Z5394,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6634,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7674,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4792,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1595 127),(R Z5501 u91 91),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2326,(R Z6891 u28 28),Z2326,Z2326⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z719 7),Z4824,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1656 u94 94),Z5574,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2405,Z6933,Z2405,Z2405⟩⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨(R u84 (R u82 Z904 82) 84),Z4986,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5784,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2655,(R Z7168 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z430 65),Z4291,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),Z5301,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z6306,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,(R Z7446 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z578,Z4651,Z578,Z578⟩,⟨(R u82 Z1322 82),(R Z5425 u91 91),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u107 Z2219 107),(R Z6738 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3201 126),(R Z7733 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z777,Z4863,Z777,Z777⟩,⟨Z1712,Z5627,Z1712,Z1712⟩,⟨Z2498,Z6976,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z316 7),Z4019,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z969 u91 91),Z5036,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1905,Z5845,Z1905,Z1905⟩,⟨Z2731,Z7233,Z2731,Z2731⟩⟩,⟨⟨Z469,(R Z4347 u91 91),Z469,Z469⟩,⟨(R u71 Z1174 71),Z5336,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2056 u36 36),(R Z6486 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2907,Z7580,Z2907,Z2907⟩⟩,⟨⟨Z603,Z4699,Z603,Z603⟩,⟨(R u84 Z1440 84),(R Z5459 u91 91),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2266 u36 36) u43 43),Z6786,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨(R u126 Z3301 126),Z7787,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z800,Z4898,Z800,Z800⟩,⟨(R u100 Z1750 100),Z5710,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2535 121),Z7017,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4083,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1049,Z5198,Z1049,Z1049⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5990 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R Z2769 u125 125),Z7278,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z488,Z4430,Z488,Z488⟩,⟨Z1217,Z5371,Z1217,Z1217⟩,⟨Z2076,(R (R Z6558 u28 28) u111 111),Z2076,Z2076⟩,⟨(R u57 Z2945 57),(R Z7643 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z647 u69 69),Z4768,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1553,(R Z5486 u91 91),Z1553,Z1553⟩,⟨(R u100 Z2283 100),(R Z6844 u28 28),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3353,Z7839,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3750,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4950,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u100 Z1794 100),Z5764,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u82 Z2596 82),(R Z7072 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u71 Z369 71),Z4231,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),Z5245,(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z1969,(R Z6094 u116 116),Z1969,Z1969⟩,⟨Z2832,(R Z7356 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z546,Z4535,Z546,Z546⟩,⟨(R u57 Z1248 57),Z5399,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z6658,Z2145,Z2145⟩,⟨(R u57 Z3022 57),(R Z7683 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z687,Z4796,Z687,Z687⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5515,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6895,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z699 u94 94),(R Z4805 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1638,Z5546,Z1638,Z1638⟩,⟨(R u126 Z2380 126),Z6900,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z247,Z3757,Z247,Z247⟩,⟨(R u65 Z854 65),(R Z4960 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1846 100),Z5770,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2619,(R Z7079 u111 111),Z2619,Z2619⟩⟩,⟨⟨(R u1 Z392 1),(R Z4255 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1105,Z5272,Z1105,Z1105⟩,⟨Z1975,Z6154,Z1975,Z1975⟩,⟨(R Z2850 u63 63),(R Z7386 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z553,Z4561,Z553,Z553⟩,⟨(R u121 Z1271 121),Z5405,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6694 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7697,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z733 71),Z4835,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5584,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6959,Z2454,Z2454⟩⟩,⟨⟨(R Z296 u69 69),Z3974,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u82 Z910 82),Z5008,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1879,Z5825,Z1879,Z1879⟩,⟨(R (R Z2664 u116 116) u123 123),Z7191,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z450,Z4306,Z450,Z450⟩,⟨(R u7 Z1146 7),(R Z5316 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R Z6342 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2869 127),Z7455,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z584,Z4663,Z584,Z584⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5433 u91 91),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R u107 Z2238 107) u111 111) u123 123),Z6753,(R (R (R u107 Z2238 107) u111 111) u123 123),(R (R (R u107 Z2238 107) u111 111) u123 123)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7748 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3632,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z785,Z4881,Z785,Z785⟩,⟨(R Z1734 u36 36),Z5633,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2503 u111 111),(R Z6993 u28 28),(R Z2503 u111 111),(R Z2503 u111 111)⟩⟩,⟨⟨(R u71 Z322 71),Z4031,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1002 84),Z5042,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1919 u69 69),Z5855,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7244,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z477,(R Z4359 u91 91),Z477,Z477⟩,⟨Z1196,Z5346,Z1196,Z1196⟩,⟨(R u100 Z2062 100),Z6510,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2920,(R Z7590 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z626,Z4722,Z626,Z626⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5466 u91 91),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2271 107),Z6807,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3306 126),Z7819,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z805,Z4931,Z805,Z805⟩,⟨Z1755,Z5732,Z1755,Z1755⟩,⟨(R u121 Z2547 121),(R Z7025 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4103,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1058,Z5205,Z1058,Z1058⟩,⟨Z1953,Z6010,Z1953,Z1953⟩,⟨(R u126 Z2806 126),Z7286,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z493,Z4443,Z493,Z493⟩,⟨Z1223,Z5378,Z1223,Z1223⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6590 u111 111),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2952 121),Z7656,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z653,Z4781,Z653,Z653⟩,⟨(R Z1579 u63 63),(R Z5492 u91 91),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u100 Z2288 100),(R Z6879 u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3430,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z704 u94 94),(R Z4809 u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1649,Z5562,Z1649,Z1649⟩,⟨(R u126 Z2388 126),Z6913,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z270,Z3799,Z270,Z270⟩,⟨(R u84 (R u82 Z894 82) 84),(R Z4964 u91 91),(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨(R u100 Z1853 100),Z5775,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2630,Z7124,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z415 65),Z4274,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u82 Z1114 82),Z5285,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1984 7),(R Z6194 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2854,Z7416,Z2854,Z2854⟩⟩,⟨⟨Z561,Z4574,Z561,Z561⟩,⟨Z1288,Z5410,Z1288,Z1288⟩,⟨Z2180,Z6713,Z2180,Z2180⟩,⟨Z3116,Z7713,Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z745 71),Z4853,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5606,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z6964,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z304 7),(R Z3990 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z938 u20 20),Z5015,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,Z5833,Z1894,Z1894⟩,⟨Z2671,Z7198,Z2671,Z2671⟩⟩,⟨⟨Z456,(R Z4326 u91 91),Z456,Z456⟩,⟨(R u71 Z1161 71),(R Z5321 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6430,Z2030,Z2030⟩,⟨Z2885,Z7475,Z2885,Z2885⟩⟩,⟨⟨Z591,Z4675,Z591,Z591⟩,⟨(R u84 Z1431 84),(R Z5439 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2242,(R Z6762 u116 116),Z2242,Z2242⟩,⟨(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127),(R Z7755 u28 28),(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z791,Z4886,Z791,Z791⟩,⟨(R u100 Z1739 100),Z5640,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2507,(R Z6997 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z330 71),Z4043,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5047,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R Z1923 u69 69),Z5869,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2755,(R Z7252 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z481,Z4383,Z481,Z481⟩,⟨Z1206,Z5350,Z1206,Z1206⟩,⟨(R u100 Z2069 100),(R Z6526 u116 116),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2927 u116 116),(R (R Z7594 u28 28) u111 111),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z632,Z4741,Z632,Z632⟩,⟨Z1485,(R Z5470 u91 91),Z1485,Z1485⟩,⟨(R u107 Z2275 107),Z6830,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3320,(R Z7824 u111 111),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3694,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z809,Z4942,Z809,Z809⟩,⟨(R (R Z1787 u36 36) u43 43),Z5741,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2556,(R Z7036 u116 116),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z362 71),Z4190,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1070 u69 69),(R Z5216 u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1960,Z6026,Z1960,Z1960⟩,⟨(R u126 Z2813 126),(R Z7322 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4451,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1227 84),Z5391,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6618 u111 111),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2963 121),Z7669,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4788,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1588 127),(R Z5497 u91 91),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6888,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z713 7),Z4819,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1653 u94 94),Z5568,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2394 126),Z6926,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z287,Z3824,Z287,Z287⟩,⟨(R u84 (R u82 Z901 82) 84),Z4976,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨(R u100 Z1862 100),Z5780,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2638 u179 179),Z7157,(R Z2638 u179 179),(R Z2638 u179 179)⟩⟩,⟨⟨(R u65 Z424 65),Z4286,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,Z5295,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z6250,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2859 127),Z7440,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z575,Z4631,Z575,Z575⟩,⟨(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),(R Z5421 u91 91),(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2187,Z6722,Z2187,Z2187⟩,⟨(R (R Z3121 u116 116) u123 123),Z7723,(R (R Z3121 u116 116) u123 123),(R (R Z3121 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z770,Z4860,Z770,Z770⟩,⟨(R u65 Z1703 65),Z5613,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6970,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z310 7),Z4010,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z943,Z5019,Z943,Z943⟩,⟨Z1900,Z5840,Z1900,Z1900⟩,⟨(R (R Z2691 u20 20) u36 36),Z7223,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z462,(R Z4343 u91 91),Z462,Z462⟩,⟨(R u71 Z1169 71),(R Z5325 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u36 36),(R Z6454 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7485,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z597,Z4686,Z597,Z597⟩,⟨(R u84 Z1437 84),(R Z5456 u91 91),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2261,(R Z6783 u28 28),Z2261,Z2261⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7776,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨Z797,Z4892,Z797,Z797⟩,⟨Z1744,Z5647,Z1744,Z1744⟩,⟨(R u57 Z2518 57),Z7005,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z334,(R Z4063 u91 91),Z334,Z334⟩,⟨Z1032,Z5052,Z1032,Z1032⟩,⟨Z1931,Z5978,Z1931,Z1931⟩,⟨Z2764,Z7273,Z2764,Z2764⟩⟩,⟨⟨Z485,Z4411,Z485,Z485⟩,⟨Z1212,Z5368,Z1212,Z1212⟩,⟨(R u100 Z2073 100),(R Z6546 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2939 57),Z7599,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z641,Z4746,Z641,Z641⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5483 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),(R Z6840 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3328,Z7833,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3727,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z833 u18 18) u145 145),Z4947,(R (R Z833 u18 18) u145 145),(R (R Z833 u18 18) u145 145)⟩,⟨(R Z1791 u43 43),Z5750,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),Z7049,(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z366 71),Z4211,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1075 u69 69),(R Z5220 u91 91),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1965,Z6074,Z1965,Z1965⟩,⟨Z2821,Z7338,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z526 107),Z4462,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u57 Z1239 57),Z5395,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z6642 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7675 u111 111),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z679,Z4793,Z679,Z679⟩,⟨(R Z1600 u91 91),(R Z5503 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2330,Z6892,Z2330,Z2330⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z720 7),Z4828,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1658 u94 94),Z5575,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2423 u43 43),Z6935,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,⟨(R u84 (R u82 Z905 82) 84),Z4988,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5786,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2658,Z7169,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z431 65),Z4295,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),Z5305,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R Z6310 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,(R Z7447 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z579,Z4654,Z579,Z579⟩,⟨(R u82 Z1328 82),(R Z5426 u91 91),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u107 Z2224 107),Z6743,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3202 126),(R Z7734 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z779,Z4864,Z779,Z779⟩,⟨Z1717,Z5628,Z1717,Z1717⟩,⟨Z2499,Z6978,Z2499,Z2499⟩⟩,⟨⟨(R u7 Z317 7),Z4022,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 (R u82 Z997 82) 84),Z5037,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1908,Z5847,Z1908,Z1908⟩,⟨Z2735,Z7234,Z2735,Z2735⟩⟩,⟨⟨Z470,(R Z4350 u91 91),Z470,Z470⟩,⟨(R u71 Z1175 71),Z5337,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2057 100),(R Z6494 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2908,Z7582,Z2908,Z2908⟩⟩,⟨⟨Z609,Z4702,Z609,Z609⟩,⟨(R Z1443 u91 91),(R Z5460 u91 91),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6787,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u126 Z3302 126),(R Z7792 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3663,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z801,Z4899,Z801,Z801⟩,⟨(R u100 Z1751 100),Z5711,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2538 121),Z7018,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4091,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1051,Z5201,Z1051,Z1051⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5994,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z2770 u125 125),Z7279,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z489,Z4431,Z489,Z489⟩,⟨(R u84 Z1219 84),Z5374,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2080,(R (R Z6562 u28 28) u116 116),Z2080,Z2080⟩,⟨(R u57 Z2946 57),(R Z7645 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z649 u69 69),(R Z4769 u91 91),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1554,(R Z5488 u91 91),Z1554,Z1554⟩,⟨Z2284,(R (R Z6846 u28 28) u116 116),Z2284,Z2284⟩,⟨Z3355,Z7845,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3752,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4953 u91 91),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z5765,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R u82 Z2605 82),Z7073,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R u71 Z370 71),Z4239,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5261,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1971,Z6126,Z1971,Z1971⟩,⟨Z2838,Z7377,Z2838,Z2838⟩⟩,⟨⟨Z547,Z4539,Z547,Z547⟩,⟨(R u57 Z1250 57),Z5400,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,(R Z6666 u116 116),Z2151,Z2151⟩,⟨(R u57 Z3033 57),Z7684,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z689,Z4797,Z689,Z689⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5519,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6896,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3425,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z701 u94 94),(R Z4806 u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1640,Z5547,Z1640,Z1640⟩,⟨(R u126 Z2382 126),Z6902,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z267,Z3765,Z267,Z267⟩,⟨(R u65 Z856 65),(R Z4961 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1848 100),Z5771,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2620,(R Z7080 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z395 1),Z4259,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1106,Z5273,Z1106,Z1106⟩,⟨Z1976,(R Z6162 u116 116),Z1976,Z1976⟩,⟨(R Z2851 u63 63),Z7388,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z555,Z4562,Z555,Z555⟩,⟨(R u121 Z1279 121),Z5406,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,Z6698,Z2171,Z2171⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7699,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3503,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z736 71),Z4836,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5603,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6960,Z2459,Z2459⟩⟩,⟨⟨(R Z297 u69 69),Z3975,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u82 Z915 82),Z5010,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1885,Z5826,Z1885,Z1885⟩,⟨(R Z2665 u123 123),(R Z7192 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z452,Z4307,Z452,Z452⟩,⟨(R u7 Z1148 7),(R Z5317 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6406,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,Z7468,Z2874,Z2874⟩⟩,⟨⟨Z585,Z4666,Z585,Z585⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5436 u91 91),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R u107 Z2239 107) u123 123),(R Z6754 u28 28),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨(R u127 Z3246 127),(R Z7749 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z787,Z4883,Z787,Z787⟩,⟨(R Z1735 u36 36),Z5635,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2504 u111 111),(R Z6994 u28 28),(R Z2504 u111 111),(R Z2504 u111 111)⟩⟩,⟨⟨(R u71 Z327 71),Z4034,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1004 84),Z5043,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1920 u69 69),Z5858,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2748,(R Z7248 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z478,(R Z4362 u91 91),Z478,Z478⟩,⟨Z1197,Z5347,Z1197,Z1197⟩,⟨Z2064,Z6514,Z2064,Z2064⟩,⟨Z2924,(R Z7591 u28 28),Z2924,Z2924⟩⟩,⟨⟨Z628,Z4734,Z628,Z628⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5467 u91 91),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2272 107),(R Z6808 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3317,(R Z7820 u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨Z806,Z4935,Z806,Z806⟩,⟨Z1757,Z5736,Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z7027,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4106,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1062,Z5206,Z1062,Z1062⟩,⟨Z1954,Z6014,Z1954,Z1954⟩,⟨(R u126 Z2807 126),Z7289,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z496,Z4446,Z496,Z496⟩,⟨Z1224,Z5379,Z1224,Z1224⟩,⟨(R u121 Z2115 121),(R Z6594 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z7663,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z654,Z4782,Z654,Z654⟩,⟨Z1581,(R Z5494 u91 91),Z1581,Z1581⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z705,(R Z4810 u91 91),Z705,Z705⟩,⟨Z1650,Z5564,Z1650,Z1650⟩,⟨(R u126 Z2390 126),Z6919,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z271,Z3800,Z271,Z271⟩,⟨(R u82 Z895 82),Z4972,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u100 Z1855 100),Z5776,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2632,(R Z7132 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z418 65),Z4275,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1118,Z5290,Z1118,Z1118⟩,⟨(R u7 Z1986 7),Z6206,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2855,(R Z7424 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z564,Z4582,Z564,Z564⟩,⟨(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),Z5412,(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2183,Z6716,Z2183,Z2183⟩,⟨(R (R Z3118 u116 116) u123 123),Z7714,(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z748 71),Z4854,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z5610,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6965,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3991 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z940 u20 20),Z5016,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z5835,Z1897,Z1897⟩,⟨Z2677,(R Z7200 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z459,(R Z4330 u91 91),Z459,Z459⟩,⟨(R u71 Z1163 71),(R Z5322 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,(R Z6442 u116 116),Z2038,Z2038⟩,⟨Z2888,(R Z7476 u111 111),Z2888,Z2888⟩⟩,⟨⟨Z593,Z4679,Z593,Z593⟩,⟨Z1432,(R Z5440 u91 91),Z1432,Z1432⟩,⟨Z2254,(R Z6769 u28 28),Z2254,Z2254⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7759 u28 28),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3642,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z794,Z4887,Z794,Z794⟩,⟨(R u100 Z1740 100),Z5641,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4054,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1013 84),Z5048,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨Z2757,(R Z7253 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z482,Z4391,Z482,Z482⟩,⟨(R Z1207 u20 20),Z5363,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2070,(R Z6534 u28 28),Z2070,Z2070⟩,⟨Z2928,(R (R Z7595 u28 28) u116 116),Z2928,Z2928⟩⟩,⟨⟨Z635,Z4743,Z635,Z635⟩,⟨Z1487,(R Z5471 u91 91),Z1487,Z1487⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6831,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3322,Z7826,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3696,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z810,Z4944,Z810,Z810⟩,⟨(R Z1788 u36 36),Z5744,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2560,Z7038,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z363 71),Z4191,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1072 u69 69),(R Z5217 u91 91),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1961,Z6030,Z1961,Z1961⟩,⟨(R u126 Z2815 126),Z7326,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4454,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1228,Z5392,Z1228,Z1228⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6622 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7672,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4789,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1589 127),(R Z5499 u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6889,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3449,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z714 7),Z4820,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1654 u94 94),Z5569,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2396,Z6928,Z2396,Z2396⟩⟩,⟨⟨Z288,Z3825,Z288,Z288⟩,⟨(R u84 (R u82 Z902 82) 84),Z4977,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5781,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2651,Z7159,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z427 65),Z4287,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),Z5296,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z6286 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2860 127),(R Z7444 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z576,Z4643,Z576,Z576⟩,⟨(R u82 Z1316 82),(R Z5423 u91 91),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2188,Z6731,Z2188,Z2188⟩,⟨(R Z3123 u116 116),(R Z7728 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z771,Z4861,Z771,Z771⟩,⟨(R u65 Z1704 65),Z5614,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2493,(R Z6972 u28 28),Z2493,Z2493⟩⟩,⟨⟨(R u7 Z314 7),Z4011,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z947 84),Z5029,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,Z5841,Z1902,Z1902⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7228 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨Z466,(R Z4345 u91 91),Z466,Z466⟩,⟨(R u71 Z1171 71),Z5333,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u36 36),Z6466,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7568 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z598,Z4695,Z598,Z598⟩,⟨(R u84 Z1438 84),(R Z5457 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6784,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7777,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3649,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z798,Z4895,Z798,Z798⟩,⟨Z1746,Z5648,Z1746,Z1746⟩,⟨(R u57 Z2525 57),Z7012,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4071,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1044,Z5054,Z1044,Z1044⟩,⟨Z1937,Z5982,Z1937,Z1937⟩,⟨(R Z2766 u125 125),(R Z7275 u111 111),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z486,Z4415,Z486,Z486⟩,⟨(R u84 Z1213 84),Z5369,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u100 Z2074 100),(R Z6550 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2940 57),(R Z7628 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z644,Z4748,Z644,Z644⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5484 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2281,(R Z6841 u28 28),Z2281,Z2281⟩,⟨Z3351,(R Z7834 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3729,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4948,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u100 Z1792 100),Z5761,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),(R Z7051 u116 116),(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z367 71),Z4214,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1076,Z5229,Z1076,Z1076⟩,⟨Z1966,Z6082,Z1966,Z1966⟩,⟨Z2825,Z7339,Z2825,Z2825⟩⟩,⟨⟨(R u107 Z532 107),Z4463,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u57 Z1242 57),Z5397,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z6646 u116 116),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7676 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z680,Z4794,Z680,Z680⟩,⟨Z1606,(R Z5504 u91 91),Z1606,Z1606⟩,⟨Z2339,Z6893,Z2339,Z2339⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z722 7),Z4831,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5578,Z1659,Z1659⟩,⟨(R Z2425 u63 63),(R Z6936 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,⟨(R u84 (R u82 Z906 82) 84),Z4989,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5817,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R Z2660 u116 116) u123 123),Z7182,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z436,Z4298,Z436,Z436⟩,⟨(R u7 Z1141 7),Z5308,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z6330,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2865 127),(R Z7449 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z581,Z4655,Z581,Z581⟩,⟨(R Z1337 u94 94),(R Z5428 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 Z2230 107),Z6744,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3204 126),(R (R Z7739 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3606,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z780,Z4865,Z780,Z780⟩,⟨Z1720,Z5629,Z1720,Z1720⟩,⟨Z2500,(R Z6980 u116 116),Z2500,Z2500⟩⟩,⟨⟨(R u71 Z319 71),Z4023,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 (R u82 Z998 82) 84),Z5038,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1909,Z5848,Z1909,Z1909⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7240,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z472,(R Z4351 u91 91),Z472,Z472⟩,⟨Z1182,Z5338,Z1182,Z1182⟩,⟨Z2058,Z6498,Z2058,Z2058⟩,⟨Z2912,Z7584,Z2912,Z2912⟩⟩,⟨⟨Z620,Z4703,Z620,Z620⟩,⟨Z1447,(R Z5461 u91 91),Z1447,Z1447⟩,⟨(R Z2268 u36 36),Z6788,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3303 126),Z7797,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3665,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z802,Z4901,Z802,Z802⟩,⟨(R u100 Z1752 100),Z5714,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2541 121),(R Z7020 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4094,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1053,Z5202,Z1053,Z1053⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5998,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R Z2771 u125 125),(R Z7280 u111 111),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z490,Z4438,Z490,Z490⟩,⟨(R u84 Z1220 84),Z5375,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,(R Z6566 u28 28),Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7648 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4774,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1555,(R Z5489 u91 91),Z1555,Z1555⟩,⟨(R u100 Z2285 100),Z6848,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3753,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z849 65),(R Z4955 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z5766,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R Z2607 u116 116),Z7075,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z386,Z4243,Z386,Z386⟩,⟨(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),Z5266,(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z1972,(R Z6130 u28 28),Z1972,Z1972⟩,⟨(R Z2847 u63 63),Z7382,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z548,Z4543,Z548,Z548⟩,⟨(R u57 Z1253 57),Z5401,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6674,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3043 u43 43) u63 63),(R Z7690 u28 28),(R (R Z3043 u43 43) u63 63),(R (R Z3043 u43 43) u63 63)⟩⟩,⟨⟨Z691,(R Z4800 u91 91),Z691,Z691⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5540,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2346 u125 125),Z6897,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40785 ok40785)
