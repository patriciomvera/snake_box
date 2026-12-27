import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s26256 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026919677798285319) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 8265042163909842763828) (lf 15369412773) (lf 15369412773)) (node (lf 114912455614601) (lf 1103490769484300296) (lf 114912455614601) (lf 114912455614601)) (node (lf 17248936113) (lf 999900283084193824) (lf 17248936113) (lf 17248936113))) (node (node (lf 352267) (lf 1026938371845161046) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1026937269984591930) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 1130512368456482842) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007261) (lf 13288407110) (lf 2007261) (lf 2007261))) (node (node (lf 14161207443) (lf 963853888912834584) (lf 14161207443) (lf 14161207443)) (node (lf 16577454231) (lf 8486421118188385828936) (lf 16577454231) (lf 16577454231)) (node (lf 12765570287405265141786) (lf 16845766704) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195179)) (node (node (lf 12684845205) (lf 8043645201829859950636) (lf 12684845205) (lf 12684845205)) (node (lf 15235375299) (lf 9150611997831264501844) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 84671522357256) (lf 15504023779) (lf 15504023779)) (lf 3441003))) (node (node (node (lf 1204363) (lf 136348770959418) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 954862084163272756) (lf 11879637157) (lf 11879637157)) (node (lf 981897982156300482) (lf 1103475376589717516) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007267) (lf 12349390886) (lf 2007267) (lf 2007267))) (node (node (lf 253969) (lf 1026943867054456843) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 1035953265466703930) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 16442982432) (lf 6107603027) (lf 6107603027)) (lf 3219847)) (node (node (lf 12147957909) (lf 8412634115505134338072) (lf 12147957909) (lf 12147957909)) (node (lf 16711622809) (lf 8265123239698251857992) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 134706147819630) (lf 14832804045) (lf 14832804045)) (lf 3408193)) (node (node (lf 6375596059) (lf 8486421102795223040044) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 1026938371241181270) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788370116) (lf 114358336749576) (lf 134155788370116) (lf 134155788370116)) (lf 3539321))) (node (node (node (lf 4630683653) (lf 1026930672914726923) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 8486529193584326639668) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1130491477332590612) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 12349472816) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 125353386295396) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 900825487046672448) (lf 12953460909) (lf 12953460909)) (node (lf 186922681647172) (lf 138001058676774) (lf 186922681647172) (lf 186922681647172)) (lf 3195149)) (node (node (lf 14429642899) (lf 8412724187497681911832) (lf 14429642899) (lf 14429642899)) (node (lf 12953575599) (lf 8265096220299510841420) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195727) (lf 16443277380) (lf 123710025195727) (lf 123710025195727)) (lf 3293515)) (node (node (lf 15101075617) (lf 8412697176895033917484) (lf 15101075617) (lf 15101075617)) (node (lf 56630687883331) (lf 8486529217773582450784) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846534) (lf 9396092940) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 918817895927611416))) (node (node (node (lf 1122439) (lf 1117004865827602443) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 981894675969933370) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 138001058545686) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 15973417070) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879456905) (lf 8412490000317058220056) (lf 11879456905) (lf 11879456905)) (node (lf 169328347742228) (lf 8412679173491640680512) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104419007622332438) (lf 138001461362730) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3490073)) (node (node (lf 720660063086346376) (lf 8264952087519248678956) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9445602264933595545760) (lf 9150611993433217990732) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490593) (lf 1130525565817438282) (lf 141302345490593) (lf 141302345490593)) (lf 3391835)) (node (node (lf 12013887651) (lf 94566456573996) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 1117019159881777254) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 876621) (lf 999900282413105174) (lf 876621) (lf 876621)) (lf 963864887586111532)))) (node (node (node (node (lf 286739) (lf 98965375500340) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 9150485879449511854132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936859236700815496) (lf 1103496267042521096) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17181819056) (lf 122056528871456) (lf 17181819056) (lf 17181819056))) (node (node (lf 1400971) (lf 1117010364392734806) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 1035945568885194810) (lf 7449468967) (lf 7449468967)) (node (lf 14027448521) (lf 1130525562596212762) (lf 14027448521) (lf 14027448521)) (node (lf 1720444884563640414) (lf 13959495760) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1220629) (lf 1116976278525132824) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270038) (lf 8265096218100487585864) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224371956933029675210) (lf 134703329247300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244337)) (node (node (lf 14832377997) (lf 864785693569187884) (lf 14832377997) (lf 14832377997)) (node (lf 55530505183301) (lf 1117009263874359380) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 93467615510536) (lf 15504007331) (lf 15504007331)) (lf 3482023))) (node (node (node (lf 1597587) (lf 1008911878707740736) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 8486466143189543338036) (lf 11879637129) (lf 11879637129)) (node (lf 981896882577490058) (lf 138001461116940) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023651) (lf 12752044070) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 1035951066443415563) (lf 647215) (lf 647215)) (node (lf 1369129474381430828) (lf 126450951569466) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 1103473179177041956) (lf 14430150867) (lf 14430150867)) (lf 3293443)) (node (node (lf 12147925125) (lf 8265096191712208519192) (lf 12147925125) (lf 12147925125)) (node (lf 16711688377) (lf 1008916274808094792) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 138002266832970) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 53330676293663) (lf 8265096202707324796972) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289221) (lf 117656200757334) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (lf 3359103))) (node (node (node (lf 13221568645) (lf 109958276907015) (lf 13221568645) (lf 13221568645)) (node (lf 32438747488291) (lf 1035926877456089140) (lf 32438747488291) (lf 32438747488291)) (node (lf 936861435992506508) (lf 138001058529300) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 108863462883376) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 1117019160485757030) (lf 5435957261) (lf 5435957261)) (node (lf 1450129) (lf 8412634137495366893632) (lf 1450129) (lf 1450129)) (node (lf 117112149942421) (lf 1103492970520854566) (lf 117112149942421) (lf 117112149942421)) (lf 3244303)) (node (node (lf 13745439023113) (lf 1026904285038542872) (lf 13745439023113) (lf 13745439023113)) (node (lf 21475368992) (lf 8412679180088710447180) (lf 21475368992) (lf 21475368992)) (node (lf 123160269373646) (lf 138001863475268) (lf 123160269373646) (lf 123160269373646)) (lf 3211601)) (node (node (lf 2617548835) (lf 8412724198492798189612) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 9150621011627589025888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 12349243412) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1026904284635267079))) (node (node (node (lf 1122313) (lf 963886877550231636) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 109958276907066) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 1130517865746268182) (lf 14966989007) (lf 14966989007)) (node (lf 140754200477940) (lf 107764891058244) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14027202705) (lf 774702707247513624) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 981890278997311552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 1130517867088445482) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293467)) (node (node (lf 828750302635262088) (lf 810742499382820908) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1597507) (lf 1117004865827848268) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 1130525566220091472) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3539291)) (node (node (lf 29140078338083) (lf 1026919677798334516) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 1130488177992351752) (lf 40136939708425) (lf 40136939708425)) (node (lf 630829) (lf 7305793441184017317910) (lf 630829) (lf 630829)) (lf 1026915282369413164)))) (node (node (node (node (lf 1138821) (lf 119856096297018) (lf 1138821) (lf 1138821)) (node (lf 1324114368627269638) (lf 8265060178308352278580) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1663051) (lf 1130525561388253192) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 828759099465662500) (lf 974947) (lf 974947))) (node (node (lf 9887797105876965343236) (lf 1035947767908483083) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040468655) (lf 1026940568519524410) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1130496975696117792) (lf 123709085556881) (lf 123709085556881)) (lf 17249018081)) (node (node (lf 46732801155093) (lf 7822320290746845429784) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 9150539933640156676168) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956382669815962) (lf 138002266783818) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424565)) (node (node (lf 990895282853200020) (lf 8486403088396713525292) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 117111478853827) (lf 9150566962934502342742) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139264549) (lf 882809989696618504) (lf 57731139264549) (lf 57731139264549)) (lf 3506547))) (node (node (node (lf 872488965) (lf 105562176995392) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 8265123228703135580212) (lf 12416491657) (lf 12416491657)) (node (lf 5436448843) (lf 1103496267310956556) (lf 5436448843) (lf 5436448843)) (node (lf 2056403) (lf 11140923430) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 1035953267681312868) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 136347898544186) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 138001461313572) (lf 14698602707) (lf 14698602707)) (lf 3383707)) (node (node (lf 1237015) (lf 8043744270026546003992) (lf 1237015) (lf 1237015)) (node (lf 172627285327898) (lf 1026930673317609544) (lf 172627285327898) (lf 172627285327898)) (node (lf 69825498701911) (lf 138003609010270) (lf 69825498701911) (lf 69825498701911)) (lf 3211591)) (node (node (lf 10625612834976808763408) (lf 9150539918246993887276) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 7822338331541218279556) (lf 8486529214475047567450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 828755799320117260) (lf 57731273252903) (lf 57731273252903)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 109960223506504) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 98964503085108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 16442884116) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 13154844740) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 136347495776267) (lf 3288604689) (lf 3288604689)) (node (lf 3959840803) (lf 918839885556187200) (lf 3959840803) (lf 3959840803)) (node (lf 1098995421161226388) (lf 16443031590) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195157)) (node (node (lf 1261025489527668744) (lf 1035911485635477528) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115691389089) (lf 981896876067078220) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332689952801) (lf 16443293766) (lf 53332689952801) (lf 53332689952801)) (lf 3391829)) (node (node (lf 2886000675) (lf 8486529189186280128556) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 1117015861346893920) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 114359142055956) (lf 66527500755017) (lf 66527500755017)) (lf 1116976279532273688))) (node (node (node (lf 10268778629) (lf 1026937269984591879) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292621) (lf 981896874993221690) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1130491477735243802) (lf 16040714443) (lf 16040714443)) (node (lf 140754200461496) (lf 14899724382) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1812111379) (lf 7896017195049270280216) (lf 1812111379) (lf 1812111379)) (node (lf 12819308695) (lf 1008911878103760960) (lf 12819308695) (lf 12819308695)) (node (lf 1108007568553853078) (lf 134701583761450) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3277089)) (node (node (lf 50031738707987) (lf 1008900880973905964) (lf 50031738707987) (lf 50031738707987)) (node (lf 13356277955) (lf 8265105231896812109908) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214430625952) (lf 2007144) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3408225)) (node (node (lf 11611185315) (lf 7896071253637961613364) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874309) (lf 1130494775062216712) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291535) (lf 122055857782806) (lf 69826438291535) (lf 69826438291535)) (lf 94567328989228)))) (node (node (node (node (lf 1138823) (lf 125353654517818) (lf 1138823) (lf 1138823)) (node (lf 1433767) (lf 918833288486420532) (lf 1433767) (lf 1433767)) (node (lf 99740291179273090748661770) (lf 1130484879725854732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 108862657576996) (lf 679987) (lf 679987))) (node (node (lf 11610988677) (lf 119855828156506) (lf 11610988677) (lf 11610988677)) (node (lf 12819226791) (lf 1035951066443415610) (lf 12819226791) (lf 12819226791)) (node (lf 15101206673) (lf 138001461280800) (lf 15101206673) (lf 15101206673)) (lf 17248821441)) (node (node (lf 117108257235091) (lf 8412616101106624823320) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581241) (lf 8486466154184659615816) (lf 1581241) (lf 1581241)) (node (lf 1810651) (lf 2056376) (lf 1810651) (lf 1810651)) (lf 3440955)) (node (node (lf 2214846491) (lf 7896125292435443646508) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 9150593984532266614870) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 104462732296200) (lf 57731139018789) (lf 57731139018789)) (lf 3424633))) (node (node (node (lf 1409392645) (lf 963880280480464968) (lf 1409392645) (lf 1409392645)) (node (lf 96768164659336) (lf 8412724202890844700724) (lf 96768164659336) (lf 96768164659336)) (node (lf 12248998395249496195084) (lf 1130525561656688652) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1728691) (lf 101166479114282) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 1117018060974129252) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 8265042170506912530496) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 134701181108260) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 10256777031044682629126) (lf 9150548914451132366872) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581245) (lf 1035937873914544200) (lf 1581245) (lf 1581245)) (node (lf 69825364418639) (lf 1103490773510832196) (lf 69825364418639) (lf 69825364418639)) (lf 3342663)) (node (node (lf 12953329817) (lf 8486466138791496826924) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 1035947768177016922) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 12349177868) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 810731504870522904))) (node (node (node (lf 73735) (lf 1035940071326973963) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 1026926274868150330) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 1130491477466808342) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 13557497930) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 6641602569237720039448) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 954868681233039424) (lf 1466515) (lf 1466515)) (node (lf 52232641470487) (lf 1103512761730449446) (lf 52232641470487) (lf 52232641470487)) (lf 3277079)) (node (node (lf 88520954912905) (lf 7084360466799689891884) (lf 88520954912905) (lf 88520954912905)) (node (lf 141300197695649) (lf 9150593979034708475980) (lf 141300197695649) (lf 141300197695649)) (node (lf 193520556703776) (lf 1103512763877933126) (lf 193520556703776) (lf 193520556703776)) (lf 3359063)) (node (node (lf 15235063971) (lf 1035922479409578028) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 125352782151780) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960491) (lf 828753600967917590) (lf 7449960491) (lf 7449960491)) (lf 918828891043889196))) (node (node (node (lf 13490135177) (lf 1117009264881107028) (lf 13490135177) (lf 13490135177)) (node (lf 846771849111306380) (lf 112157300195386) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 1130500273828397082) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 13154189380) (lf 2056381) (lf 2056381))) (node (node (lf 12013707411) (lf 810731502924365848) (lf 12013707411) (lf 12013707411)) (node (lf 12819259543) (lf 1026926276613275712) (lf 12819259543) (lf 12819259543)) (node (lf 1558297154224275530) (lf 138001461411888) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227943)) (node (node (lf 10805797013) (lf 1116987273641410604) (lf 10805797013) (lf 10805797013)) (node (lf 13624729795) (lf 8412724220483030745172) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 134706147213416) (lf 7181492323) (lf 7181492323)) (lf 3539297)) (node (node (lf 12148121765) (lf 8486367063997741006900) (lf 12148121765) (lf 12148121765)) (node (lf 12101532530700077023300) (lf 134702523547656) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911055) (lf 10335617050) (lf 16040911055) (lf 16040911055)) (lf 94567329153068))))) (node (node (node (node (node (lf 286725) (lf 1035926879402246196) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 8412616116499787612212) (lf 15369281669) (lf 15369281669)) (node (lf 114912455598217) (lf 1130512367248523272) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040730801) (lf 12751994912) (lf 16040730801) (lf 16040730801))) (node (node (lf 614411) (lf 1035945571099918422) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 116555346772026) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 1130514567479771162) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007229) (lf 130855172161606) (lf 2007229) (lf 2007229))) (node (node (lf 12013756563) (lf 1026904284635545624) (lf 12013756563) (lf 12013756563)) (node (lf 16577257623) (lf 918844282260521032) (lf 16577257623) (lf 16577257623)) (node (lf 122610245066907) (lf 1130525564072607792) (lf 122610245066907) (lf 122610245066907)) (lf 3244331)) (node (node (lf 10805747853) (lf 8265006130714777223212) (lf 10805747853) (lf 10805747853)) (node (lf 1613893) (lf 1026937271729553492) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 87970057289736) (lf 15369789635) (lf 15369789635)) (lf 3244399))) (node (node (node (lf 1335435) (lf 9060728890) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 954862085505450036) (lf 12416508069) (lf 12416508069)) (node (lf 8043708269824413548682) (lf 1130496974353940492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 999900283486847014) (lf 2007251) (lf 2007251))) (node (node (lf 647185) (lf 1026943869671735392) (lf 647185) (lf 647185)) (node (lf 35737416622125) (lf 125351439925306) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 16845635616) (lf 6107619411) (lf 6107619411)) (lf 3227907)) (node (node (lf 14295441557) (lf 918817893981454360) (lf 14295441557) (lf 14295441557)) (node (lf 12953526453) (lf 8412697192288196706376) (lf 12953526453) (lf 12953526453)) (node (lf 1810645) (lf 138001864179780) (lf 1810645) (lf 1810645)) (lf 3440961)) (node (node (lf 6375596055) (lf 918828889097732140) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 1035945569153761366) (lf 117111478853765) (lf 117111478853765)) (node (lf 134155788370084) (lf 122054918258696) (lf 134155788370084) (lf 134155788370084)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 1035937872303685639) (lf 9463472261) (lf 9463472261)) (node (lf 32438747504683) (lf 1026919678201331764) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301381) (lf 1103472078591655956) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007221) (lf 999900284157935664) (lf 2007221) (lf 2007221))) (node (node (lf 1140957193) (lf 125352782102539) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 7896125303430559924288) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647124) (lf 138001461329958) (lf 186922681647124) (lf 186922681647124)) (lf 3244301)) (node (node (lf 963853893275631750) (lf 8486511163792654336024) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12886466734) (lf 954875278302806092) (lf 12886466734) (lf 12886466734)) (node (lf 123710025162959) (lf 16845930564) (lf 123710025162959) (lf 123710025162959)) (lf 3342667)) (node (node (lf 123708011454617) (lf 981879283881033772) (lf 123708011454617) (lf 123708011454617)) (node (lf 98530627489893313900199942) (lf 1026943867457142880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 82473304375316) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 954846692946640920))) (node (node (node (lf 1237127) (lf 1117004867103031372) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1008916274136809530) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 138001461198870) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161192) (lf 130854232637544) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14026940553) (lf 8486276976612030644248) (lf 14026940553) (lf 14026940553)) (node (lf 103916265447573) (lf 8486466149786613104704) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248573974) (lf 1130511270018580522) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3195163)) (node (node (lf 828750302635278484) (lf 8412526040109193527340) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9445602264933595480224) (lf 1026932873683042380) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709890896033) (lf 138002266128458) (lf 123709890896033) (lf 123709890896033)) (lf 3440987)) (node (node (lf 15235113123) (lf 1116987274044571692) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 136347898544234) (lf 1646665) (lf 1646665)) (node (lf 876589) (lf 891817189890899990) (lf 876589) (lf 876589)) (lf 981879282806915079)))) (node (node (node (node (lf 548899) (lf 1116991672963498036) (lf 548899) (lf 548899)) (node (lf 1324083581831888902) (lf 900818889976905780) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 110514207752328) (lf 1130517864806744072) (lf 110514207752328) (lf 110514207752328)) (node (lf 15973613744) (lf 10738270240) (lf 15973613744) (lf 15973613744))) (node (node (lf 1663115) (lf 117656804900950) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 117654858416186) (lf 11879702699) (lf 11879702699)) (node (lf 15101206735) (lf 137999044902938) (lf 15101206735) (lf 15101206735)) (node (lf 210015244697710) (lf 14899019870) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 29138736029715) (lf 7379562404179991855128) (lf 29138736029715) (lf 29138736029715)) (node (lf 1107986675349635222) (lf 8412670170690432434248) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956933029675162) (lf 134703463465030) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309873)) (node (node (lf 12684796045) (lf 864785694911365164) (lf 12684796045) (lf 12684796045)) (node (lf 55531042054213) (lf 116556689129556) (lf 55531042054213) (lf 55531042054213)) (node (lf 1035953273856082082) (lf 96766150443016) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359091))) (node (node (node (lf 1597603) (lf 1035933476472012864) (lf 1597603) (lf 1597603)) (node (lf 12416508041) (lf 963869283418030132) (lf 12416508041) (lf 12416508041)) (node (lf 981897982089117834) (lf 1103489670241091596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023635) (lf 999903582021730342) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 1117015861950873696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 126452293746746) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698586323) (lf 1103475378200330276) (lf 14698586323) (lf 14698586323)) (lf 3318163)) (node (node (lf 14295408773) (lf 8412670144302153367576) (lf 14295408773) (lf 14295408773)) (node (lf 16711622809) (lf 9150593976835685220424) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034767) (lf 138002669486160) (lf 53332690034767) (lf 53332690034767)) (lf 3195205)) (node (node (lf 35736342700049) (lf 8412670155297269645356) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907840311429) (lf 1117010363788755030) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273482311) (lf 7305586270103599759372) (lf 57731273482311) (lf 57731273482311)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 109960223342664) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 9150620987438333214772) (lf 58827831894059) (lf 58827831894059)) (node (lf 990906280989769868) (lf 138001461182484) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147479) (lf 11812012080) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 1117019159478976523) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 8486421113790339317824) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 1130514568285077542) (lf 121510330671253) (lf 121510330671253)) (lf 3260687)) (node (node (lf 18143619768329) (lf 9150611964845915668504) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926222913568) (lf 963882477557563468) (lf 175926222913568) (lf 175926222913568)) (node (lf 123160269340878) (lf 1130514570432561222) (lf 123160269340878) (lf 123160269340878)) (lf 3244369)) (node (node (lf 2885984291) (lf 1008900881645305900) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 1035951068054077536) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 12751896596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026904286984699928))) (node (node (node (lf 9739988966106397196292) (lf 1008922871206674439) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 1117002666804314170) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 16442900502) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410315284664) (lf 13289111622) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7674638256168252833928) (lf 7379508360984463310872) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9002857884217955877012) (lf 8412724209487914467392) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 16443064362) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326235)) (node (node (lf 1269787) (lf 918828887084318764) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 112158642618444) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564941984) (lf 134704133898320) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277151)) (node (node (lf 55528894275619) (lf 98963160514612) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874311) (lf 1130491476527284232) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 108861718052886) (lf 1957999) (lf 1957999)) (lf 1035922481355735084)))) (node (node (node (node (lf 1204357) (lf 123154362794042) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 8412634130898297126964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 134699302060040) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 96768029491236) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 119855827992666) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 119853881704506) (lf 11745452199) (lf 11745452199)) (node (lf 14027432081) (lf 1130500274231050272) (lf 14027432081) (lf 14027432081)) (lf 17249018049)) (node (node (lf 46732801122309) (lf 7896107267041817853976) (lf 46732801122309) (lf 46732801122309)) (node (lf 1515701) (lf 954873080621727816) (lf 1515701) (lf 1515701)) (node (lf 15101305051) (lf 134704134553680) (lf 15101305051) (lf 15101305051)) (lf 3522869)) (node (node (lf 990895282853200012) (lf 900814490588217388) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 125907571876035) (lf 8412724221582542372950) (lf 125907571876035) (lf 125907571876035)) (node (lf 55531981545509) (lf 891817188951375880) (lf 55531981545509) (lf 55531981545509)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 918844284206678088) (lf 1409359877) (lf 1409359877)) (node (lf 12416589961) (lf 8412697181293080428596) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 1130517865075179532) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056371) (lf 828759099868315690) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 1035953265466703883) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 7822320312737077985344) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 1103490771363348516) (lf 14430134467) (lf 14430134467)) (lf 3178761)) (node (node (lf 10256524826167014998022) (lf 8265105198911463276568) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1414162721943142426) (lf 9150611991234194735176) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701903) (lf 16443228264) (lf 69825498701903) (lf 69825498701903)) (lf 3227975)) (node (node (lf 10625756950164884619280) (lf 954857687458938924) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412634141899923931268) (lf 1026940568922259546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 93467883945996) (lf 61029808136231) (lf 61029808136231)) (lf 3539327))) (node (node (node (lf 13221666949) (lf 963882479503720524) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 1116991672091082804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 134700107366420) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 13289062470) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 136348770959466) (lf 5436088337) (lf 5436088337)) (node (lf 3959840787) (lf 8043735284817523802176) (lf 3959840787) (lf 3959840787)) (node (lf 9003002017000365523092) (lf 16845684774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162391)) (node (node (lf 88520954929301) (lf 1116976278525526040) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691323553) (lf 9150566957436944203852) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818512) (lf 1130525565549002822) (lf 193520556818512) (lf 193520556818512)) (lf 3424597)) (node (node (lf 3422871587) (lf 1026915280154820652) (lf 3422871587) (lf 3422871587)) (node (lf 127008023060679) (lf 9150621013826612281444) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 122055723565076) (lf 66527500738633) (lf 66527500738633)) (lf 83571944439832))) (node (node (node (lf 13490004101) (lf 1035944471588290644) (lf 13490004101) (lf 13490004101)) (node (lf 846773498580123812) (lf 1008918473160097850) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972615) (lf 1130493676758532122) (lf 14966972615) (lf 14966972615)) (node (lf 2056411) (lf 108864805060676) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 8264952076524132401176) (lf 1812127763) (lf 1812127763)) (node (lf 16577454265) (lf 8486529200181396406336) (lf 16577454265) (lf 16577454265)) (node (lf 9076798001593970114710) (lf 138000118644778) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309861)) (node (node (lf 10404368998033136959498) (lf 1026915279751823404) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624713411) (lf 8412679184486756958292) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 2056296) (lf 1859683) (lf 1859683)) (lf 3440993)) (node (node (lf 12148056227) (lf 8043645206227906461748) (lf 12148056227) (lf 12148056227)) (node (lf 44535120437257) (lf 1103475376321282056) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 10067181590) (lf 69826438291503) (lf 69826438291503)) (lf 1116987273641295883)))) (node (node (node (node (lf 1204359) (lf 126450682773515) (lf 1204359) (lf 1204359)) (node (lf 1892519) (lf 8265096207105371308084) (lf 1892519) (lf 1892519)) (node (lf 99740291233317385855918090) (lf 1130491476795719692) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1666396739890462770) (lf 111061680865316) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13758472325) (lf 119856096591962) (lf 13758472325) (lf 13758472325)) (node (lf 16040452263) (lf 123152416636986) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 1130512368859136032) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3162371)) (node (node (lf 12147925139) (lf 8486403077401597247512) (lf 12147925139) (lf 12147925139)) (node (lf 12953526425) (lf 963880278534307912) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 138003608961118) (lf 15101305045) (lf 15101305045)) (lf 3522875)) (node (node (lf 2214846487) (lf 8043699245025388494892) (lf 2214846487) (lf 2214846487)) (node (lf 117111747322053) (lf 8486529212276024311894) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 107761266884616) (lf 6778560549) (lf 6778560549)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 1008916276754251848) (lf 2483134469) (lf 2483134469)) (node (lf 101166211170440) (lf 8486511179185817124916) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724082885) (lf 134699570495500) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056518695862450) (lf 111062083518506) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695879) (lf 1117018059967332363) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 8412616123096857378880) (lf 12953460909) (lf 12953460909)) (node (lf 8043744303020015894674) (lf 1103512761596231716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293449)) (node (node (lf 10268893331) (lf 963853891597418520) (lf 10268893331) (lf 10268893331)) (node (lf 12685058221) (lf 1117002666804592712) (lf 12685058221) (lf 12685058221)) (node (lf 69825364418591) (lf 1130512371275055172) (lf 69825364418591) (lf 69825364418591)) (lf 3457353)) (node (node (lf 15100813465) (lf 9150548925446248644652) (lf 15100813465) (lf 15100813465)) (node (lf 47834058006599) (lf 1117012562409242714) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526599) (lf 101164465848332) (lf 131407143526599) (lf 131407143526599)) (lf 810731505138958360))) (node (node (node (lf 188423) (lf 112157300195335) (lf 188423) (lf 188423)) (node (lf 95669055742090) (lf 1035933474257109050) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989323) (lf 1130496975025029142) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 13960151120) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 774702702684110872) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 9150539929242110165056) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1103478677137915946) (lf 52232641372183) (lf 52232641372183)) (lf 3293463)) (node (node (lf 101715631349909) (lf 7527082324569524437036) (lf 101715631349909) (lf 101715631349909)) (node (lf 141300197630113) (lf 1008918475173527628) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212113) (lf 1130534361642156102) (lf 123710025212113) (lf 123710025212113)) (lf 3424599)) (node (node (lf 11476983971) (lf 9150620983040286703660) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 1117018060370149476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 91269531746326) (lf 61030076604459) (lf 61030076604459)) (lf 918828891312324652))) (node (node (node (lf 7379382255801213173892) (lf 116557293273172) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 846773498580074636) (lf 1117004865827602490) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750395977) (lf 138001058578458) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105589) (lf 111063962566726) (lf 2105589) (lf 2105589))) (node (node (lf 14161191059) (lf 9150395792063801491480) (lf 14161191059) (lf 14161191059)) (node (lf 12013854871) (lf 1116998268758081600) (lf 12013854871) (lf 12013854871)) (node (lf 1558297154224275482) (lf 1130514568956166192) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260711)) (node (node (lf 10805797005) (lf 7527136367765052981292) (lf 10805797005) (lf 10805797005)) (node (lf 14161600707) (lf 1008922871877861460) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 76974940848136) (lf 6913024067) (lf 6913024067)) (lf 3391845)) (node (node (lf 11611185285) (lf 864790091615698996) (lf 11611185285) (lf 11611185285)) (node (lf 12101532526851584983048) (lf 138001058430984) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040911023) (lf 91270202834976) (lf 16040911023) (lf 16040911023)) (lf 900818890580885556))))) (node (node (node (node (node (lf 548869) (lf 98963160465415) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 8486403092794760036404) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362699792580) (lf 1103492968507588616) (lf 114362699792580) (lf 114362699792580)) (node (lf 17248690353) (lf 108862389141536) (lf 17248690353) (lf 17248690353))) (node (node (lf 1155211) (lf 1035945568885194763) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 1008923970718318650) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1130517866014703642) (lf 123709085573325) (lf 123709085573325)) (node (lf 1810621) (lf 122059347443786) (lf 1810621) (lf 1810621))) (node (node (lf 14161240211) (lf 1035911484024504344) (lf 14161240211) (lf 14161240211)) (node (lf 855785096216887446) (lf 9150503904843137646664) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610245001371) (lf 138000521297968) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 12684894357) (lf 8412580083304722071596) (lf 12684894357) (lf 12684894357)) (node (lf 46734143692867) (lf 9150621005030519259220) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789603) (lf 90169080578056) (lf 15369789603) (lf 15369789603)) (lf 3285391))) (node (node (node (lf 1597579) (lf 900825487650652224) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 8043744285419708792884) (lf 11208532105) (lf 11208532105)) (node (lf 927853687049044106) (lf 1103478675124649996) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 101166210678822) (lf 2007219) (lf 2007219))) (node (node (lf 385055) (lf 1035951066443415559) (lf 385055) (lf 385055)) (node (lf 35737416605713) (lf 1117018059967332410) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839151171) (lf 1130525562998865952) (lf 5839151171) (lf 5839151171)) (lf 3252619)) (node (node (lf 99516071190661) (lf 9150503878454858579992) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622837) (lf 8412724213885960978504) (lf 16711622837) (lf 16711622837)) (node (lf 1810637) (lf 134703463514182) (lf 1810637) (lf 1810637)) (lf 3506497)) (node (node (lf 1318945) (lf 9150503889449974857772) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 1035945570495938646) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 9127657480) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 1035937874518523976) (lf 10000343173) (lf 10000343173)) (node (lf 58827026571307) (lf 9150611980239078457396) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724033677) (lf 1103478675661520916) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 101166881767472) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 125353654730852) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 8043699256020504772672) (lf 12953460881) (lf 12953460881)) (node (lf 1531270608053633044) (lf 1103490771497566246) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162383)) (node (node (lf 1253401) (lf 1008889887871205400) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 9150539935839179931724) (lf 1581121) (lf 1581121)) (node (lf 122610245099727) (lf 1130525565414785092) (lf 122610245099727) (lf 122610245099727)) (lf 3457357)) (node (node (lf 1008911880453030032) (lf 9150566939844758159404) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98531217785703672605851654) (lf 9150612004428334268512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 87970862596116) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 963853892201398296))) (node (node (node (lf 1368199) (lf 112159246762060) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1026930672914726970) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 1103490770423824406) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 891820491110137924) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879587985) (lf 774702705905336344) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 963875880487796800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1130512369530224682) (lf 118211661586583) (lf 118211661586583)) (lf 3244315)) (node (node (lf 828746454143238280) (lf 810742498040643628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9445602264933327044768) (lf 9150621000632472748108) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 1130534361910591562) (lf 141302345375905) (lf 141302345375905)) (lf 3473755)) (node (node (lf 8338730055520019054755) (lf 981883680853540916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 1103458883646619656) (lf 44535120453701) (lf 44535120453701)) (node (lf 827469) (lf 12751912982) (lf 827469) (lf 827469)) (lf 1008900883591462956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965107228724) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 7822338320538517733428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362699792520) (lf 16442785800) (lf 114362699792520) (lf 114362699792520)) (node (lf 140753461969072) (lf 828755800930730020) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1155085) (lf 1008926172358901850) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1117010363385823290) (lf 11879702695) (lf 11879702695)) (node (lf 14027432137) (lf 1130534358689366042) (lf 14027432137) (lf 14027432137)) (node (lf 210015244697694) (lf 130856782774366) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 46732801122323) (lf 8412580072309605793816) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989974287171734) (lf 8486457146985404858440) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9224371956933029609626) (lf 138001998348358) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375413)) (node (node (lf 846764701211852940) (lf 7527172396562072010796) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 55531042086981) (lf 1117009264277127252) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 12349145096) (lf 1876069) (lf 1876069)) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 105562176831552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589989) (lf 9150548929844295155764) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 1103490769752735756) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 108862791794726) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 123154363039840) (lf 1187979) (lf 1187979)) (node (lf 1369129474381430800) (lf 136347495776314) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14295916739) (lf 1103478676735262756) (lf 14295916739) (lf 14295916739)) (lf 3449251)) (node (node (lf 14295670933) (lf 8486457120597125791768) (lf 14295670933) (lf 14295670933)) (node (lf 172627285393450) (lf 1008916276150272072) (lf 172627285393450) (lf 172627285393450)) (node (lf 69825498701915) (lf 2007230) (lf 69825498701915) (lf 69825498701915)) (lf 3342661)) (node (node (lf 53330676293657) (lf 8486457131592242069548) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 8412724223781565628506) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 828752500785184780) (lf 61029942616135) (lf 61029942616135)) (lf 3408255))) (node (node (node (lf 11074117765) (lf 109960491778120) (lf 11074117765) (lf 11074117765)) (node (lf 58827831861283) (lf 1035926878798266420) (lf 58827831861283) (lf 58827831861283)) (node (lf 990904631520952460) (lf 1103489670777962516) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 1556664) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 126452897923174) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 918839884214009920) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 1103496269055787046) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3293455)) (node (node (lf 18143619751945) (lf 1026904286380720152) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691421881) (lf 8265123241897275113548) (lf 106115691421881) (lf 106115691421881)) (node (lf 122610177982670) (lf 1103496271203270726) (lf 122610177982670) (lf 122610177982670)) (lf 3342673)) (node (node (lf 3422855203) (lf 9150593961442522431532) (lf 3422855203) (lf 3422855203)) (node (lf 127007083520195) (lf 1117015860944126048) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 108861583835156) (lf 66527500755045) (lf 66527500755045)) (lf 1026904284635267083))) (node (node (node (lf 79791760533807327459983364) (lf 1008922873824018516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703013) (lf 109959619084346) (lf 3288703013) (lf 3288703013)) (node (lf 13893198023) (lf 16845553686) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410315284664) (lf 108864402686022) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1204243) (lf 7527082313574408159256) (lf 1204243) (lf 1204243)) (node (lf 12416606359) (lf 8486511185782886891584) (lf 12416606359) (lf 12416606359)) (node (lf 1108007568553951382) (lf 16845717546) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178785)) (node (node (lf 50029859659795) (lf 954857684640153644) (lf 50029859659795) (lf 50029859659795)) (node (lf 5033730115) (lf 1117004866230616140) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005126304) (lf 1103512764549021776) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3318163)) (node (node (lf 55528894341157) (lf 7379562419573154644020) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 1103472077786349576) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324327) (lf 8191246163922941165590) (lf 69826438324327) (lf 69826438324327)) (lf 1035922479140667403)))) (node (node (node (node (lf 1335429) (lf 123154631229498) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 918833287144243252) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 137997836943368) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 12349374500) (lf 974899) (lf 974899))) (node (node (lf 11611021453) (lf 119856096428122) (lf 11611021453) (lf 11611021453)) (node (lf 12819226795) (lf 119855223881786) (lf 12819226795) (lf 12819226795)) (node (lf 15101206729) (lf 134702523744288) (lf 15101206729) (lf 15101206729)) (lf 2105569)) (node (node (lf 10182836929063844724740) (lf 8043681219631762702360) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 8265105225299742343240) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 138002669437008) (lf 14832853205) (lf 14832853205)) (lf 3359035)) (node (node (lf 990895282450497676) (lf 900814491930394668) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 117111747289283) (lf 8486511197877514797142) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047258181) (lf 12751798280) (lf 7047258181) (lf 7047258181)) (lf 3375481))) (node (node (node (lf 2483101701) (lf 918844284475113544) (lf 2483101701) (lf 2483101701)) (node (lf 828759099600830600) (lf 981883681927544884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 16442818572) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 96768432144426) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 125353654567012) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 7896107289032050409536) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 16443015204) (lf 14430134419) (lf 14430134419)) (lf 3211529)) (node (node (lf 84023517438318590189256710) (lf 8412679151501408124952) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559221) (lf 1026930674659786824) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701855) (lf 16845881448) (lf 69825498701855) (lf 69825498701855)) (lf 3260743)) (node (node (lf 10625756967207516225552) (lf 8043744281021662281772) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670170696942895236) (lf 9150612001129799385178) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65427854647335) (lf 828759097855049740) (lf 65427854647335) (lf 65427854647335)) (lf 83571943604235))) (node (node (node (lf 13221798021) (lf 1026932871938015239) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 963875879145439290) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 137998642249748) (lf 5436465223) (lf 5436465223)) (node (lf 16712130775) (lf 108864000032838) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436219409) (lf 8456585227) (lf 5436219409) (lf 5436219409)) (node (lf 1482931) (lf 8412670166292385923136) (lf 1482931) (lf 1482931)) (node (lf 1098999269653250196) (lf 1130525563401519142) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3211543)) (node (node (lf 84122774184073) (lf 83571340296216) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557171361) (lf 8412724216084984234060) (lf 106115557171361) (lf 106115557171361)) (node (lf 193520556818464) (lf 134703462809670) (lf 193520556818464) (lf 193520556818464)) (lf 3490133)) (node (node (lf 11476967587) (lf 9150611975841031946284) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 1035953267077333092) (lf 127008023044291) (lf 127008023044291)) (node (lf 1621353597059760200) (lf 9932963860) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 94567328596012))) (node (node (node (lf 10268844169) (lf 1035944469373550603) (lf 10268844169) (lf 10268844169)) (node (lf 792728653582860428) (lf 1026932871938015290) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 1130494776270176282) (lf 16040714439) (lf 16040714439)) (node (lf 2105595) (lf 114362363281476) (lf 2105595) (lf 2105595))) (node (node (lf 10134659219) (lf 8412526029114077249560) (lf 10134659219) (lf 10134659219)) (node (lf 16577405095) (lf 1026926275271098432) (lf 16577405095) (lf 16577405095)) (node (lf 1794139) (lf 1130534359763107882) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 14698111123) (lf 1035922479140782124) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 9150548947436481200212) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 16846274670) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 15369281699) (lf 8265006135112823734324) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 1130496974085505032) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503516619794991923246) (lf 12349292570) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116987274916986924)))) (node (node (node (node (lf 1335431) (lf 7114014727) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 8412670159695316156468) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 1103472078054785036) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 11006705700) (lf 2023669) (lf 2023669))) (node (node (lf 13758734477) (lf 1026943867054456839) (lf 13758734477) (lf 13758734477)) (node (lf 16040583343) (lf 1117015860944044090) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1130514567882424352) (lf 1728595) (lf 1728595)) (lf 3187075)) (node (node (lf 14295408787) (lf 9150485864056349065240) (lf 14295408787) (lf 14295408787)) (node (lf 1515673) (lf 9150548940839411433544) (lf 1515673) (lf 1515673)) (node (lf 15101305037) (lf 16443179112) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 6375612447) (lf 8265060173910305767468) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 1026938369899003990) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134550210374361710628) (lf 108860778528776) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3473785))) (node (node (node (lf 4630618117) (lf 1026930672914726919) (lf 4630618117) (lf 4630618117)) (node (lf 101166882275464) (lf 1008905279691817012) (lf 101166882275464) (lf 101166882275464)) (node (lf 121510062301387) (lf 1103464382010146836) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040053) (lf 909820590197129258) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 1117018061242564708) (lf 1695919) (lf 1695919)) (node (lf 1450157) (lf 8486403099391829803072) (lf 1450157) (lf 1450157)) (node (lf 1744981) (lf 1130496976098770982) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 118207768879251) (lf 8265123213309972791320) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548469) (lf 109959619362888) (lf 1548469) (lf 1548469)) (node (lf 105784551419033653416149022) (lf 1130514570298343492) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195211)) (node (node (lf 12953329809) (lf 963864886713696300) (lf 12953329809) (lf 12953329809)) (node (lf 56630151028807) (lf 119855224012890) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941383) (lf 108861046964236) (lf 135805726941383) (lf 135805726941383)) (lf 83571943882776))) (node (node (node (lf 319495) (lf 112159515033676) (lf 319495) (lf 319495)) (node (lf 94569476931722) (lf 105560230330426) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 1130500273559961622) (lf 7449731147) (lf 7449731147)) (node (lf 2023639) (lf 14899675230) (lf 2023639) (lf 2023639))) (node (node (lf 14026940557) (lf 7084324427007554584600) (lf 14026940557) (lf 14026940557)) (node (lf 169328347856932) (lf 954868682575216704) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104422856248672326) (lf 1130500274902138922) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326231)) (node (node (lf 101715631349897) (lf 7822230229749414133804) (lf 101715631349897) (lf 101715631349897)) (node (lf 7121298999747529801888) (lf 8486529206778466173004) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490641) (lf 1130517869235929162) (lf 141302345490641) (lf 141302345490641)) (lf 3490135)) (node (node (lf 12013854883) (lf 1035922480751755308) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 1117019159479009382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13355938164155175485482) (lf 891813891356016662) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 954857684640038919))) (node (node (node (lf 106507) (lf 981902375571374166) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 981901273039798330) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 138001461231642) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105565) (lf 114362497499206) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 810731504266543128) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 105561572851776) (lf 12819161239) (lf 12819161239)) (node (lf 1558297154224209946) (lf 1130517867491098672) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309863)) (node (node (lf 12684894363) (lf 7822284272944942678060) (lf 12684894363) (lf 12684894363)) (node (lf 15235342531) (lf 8486529211176512684116) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 81372987424776) (lf 6913024035) (lf 6913024035)) (lf 3457383)) (node (node (lf 15369347237) (lf 864790092957876276) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 138001461084168) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407076245678) (lf 96767761055776) (lf 131407076245678) (lf 131407076245678)) (lf 963869285364187188))))) (node (node (node (node (node (lf 286731) (lf 98965107064884) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 900818888634728500) (lf 125905692565637) (lf 125905692565637)) (node (lf 936859236700815496) (lf 1130514566271811592) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17181819088) (lf 111061412429856) (lf 17181819088) (lf 17181819088))) (node (node (lf 1269899) (lf 117657073172566) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1026938369496236090) (lf 7449468971) (lf 7449468971)) (node (lf 14027448525) (lf 16845586458) (lf 14027448525) (lf 14027448525)) (node (lf 1153058959936684220) (lf 13556842570) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 7748434236364146507923) (lf 83569997725720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287270054) (lf 7896161336625625464904) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 120410684874907) (lf 16845881528) (lf 120410684874907) (lf 120410684874907)) (lf 3211569)) (node (node (lf 12684894349) (lf 8486367059599694495788) (lf 12684894349) (lf 12684894349)) (node (lf 46734412161093) (lf 1035944470984310868) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 91268592222216) (lf 15504007363) (lf 15504007363)) (lf 3309935))) (node (node (node (lf 1335443) (lf 963875882433953856) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 8412679166894570913844) (lf 12416589991) (lf 12416589991)) (node (lf 981897982156300426) (lf 1130500272888872972) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056439) (lf 1071957877524906022) (lf 2056439) (lf 2056439))) (node (node (lf 647199) (lf 1035951068658057312) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 125352782102586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151123) (lf 1130534359092019232) (lf 5839151123) (lf 5839151123)) (lf 3260675)) (node (node (lf 117108257235077) (lf 7896161310237346398232) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526425) (lf 8486511190180933402696) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 138001998397510) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 35736342749209) (lf 918828890439909420) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377247941) (lf 1117010363385987158) (lf 125908377247941) (lf 125908377247941)) (node (lf 134155788124324) (lf 130851011411976) (lf 134155788124324) (lf 134155788124324)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 1035937872303685643) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 1026919679543509044) (lf 58827831877675) (lf 58827831877675)) (node (lf 990906280989769924) (lf 134702523645972) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523817079) (lf 12752126000) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 126450951569419) (lf 3288473613) (lf 3288473613)) (node (lf 1581233) (lf 8265060184905422045248) (lf 1581233) (lf 1581233)) (node (lf 186922681532436) (lf 1130512369261789222) (lf 186922681532436) (lf 186922681532436)) (lf 3211535)) (node (node (lf 18143619768341) (lf 8486529178191163850776) (lf 18143619768341) (lf 18143619768341)) (node (lf 21475369008) (lf 954875279644983372) (lf 21475369008) (lf 21475369008)) (node (lf 123160269373654) (lf 134703328591940) (lf 123160269373654) (lf 123160269373654)) (lf 3178833)) (node (node (lf 1335331) (lf 981879285223211052) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1026943868799320160) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108012517094375590) (lf 90169885884436) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1008889888475185176))) (node (node (node (lf 1630343) (lf 112158642372619) (lf 1630343) (lf 1630343)) (node (lf 3288703019) (lf 1035937872303685690) (lf 3288703019) (lf 3288703019)) (node (lf 14027448519) (lf 1130514567211335702) (lf 14027448519) (lf 14027448519)) (node (lf 25233924200) (lf 13154893892) (lf 25233924200) (lf 25233924200))) (node (node (lf 14027071633) (lf 9150359763266782461976) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 8412697187890150195264) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1130514568553513002) (lf 122609976533143) (lf 122609976533143)) (lf 3277083)) (node (node (lf 828750302635278472) (lf 9150395803058917769260) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9445602263833815416992) (lf 1035940072937799756) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214564942032) (lf 16443375696) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490139)) (node (node (lf 1351717) (lf 1008905279020417076) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1130485978969063432) (lf 57729259987013) (lf 57729259987013)) (node (lf 827437) (lf 999903580947988502) (lf 827437) (lf 827437)) (lf 1026915279751708679)))) (node (node (node (node (lf 1106053) (lf 117656804573242) (lf 1106053) (lf 1106053)) (node (lf 1324114368157466630) (lf 8043699249423435006004) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114362699776136) (lf 16845438984) (lf 114362699776136) (lf 114362699776136)) (node (lf 17181573296) (lf 93469494558756) (lf 17181573296) (lf 17181573296))) (node (node (lf 9887652990688889487364) (lf 1008926172627337306) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 117656200593466) (lf 12819243183) (lf 12819243183)) (node (lf 15101206733) (lf 1130494776672829472) (lf 15101206733) (lf 15101206733)) (node (lf 2105593) (lf 15972810856) (lf 2105593) (lf 2105593))) (node (node (lf 29138736029701) (lf 8486367048604578218008) (lf 29138736029701) (lf 29138736029701)) (node (lf 1107989973884518550) (lf 954873079279550536) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9224362949183415074970) (lf 134703731900490) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391797)) (node (node (lf 990879889287708812) (lf 8412616112101741101100) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 97926681079912863791333380) (lf 8412697199984778100822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258211) (lf 999900281473581064) (lf 7047258211) (lf 7047258211)) (lf 3424627))) (node (node (node (lf 1089541) (lf 1116998269764829248) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 963869284760207412) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 1130512367516958732) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056419) (lf 122056931524646) (lf 2056419) (lf 2056419))) (node (node (lf 1187975) (lf 123154631475296) (lf 1187975) (lf 1187975)) (node (lf 1369129474381414416) (lf 8456585274) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295916691) (lf 134702523777060) (lf 14295916691) (lf 14295916691)) (lf 3514795)) (node (node (lf 7822230218758660702340) (lf 954846691000483864) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 172627285393434) (lf 8486529204579442917448) (lf 172627285393434) (lf 172627285393434)) (node (lf 53332690034719) (lf 2056382) (lf 53332690034719) (lf 53332690034719)) (lf 3162439)) (node (node (lf 53330676293649) (lf 954857686116761644) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172896167502018) (lf 9150593986731289870426) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616103) (lf 90169349013516) (lf 61029942616103) (lf 61029942616103)) (lf 3441023))) (node (node (node (lf 13221601413) (lf 1117002667811340360) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1116991671688314932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989720716) (lf 1130517865612050452) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800663) (lf 12752191592) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957257) (lf 126452293746699) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 9150503900445091135552) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653364884) (lf 1130517866820010022) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3178773)) (node (node (lf 10330320810210796666888) (lf 9150620972045170425880) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106115691389105) (lf 8412697194487219961932) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 6644080675) (lf 1008900882987483180) (lf 6644080675) (lf 6644080675)) (node (lf 118211393167559) (lf 123153758896224) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498697) (lf 111060607123476) (lf 57731273498697) (lf 57731273498697)) (lf 1035911486239457304))) (node (node (node (lf 9740205138888510980100) (lf 1008922871206674443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 954875276826345530) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 1130525562327777302) (lf 14966972619) (lf 14966972619)) (node (lf 136905708437688) (lf 13960200272) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1543675923) (lf 7822230218754297856024) (lf 1543675923) (lf 1543675923)) (node (lf 12819308711) (lf 1008911876761583680) (lf 12819308711) (lf 12819308711)) (node (lf 1108003719927611542) (lf 1130525563669954602) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244321)) (node (node (lf 50031738740763) (lf 963864884029112364) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 8043744303011894837332) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564843680) (lf 1130534362313244752) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3375457)) (node (node (lf 10773348923200854310916) (lf 7527136372163099492404) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 1103473177297993736) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324303) (lf 891795196571336726) (lf 69826438324303) (lf 69826438324303)) (lf 1035922481624170540)))) (node (node (node (node (lf 1597573) (lf 125351036928011) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 9150503893848021368884) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 1103512759717183496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 101166076461092) (lf 811059) (lf 811059))) (node (node (lf 13758505101) (lf 1117012563684425818) (lf 13758505101) (lf 13758505101)) (node (lf 16040452267) (lf 1026943867054456890) (lf 16040452267) (lf 16040452267)) (node (lf 14027399313) (lf 138001058627616) (lf 14027399313) (lf 14027399313)) (lf 2105537)) (node (node (lf 10268876947) (lf 8265042148516679974936) (lf 10268876947) (lf 10268876947)) (node (lf 16711622837) (lf 8412679177889687191624) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 2007224) (lf 14832853197) (lf 14832853197)) (lf 3391803)) (node (node (lf 990895282853150860) (lf 7822338316140471222316) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 125907840311491) (lf 1008923971389489238) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047258149) (lf 999903580008464392) (lf 7047258149) (lf 7047258149)) (lf 3408249))) (node (node (node (lf 4630585349) (lf 954873081225707592) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275492) (lf 981883683269722164) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436448837) (lf 16845471756) (lf 5436448837) (lf 5436448837)) (node (lf 1859763) (lf 12349423658) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 1117018059967332359) (lf 1695883) (lf 1695883)) (node (lf 1450159) (lf 8043681241621995257920) (lf 1450159) (lf 1450159)) (node (lf 14698569923) (lf 1130525563267301412) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 10256777027746147745798) (lf 963853890255241240) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953559213) (lf 1035937872572366920) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451415) (lf 138004682752110) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 10805780625) (lf 8412679162496524402732) (lf 10805780625) (lf 10805780625)) (node (lf 8412670172896167501956) (lf 1026940570264436826) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798918) (lf 96766418878476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 117656804573195))) (node (node (node (lf 1105927) (lf 1026932871938015243) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 1008911876090232890) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1130488178931875862) (lf 6376005711) (lf 6376005711)) (node (lf 2040055) (lf 1071965575314260038) (lf 2040055) (lf 2040055))) (node (node (lf 9731940489) (lf 136348502573176) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 8486457142587358347328) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 134701315325990) (lf 1761367) (lf 1761367)) (lf 3227927)) (node (node (lf 88520954929289) (lf 810742494819418156) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288670369) (lf 1008918473831350348) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 138001997692998) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539285)) (node (node (lf 12013838499) (lf 1026915281496997932) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 1117018059967381604) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960523) (lf 87970996813846) (lf 7449960523) (lf 7449960523)) (lf 900814492534374444))) (node (node (node (lf 13490069641) (lf 116557561544788) (lf 13490069641) (lf 13490069641)) (node (lf 846773498580123788) (lf 1035940071326974010) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040845519) (lf 1130496975293464602) (lf 16040845519) (lf 16040845519)) (node (lf 2056413) (lf 122058944790596) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 8486313005409049673752) (lf 10403094675) (lf 10403094675)) (node (lf 16577405079) (lf 9150611986836148224064) (lf 16577405079) (lf 16577405079)) (node (lf 52232909840411) (lf 138001058758704) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 119857170497674) (lf 94565114003500) (lf 119857170497674) (lf 119857170497674)) (node (lf 15235326147) (lf 8265123246295321624660) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 138003608305758) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 125905692565667) (lf 8412580087702768582708) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874249) (lf 1130500272620437512) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584176538181550126) (lf 12751945754) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 94566456066059)))) (node (node (node (node (lf 1597575) (lf 7114014731) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 8486457135990288580660) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 1130494775330652172) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056437) (lf 891813892429758502) (lf 2056437) (lf 2056437))) (node (node (lf 7527046280383705464964) (lf 1026943869403299936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 123153758814266) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 1130517866417356832) (lf 5839167571) (lf 5839167571)) (lf 3195139)) (node (node (lf 10268876933) (lf 900803496814116888) (lf 10268876933) (lf 10268876933)) (node (lf 2039993) (lf 963880279876485192) (lf 2039993) (lf 2039993)) (node (lf 1843421) (lf 16845832296) (lf 1843421) (lf 1843421)) (lf 3375425)) (node (node (lf 2080595991) (lf 8412634126500250615852) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 9150611998930776129622) (lf 112713432342661) (lf 112713432342661)) (node (lf 125909316706469) (lf 111059801817096) (lf 125909316706469) (lf 125909316706469)) (lf 3506553))) (node (node (node (lf 2483200005) (lf 1026930675263766600) (lf 2483200005) (lf 2483200005)) (node (lf 101166882259080) (lf 1008905281033994292) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082829) (lf 1130485979774369812) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 122057199960106) (lf 2007269) (lf 2007269))) (node (node (lf 927837190414745734) (lf 125352782102535) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 106114751766673) (lf 900825485704495168) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734814781461) (lf 1130500274633703462) (lf 46734814781461) (lf 46734814781461)) (lf 3178765)) (node (node (lf 14429659287) (lf 981868290106933272) (lf 14429659287) (lf 14429659287)) (node (lf 1548461) (lf 1117002667207360584) (lf 1548461) (lf 1548461)) (node (lf 123710025195735) (lf 1103496271069052996) (lf 123710025195735) (lf 123710025195735)) (lf 3260747)) (node (node (lf 15100813457) (lf 8265123224305089069100) (lf 15100813457) (lf 15100813457)) (node (lf 56630687899719) (lf 1117012562812010586) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 111060070252556) (lf 131407143297191) (lf 131407143297191)) (lf 900803497418096664))) (node (node (node (lf 581639) (lf 1117004866834595916) (lf 581639) (lf 581639)) (node (lf 95668988559498) (lf 963880277192015930) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989319) (lf 134702523662358) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 1507432) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 7527046284777389129752) (lf 10805715081) (lf 10805715081)) (node (lf 169328347856916) (lf 8043744292016778559552) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248672278) (lf 138001058709546) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3424537)) (node (node (lf 6789122479188201341064) (lf 8043591158634331406380) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9445602264933595545776) (lf 1026932872340865100) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025113761) (lf 16845979722) (lf 123710025113761) (lf 123710025113761)) (lf 3359067)) (node (node (lf 15235080355) (lf 1116987273641803820) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489772093574) (lf 126452293779558) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 876645) (lf 12349259798) (lf 876645) (lf 876645)) (lf 963864887317676076))) (node (node (node (lf 221195) (lf 1008923973335646294) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1008922871206674490) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1130511268944838682) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105533) (lf 122059079008326) (lf 2105533) (lf 2105533))) (node (node (lf 12013723795) (lf 918817891968040984) (lf 12013723795) (lf 12013723795)) (node (lf 16577454247) (lf 8412634141893413404744) (lf 16577454247) (lf 16577454247)) (node (lf 1558295504352788506) (lf 16443113520) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162411)) (node (node (lf 10403094669) (lf 7896071249239915102252) (lf 10403094669) (lf 10403094669)) (node (lf 14161633475) (lf 1026937270387376212) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 82472499068936) (lf 7181459523) (lf 7181459523)) (lf 3211625)) (node (node (lf 12148056197) (lf 7896107282434980642868) (lf 12148056197) (lf 12148056197)) (node (lf 110514274869385) (lf 1103489669972656136) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248936145) (lf 12349341728) (lf 17248936145) (lf 17248936145)) (lf 1008905281637974068))))))
set_option maxRecDepth 524288 in
private def p26256 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31c06a8ffb1ffe02dc238846b08ee302c6678c33190a35a46ae8d4f1e96010c04f836f09ee1bf4216876d0e82105a7ffc62f0c4e3ff62e385fc9ff7308c67480851ff311ac05f4ff784fe0a0465e4ff59f6e0a9c38487930df23fd47a58cc09feb3edc65e8ce5042216c46794ff388ee15227d1c2a11f023cd4799c21b1e653e0e02d8cef19ca3e8c0d18f82998f117c22d8cc69fe303dc79d4fef9fde0a743c14fef85423e027f6cc9d0336319a7edc2cf1fb53f567ea8c57033231627f5cc910332066c63b8f4918b53fa602e86cb0df602ac2f882129ecf09440558f670e013f9e3398ce71daa33927bec089052a097c0e38f7c9fcb02ac7c98f4a9fc71e4c37c4fe18f261ada7e8c05d1fa1331e6658ed5198d3f7e02d80ab1f2a04e27eec0ab0d8a1a7634e870505593f6e16e8ef1065d3f663d587148f070c641a146a58df21a943c185f497d703440668bea8d43074402e82510e021a8437b8f4a9faf3c6c3314fd58336067c6384fd384a23e6e3808f9b0555056602281589fa300cc0354fcf81a23e9a7e6c6330c4e3d6c1854bf5999616cc6a546e38f4a1b020aacfab19de13dc0d0808300ba3d2437180ab018203540668ce917ea10040aa46e38106017436386c90d421a9437186f9041a00240b94fcb880201ea7c9cf930df13f260e083669f8f01747da4fab88e63eaa7e2c6c50f461afa7e1c04f013d3f06063826b0555055603186790cee3f0403d815702aa06427e0c6790cee010c02281949ea711947a946ab88ba11846a540058dea1bf434e86ab0d661cdc0024fbf8d4a3ef636480aa9f7702ac36286c90d3a1a943598733000b00140374fb98f261cca7dbc05d00be331a7dac1d104193d4e04286731ea53ece1b784db07913eae3398faa9f630c6411b4faf804e097a7d6c17b19253eae273854c9e93021c7a44fa98cea18327d3c0ab0d8a1a7438282aa9f4b3b546a94fa381da03cc79d8c769f4301ac00081329f3f023c1538f9d8d823e6e3d287069f33022c23280be9f233e440554f978f261b5a7cac6d71f271e4c3644f918d963b2c0994f8f9f1a32240d18c569f1b067c0d08c6e800b00141e24f8b80fe020463b4c0b81aa03346054f898f461b4a7c3c05b006a032c0a58f8580d602ac7a3cf470d653e0e26d81388dcf1e143734f818cea18227a0c6790cea03647a04f7f868a3dda7bec28100ba02ac36486a51ef71be41054f579eae1bd27bcc19f02653dde1538ecf04153dd63d186f49ee71e943714f718cf209dc13d8089052a3db27b7c27b1edb075412f4f6b8f461cba7b4c45500be068405586c50d921a7435287470e6611fc29483c29ecf1e943634353851e0d4c1a1473f8dce1e1439f4f658d3a3d8e37681b29e8719e433a8f429ec30d0c05f834508a206c40558f470dd93d7e319862700c601941854f5d8d3a1acc0354f5b86a20d0a7acc13300d61b4c7abc7a30d653d5616383669e9b02247a64f53887e109a7a8c6ab0df93d3e37e80ab0d561b327a4c6731e913d3614a825a9e9707441054f4981fa05da7a3c7a30d893d16339845f08b6356c76a8d649e8702c40708f4186ce0d0a74ece9d0cc13cfe31786270436170a79ec479088d3cee3398f39810e05da750c6471d413cde318862707b60f7423984ec9e6b0a741a14f338cea0d0416386091e63183c23585fc9e5f19041cd852109993bc6778871483bb07740ef863a9e5b130c3aa86650d5f1abc3cf4f2b8c8e3ca678e86b18d621ea2793c2c71e4b1a5c3074f23827e0c2a790c097089d3c7e1c1844e9e3b191c3464ee99dd21c5278dc7970e1f1e9c3874f198f2e1992789c6431e251ab63cc86ad0e460d1a776ceed0aa51d663ac86b18d621e543324f178d3a1d1c2404f158ca20efc26e4f1385aa0b9a788c343017a152a787c68f1e1b195c7734f0b8d5e1dd42aa46938cae1a4a335c63d0d1e19aa784c63d0d1e19a2783c61905bd3c1632386649e07075c0164f018c8204242674eff8ea6130a77ec7750d5e1c941a44efb894213ea77cc1ad06913bde09181909deb190425485230246133a779c7a91de31eac3864eef8a461a1a776c4790c0d3bae32a86938d2618f4194866c8f1f1e3c30d47538f361d4a370c6af0dc11d7e3a787ab0ebd3ba63d587949dcf18f43344ee58f561d62388c79b0e210ae616582b9017d3b8e01380290b153a9631786211d493b8619c86869dbf0a4c12c4edd8aa63b6e3cc879b0ee5168631f85a09db3127c2604ed7802600a41d84ed5811611b41bc842a9da736841f58d9c9da30aac767c6f50f461c120acc06101be056403d4ecd8e6a3b2e3c286d89d9302dc05d802c83af075c0ec863a9d8f019c23683d89d8b022c608846f08553b0e303860f05223b0623b80be897703ec25d4ebf8a3a112a75ec6290c6a13b2338c6930ce119be329866e9d7714742274eb98c7a19c2278c72f0f461d1a275c4f10c5613aa75bc5650ac61a1a75ac55d0ab61a1a759cc0709ee3042758c6430402169a211c08b06e6108a757c46700ce0ff41b883da9d5b157c755c4690a913aa603080e3080601ea211c43b08ca108a753c525067e1a1a752c3391d471494343425783b6095a3bdc7a70ef53a863318e9f8d163a763ca8e9b8f561ea274cc64b0cc93a5e25684af00593a56332861505b93a4e2948e91894613e21fcc3bf07f1) (q (ReplayFast.packedGroup 6 0x22c2388427085610b41b48373089e023482b827d053a411c81b505789ee4144045867308e2109c33b842b06e6113c0318097017d414e031867320a611ac8248ce719c2022c213829d20ab124c05f505380c619dc3399051011611c4213904d085633841b9829d05e2113c05f80db1e81414669482f11a21413e06e827aa09b022414b825f005619cc238842aa09716a47a7504988d618bc313808905260a5c7fe504780fe3da606783ed1ed140de6988d2b185213dc81b4c2399de308c67484f71ea6339a822cc6f09ee319a821c6731a4e34c476a84f71a5141067f384f719dd34de67082871a6d40fe33a8606a07b02ac36287a30d6601ba81dc1490269405602c814b02693fbe1f78a95844e347a547c6310a4e189c1dc84f30ce62a5454784f709b6319a646c0d51fde32327ddc3ef1acb01647dd4d5b82964052355c6ab1ab611646b250398d8a02aa81bcf531a5140d67ae8ce0a06707447a750318ce6116c22f8d291daa349a817cd370512330a7d2cfa51ac10aae13082aa8d7716cc35d4f4f9e9e083234ec69d042140b62ed8ce08f4f17ac7c0478d8f4e1e3430d502b83aa09ea61fc14b187d3e860a580cb050200227c2c0591f093d7613f8cf89eb3154426d8a84998f01647ae45bf8b7e17f237ec673198d1aee1f483c48013016435d876d0dfa082c00480031eb11aee02c86bb0db63e827a2c4631e893e4e7c982109ebb3d743624f6d81123db2814c2910bf909be0ea826ea04f075413b47398e3a1ce2812c08504e2096a7e2cfc50155408e36380aaa0430a44303501f81120a4a80ecf33069509be044826f04b9406e1778362a033052462450179fc21b0a80ac0f302654046251852909f5403e2948bc69fa70a3c1a14fa39e7603dc0cb4f7b8516097a7b8cf491fe2057a38bc7a70e2d30fe02c80cb033606c40998f970ddd306633c86771e7603dc0cb808d1e92306461f814d18b13d1e1a98c789e671e64391429383b60a4c12f4ca381563d1c0364c6d98da328c0a58c0e9e5b0f4c2794d0789423cb2357c6af0ea933de76d855498e7191c3314c618f5a1d863d387608f331e6c3cc4bfd8d9a02aa5cbcc7d1e92318a52ecc610ea33d2463d46d18eba1ddc3d846b78f4e1d42350c14705bd090e16782de81ab090c35b80d50da23d246318a5d1932066c02d8cf90d4219e433b867302ee009c00d802901ee065c6398ce117fa2e5c69b8cf708a211742158d2899ef09fc0408fce972f326463186770c4e19d43188cb108d611dc23a8d2b1a6215b469384f30aa2136c5cb4cb18cea02fc06e860e97fb33e4670827f010203443508673017a10ac6948bfd0536330c0e88fd297fb33e4670827f010203445fe8d3698e73d24631819b01a2016c339900f04be027405e827d052e109c69b8d2901062ff622e8fa694bb1a8467c867302ee05ec01380f71852312c03e80c70072023c36086bf0f4a1e8c38386ff14ba097c13e82aa94bb30a403e8cf919c209fc12881d10396330c65882231a0d1b4606a8c7c8d4319e4044808504ee1fc206ad00306861adc12186d118f23e8c63a828100ba028c7b880851f02400c1a2861f1ebe3d0405f847108d6320c642808301aa1a841538c770e12097c3c981c71ef51e0e1a78c7a8d6f0b1c35b871fa0060d0a121c2430e3e400c7ff471f84861ade63e8d071e9218cc3138227061d090e121871f0f0633e468386b70632297240ecf1b05b91ade68382a5054609848078f49103e20746318ce12022098c1328cc3196230a40e8823102fe09545fe8c4b0e06401c0a487930d6e01aa3c1c24318fa1c7e1308f4d20061b4463b8c7b063a3d6c1788c73120e31c462b814b17d11b468018ff50f0633da121c6330c4e090c80186d10e3e3d247994fff858e0d0a38fc6d118f51c5632785310d191b46121861fa0061e0a121cfff0e2a1eac38f824319f2341c1168cb1068e187a121cc7d1e92318c130900f19c2090c7ff87150f561c341318265185205fc62580ef0da2404e16782dca023088c1138cb104c633e2807c08704ba009c79d500d9e961a7634e86f4a0170fd401b806e8c3f187c31785a306320c4c4fd81ed15e94026163835ea00b1c4c39487a10cc93ffe197833105a60b3c12186d18da240147ff8be918f631ce119823118f2098c639500598fa2ff47a48c63200a30a40bf817b189632640a38f4918c605ec64c819b02fe312c02d81330da61b643d187850d9e1bec8048f4b007e330c1128cb0a00b09a41328cb1045e33e2368c673200a31f40438f4918c6402c64c817702f603dc6148c4b01860524368500b9e92318c065814b0da3401c02c806b0d661ad43d187a50dea1b447a58cc3201230a413482651962088467c500982fe04546255007806200cc614817f189540168018fff06860c6463d4fffa00619e433b8ff11fea1e0c1a18fff011a065c1a98cf6a0070a74800c28f1f013ffe16386790cea3e04613829d02f63fee3c183669feb3d24319862705423e0414e87831e670d0c799830a9833052c0a48c4102f630623d4c7ab0f523c727f7cc770bb6320a7a1c0df1e853ace7598be89f9719cc7dbc6751d5a183a605c0f31fbd028e7a68fef1f460a847c0829d1ebe19e431986270cea0c2c1a1834506ce028c11e82370c1e037c0ab80471f95028e7a48f8b1fee3edc7fa80c10146) (ReplayFast.packedGroup 6 0x330c35d8d22836b093c0da80cb019a030c06790370bee084e37f8353193d06d60b68f8102da3d1403f81a1082a35d4143805901561b243c986f90e661b143d187470ce6093c76a86ff042613c403f81a1050e016405581b50d8d13c63398ed509e2349c1a18255869e3432109c2131a9d06d636287a30dda095469381b506a6154464d46c799861b1c1a142558d9a1db43c3828704a91bfe04586730dfd084e1438059199e07442d98212836b349c1a18353068a06d464d470188ca32c237fc46501d21a767b4842a89e301641f6808b0ce614dc29683c308fe0da42168428882b05b420a901f19c20a641a18f8105fa0d141a98c5b192203cc61f441582da35d4127808b1e8a068403f86730d3a105405e827d052a0a2c2159043198633e41b985b3019a2a3c69144158d3a05b46ba824f09e21054817828305120d0c65f86c7869e330220ac6730116097c0158429085a10ac232825b04c23b547a281a100fe016433a80ab0d8a1e8c35f84148d3b19cc1278ed502da3d140d0807f00b233d465e8ce105121b1c2788fbf0d391b1e0b68cf5197a0a24820824f011619cc05e8427085610b41b48373208e332a34ec6d71f06316c1788cde8bef309c7a98cfc89e3022c06080cd0186033c611825f003a02fc2328cfd204a30ca20ac60d204a10540188092882b30cc60f8c2f07da16cc6b242558b6617da127c4f71abd05c606580cd20a632720b6c07f00b219cc0b886ff02da022c76a8471084e41342158d53085a33bc1b483731a8a00dc1f482551ad23d4c61c80c3059609f4148829b1a06335413281d1049e01bc7f087028597022c23886731e8109567e28455019e17f42d4848109e21b1a0b6c6ff1f8a05b423586ff1ac205c403f80690c06340c1248d7719de09547c68d3105e20bf411e425584fe03342fe85a900b2094c6a985bf19aa07447da8f4f0df210543c9870304a9094e06684591f7505b637f8fc50dfe35a4067805902da094c67782cb014a3e340cc8d31194a0d0c1a982fd068a340c8068cd4859717f42d486ff1ac2114c067807f00b234c4165869d1aa616fc66a828520651a76229805906de1a72363c0590d3b0fb41e242538cea022412d825f003a02fc161860e82db1bfc6b08d69016e02cc23a8d5306de0fb4698816d19de094c34e8f8c84a70d0c1f686ff1ac2033c0b8807f00b2094c13f8d030d370d3c68d425388a6094a165cd6108a6033c03f80590e661cd43c987850d921b64055827f050a340c66a835305fa32946ad904482db0d0c6b480cf00fe0164149825f19aa071c0ea8cb7006a01bc35987a30d3600340b682ca84a702ac36286c70f461e943a38701090210b4209842f0866094c6a28c3904c23f0a37fd03d0e1602f405a84f7034205c403f86730dfe3b54213843b091e12345368ce31a760fd46ab4ce387de0fa46a44c27819a030c6134ccb89ee068403f805918463f9c67180c30062117c7f246ff852e0a6c148827d00b2339c67d8ccb019a07442fd8d6320a2352c7578d3d006e0fd403786b30f461bfc133824ea0a3033422f85b11f7540f6385829d04fa02f405a84f70ce6410c6948d2b084e10ac2168369208d3f961f4903c951f0fa46b2470b89ee068403f8059151e11ac2fe86030b5209246588d2919ce33ec1a180cd04fe0d1415687090e161e4c3b686f90d9a3ed40558ccb08be16fc6a54cb18ce63f92547c6770ce62a3c828808b196129b6536852d14c54146547817109ee19dc33a8d291aba0d0c8278353057215b464e85511029413e33a860e85730ae41a78f5e951f05c482784f7034201fc33b86270cea18c4228847508e2352c69490511aba13cc8228a8f019e03cc26d852d1fbe2a1413f856d20a70d4c67d504f89ee068403f86730cea414c827808b209a10ac670801f06860ae4307504f9a5235746738343019e115c044904ea0a701fc05b845108e234a46ae8ce70686033c827c29304b6332c7be82bb19f53f960458f418856007c68842498112097c00e8248996332c42134d118ce6022c82a8426849319e4044825b04be02fc0ea904e82e305c41248d111e823f1614e8d309e8331bc6988343068a30fc6528f5b1a3534460b7807f00b2344423c8f4104fa0a4414e8297206e33848188cf9018600c41328fc5011d3d06688846b0ce63d0404584270856124c7b4c01f017d3d06688846b0bfa16a430184f7049205c40b7807f208a34a467d8d63068603341a28c3f193a3f3480f85bf19ce352c13f845f1f75344603f86770ce634440458471084e10ac216836906e6113c0468f4104fa0a7481b8f6920853d06688808b0ce611c42138677196310ac1b9844f003e02fc06d8cb09a2313dc1248171208a34a414e8343068a30fc64e8f5b1a2109261248d310d3b0bc468d42cb9ad201fc22982cb19de0a147f242cb9ad2114c03f808904b63df415d8d028493016433984f70492410c14e834305fa0d14165846b20b617f476a86030b52332c67d80cd05021a72165c0630492410c14e834305e213dc33b867320a2022c2388427085602fc1b982cb1e82113a124c4f702e205bc03f80590ce60ee422f905320ae11e4235905b206e34a406180310116109c215842d06d2024436186c10f261e9435186c7001a0924055505b88d618bc313829d0bfa416617e85c6a0af13dc33b867320a2))) (q (q (ReplayFast.packedGroup 6 0x1640348673082a40c46618d311a4e15341b48ead09ce135c6318c6d01e6405436986d90f461e1435986fb00d63ed401b85a90e791056554815502d619e433b867308b2117c20a8d308dbb055439c86730dba3d14278cd7508c2117460584f11daa34a2605c6731f491cc618e83068dbb05543978ce10bef11442fb424999fa337414b824882ab1cbc0aa8f808d373b542e5429399d20a5414941558d361cbc14e904f08d617f410d869b053a1cbc605815504fe1b748278343068a17ac03f805908fe33540d08fdc8dbb302c0aa827f0d3616fe14e8343068a108602c900c82ab1a6c14e8c0b0e721cbc02c829308d60b2c60d8cf302aa16fc17e842119ca0fbc36e415598161cbc39c869b053a0a4c2358c1b0bfa16a41658ce70bd601fc0b580590c5e189c65e847f0b8e3fdc38081551f1d0a4e1a1834500b233a404482931e9a097c6678261038e0a047bb469b8e161ce4398807f0e5e1a6c80f9035053634ac23585fd14da16a46938fbb1a691cf67578d228d371a6c385c72f1f011a6e39c87310e5e01fc02c8c230d363d7405586c50f461acc60f8d27198607443858eaf1a46402c69a469b8e721cc4611873d0e5e1a6a398c19906d21cc2611cc230e5e3d7403f80590156330c36487930df201647da85b11a69308e1dc8c1f209233b260fc7391a55306e14a824898171cbc6804aa98e5e413a39cc72f15511b761dc8cef19ce316c1b78f8309b61b7439c83c2951f30e46ba48359fee0a1465f46ab9a5635d407486ff0d5602fa3d3cd2b08ce349a39ec46b08ea353a355c6ab1a511cce5368d268e630684698472f9a5e0a3c7ff4703851e0d0c1a78353192d1c067c980aa8d9b0a147a546ab8ce60224816889489e319cc0b586790cee1aac3808d4e884f1cc43d2873c84a7022c213424f81ca02fa0dac2c3017d05be61481b519c105b60b6816f0182032c06680c3019e0da46118c1b051e0d4c1a18085193e0d3c2348bf482df094c3d38d2f02de05b464d816b0cf219dc12784f1051e03a41a1834f1ebe02fc042819284a705bc339816d193615246ba82531a5e1b1e827847f9aea0a741a186730cf219d47568ffa84ab3d9436942538cee19d412786030ae105be0b78c9b04a609547c08c9b02da19cc2a484790cee19d423f8d2e84ab11e433a829b14da349c1a182550c1d094e23c816d1936094c6978f8109e319cc2a486770cea11fe1a98570878f02ac7ca813484a705b464d8aa908f219cc2a4854d0cee19d4381829100ce3b5436385fd0ae202141e983531852112c69a8d2908660fdc41a416f993605bc1e38f81077219cc0b6854d00fe189c33a8631053617f421085a90c1e3f2c16584f109de416c67c8f5d1a6a094c69443c782de0f1c7c043698ce60da220ac7011a510f1e1dc8c9b0c5e189c697829d1ff90da66958ead193105be1dc867302da326c2a4854d00fe0164313863102de2a3c1b4824f078e35d43558421050e13c4055847f082a34a2278c16b03323f5417e8c9888ff0dbc26b80590d921e4c3998fef0785108680f86730a9a189c3188ce1082b0bf427743c78c0613c21b4c16f051a19cc0b68c9b0a922a3c80f854f0a9a135c03f805908aa0fb41b48d75078e34a46738353050e327417e81991816319a1e3c059193605b4339854d09ae15242a783ed08aa32c21b4c4550bfa16a41e3416f8772326c0b6807f00b21c0c6ba84610842323c1b487330f261b24055819902de093c64e8c9904270a3c109424f8ce63ab41a98d2a82df0ee464d87031aea118403f8421191e01640b683690e661e4c36480ab02de066439787a30d7e05ac33c86770ce610441278c1f011a00c404884130d9a10521b4c47f06d20dbc6af8cb78ce6329e045842a991f09f41438289205e0d0c65e8ccf069e02240748bf59ebe02fa23fc4610ce6153426b8059079216cc66944218772326c3818d7508c219cc0b685490a9e153426b807f00b20fb465b842108fe16cc5fa8cc3050e0d4c0558199191d11fe02c8c9b02da19cc2a684d70a92153c1dc87031aea0fb423f4bf5877219cc5fa85b3011610ac65e802b1ef511fe23083c7994e0f1a210c461077219cc36286c90f461e4c3a3873308fe0f0c1e3842d06d210845fa4cb787da0ee464d87031aea1184339816d0a92153c2a684d700b232c61b783c3194f1cbc3d187470905326e0b6847708d240fa61cc283051232fa617c065051a02fa60dc67318663ab460d424f877219cc31786270e06172c6178ead193a329c64785db049d30be6ae8d6f0bb61052611c67319263ab467e4c1f8ce6307c7568c91036a306a60fcc33036a33a2381c62f0c4e1c0a20ac3b90c5e189c20a8cce955319d423c860e951f022c339842b06e6007c213828d0dfe02fc06d8eba94db0a6c2df4735891e183a385c05920951c0e1488ffc8e033d4c366cead03251b1e33b86730cea11cc2a480bf01d203942b846bb88d2153234dcced0bef19d414b82490c1d10562e5824f8b662aa20dac28b204905b60da8d3102da06d47c0828f0d360d0a0dac16d049e10540da44f19a560bbc68a4415882a0a347c04415882a1c047d444158cea1bfc30341b5849e06d420a80cd0186033c81b828f0bed10560b6824f036a022c33980bd08560dcc1b4827d1e8a068403f805901561b243c98733200205b46ba80592086) (ReplayFast.packedGroup 6 0x303a055c6cb015503060748467017d029e07480a588d202fa050c6730c4e18c436c406d80da036c050829906860d1417e80a701820d4c7ea80a508de1052060c0a7048a0282053c06d0bee3fd4050806d014e3e042fb8087053201941a186750cf20bbc1b381bd017e11dc17e80db18ba068c68140a78bee01b4050829905fa0d0c1a2901f06a6105405380a508ee35d2050c06d0ce6028404580c11e9205dc014842b017a11bc1a18fcd068a0292060c17101430284060816d1f01029e06d80a701aa3fac2ed8fec82db01b47a480c10bd60a741a18fcd068a1b1c052c673010e05dc0768f4901b6029461f81a31949029662c819d18dd028606080db0142029403680a700b231d463c816d01123d3414a825f04c20d0c0e38f7e82db029c06d80a1014a01b42e585bf18ed036e0b682130362036c122c6f51f01036e036816d042606c414c82fd06860d1480f808b0ce60d4c12281770d821054076847101b60a1c6ba424582da01b410984330361084e03680cb019e0da410986aa836305b40458673018209140bb8029085602f42288471151e06c2122c16d02e303040538c7518f20a042788f8082db01b405380d50ce60a4c80f829906860d1417e816d059605c41b4808702ee1aac07683530c06036c2ed8d7482db01b4149829905fa0bbc1a1901f0cf219d40b682b9010e09147c08367037a05bc82742458ce60ae4043817701da01b41a18345014e0354034835318323dc406d824b048a0b0446d42b980da0d0c05380d50b9631dc13f824b048a31e41a9860308fe0ae416087d488ff32146388c570cee189c33a863108ee11d464484f30ada3d64640416d80da0a4c14c82ef0686019402c86790ce619d423f808702ee3fc407686c106ce06f405f84510d8a02ac040808302d91b1603682ef00b21b243c986d70d8a406409946c580da0bbc0538a5c8d8319cc043817701da01b47f8829905fa0d0c1a2901f00ca01641a984151832036c059845101023d840558c410066331a23fc06d052610ce17780a718f50a4e03686330c4e0a4c1b48f490d563f4c1a7830a86d30334065806d014e3d1c638429380da19cc3198627052609f41a1834506d2021c7a481771f9a0c2c01380ed069e097c41a80da86d301b413e8343014e31d4140878318f10a4e0608f8106d211443398293010e05dc00d806d1fe2030414e86dc86d301b41499003036319cc043817701da009c7a4806d00b20d0c7e6825f068a306406d808101561b1436487a30f261bb436b81b102663162149c0c100da029c63c8c8318ea0a4c22d845d08a6322423f8c848527029c641808300da01640558f7d0d9231dc3c986f91e95030603680a70c66189c1478343069e1d44185406d814e0164339806d18fa2e5c0438f4902ee1aac013802901da03dc1b48d291daa10ac2148d27017a1144238846508de10b4060825f1a6e34c404081a3052602aa1b4c0a7172e31f4339808702ee03dc625814900da1aac80380d501060da4661901f19c240d42ed8d7508663e140d1819b1a623edc64c443388a2116439943698106029c5cb8c7d0ce6021c0bb80f71896052403686ab200e3f4435a87a50d821b4c0d1819b1a6232641b4817b185210cc04846d380da33e40538b9718fa19cc043817701ee312c0a486ab1fa21acc3d186d30d8a0a0404180ed00b202ac09a845108b6135c2a68d308527016436286c90f461e4c3a386d70dfa31a41498d688dfb0fb424046f580ca11c414d8d11209d13c63398ed5014e0164238904d196e00a41b98f3b18fe31e46408c7518ee00dc1f480cd00de1acc3d186f509e23ed237dc4950c1d1b7633a80bf0c1e19e433b80e701ba065a36cc4ef0a991aae06580cd1f5a309a2fbc0a7190d01b605380d500b219cc0368c7d172e35d40438177200e00a407b8c4b029217dc04082870bb634a476a842b1a4e1144232846f059634ac69883ed0346328a2fbc0c10516338220ac6790cee19cc20a45cb814e323206dcc5b187e3242036c0a70cf219dc33982910c060b2c63e8d2b010e05dc00d80f701b6029c5cb8c7d0ce6021c0bb80f718960524803805908a211c423b84751a5234c4693836f00d913c62d88c8a882b021c0bb801b01ee036e06d80be8597029c06580c3019e327c619817b19090a4e26d903b189d036e06d80e5032d01b61f684db00da0f0c124cf6b0d650306053867318fa338404380c082db029c3398c8319ce03067d78176815302ac78b86c4814f029c06080cb019a033c054816d184e324c67e80851f0205be14e846b1eb62fd20b6c0a9014e032c38140a9814e033467c816f02da029c06780a91a5619cc31786270492019414686ff1aea1aac69484670f4e176c69a85c10b5a2ee2124c16f02da029c06180cf015234ac0608673185235d40428f531a52176c449824908ce0552124ccc31aea19cc31786270b96349c2d98bb882df029c0668cf9014e030c0b74155856e02fa054c0a7019a02a43018d008153029c0678d2a814f1cbc7c080a702aa114439c872f0bd60a741a185fd068a092455482cb043602a423f829308421bf466a429399f6116c6814249853a17ac22882490bee0a4c1658ce708b611fc67740a782aa029c7a287390ce613c2053c15508a22aa40538a6d05360b2c69384591a51029e55486dd02aa029c05484510e72)) (q (ReplayFast.packedGroup 6 0x231c1db8875074e310237ec09d04f50ede61487ed0dfa04244238c7b119618f421c833f18fa22443398cd480bb01fc0418c4b00b90ebe1d78017076d1bf642c88470dfa21d4619833f087231ec465863d00fa33742208c3699bb211c37e887518660cfc21c8cdc90b3211c37e8875087230cc19f8ce1070e216463d88cb0c7a01f404e8c3699c3211c37e887518660cfc21c8c7b119618f46a18cd4986f30dc66a4cdd98f6232c31e80831abe3356347868699a7037404f4441809e1104667c3730761318e77386290b45312e63d88cb18c61d9625086f18ec61d4c26044398872147c45444399896020c03e87650de2333c448851710b211ec1c38438999f1d8c3a9867d18f6232c25084c118c70e0c1c588b30b4218a477346fd8dfa148446346fd998e224446784cf0952318c44286fd0c9e14dc3d8868c999714b42aa4cc78a2a12ac2674cc3893e330635b84c098f731ec3cb8717103532fe25584d2997b19742794cb18cba0c22652c697058e1822651c4a909a1327e2988554993b0e8426a4c9b8d2a12542b84c998c6a168c2d0805506ea0ec264bc51b192712a42674c91874e1692388c7190e22090a647c6950d0d32363b885529913197409f84ec990f0e842d04c858b0a00b2641c67f0c0d320629184cc89fb14b427e4c6380fe020c24e84ab18c531fe03c840e98fb01fc041805d09423bfc3b14c7b9e0a233a3a4c6971ea91b261c786c90e9131e634b868698e331c416f4c778256134a63ac5850b0600b2638c6150cc931be23c855298db130c26081090706065c22781a508f21562634c63f0d0d319e2478606836b0ad40da4c6389fe224262ec66518b73ccc1a44c59837e02fa62bc48f0acd313e09184ce989701fc04185230a32312a463c8590bc2231a625c89100ba21d2620c8b3187f177c4634c39867e30ce3f68c298bc6231a40dc07f01020cc440d4c27859e0cca611c2bb06bd307e28c868698371e64332473788d2126405f405d894213fa003c05d0e6e3ee47a88fbd000e03a260cc08501b202fa60ac5170a1d10d61b783ef078b0f14124c24900dd029607380a4807b031c21a803d012515be28f81968a8b151425885088ad315bc33e8568982318ec0eb802d0b060822607c4b10a2614fc28445bd830e1a1a2ddc5bb0b7a18ea605c58b0c75301e1be837b0c75300e19e82e497f714742234bf78ece0ec25fac46707b52fc6097852303252fa625484cc97cf3b0c2b34bb985aa0b925cbd01701212a3e35e86dd090529b630086868d4b1a947e34a5d885a0242302c6050d0d26d619f827891270a3c053483589523cba3eac29d1d811eae167832c8f4f148426747a588ce0f623d1c46709351e6e1b883b08d9700ac1d946b98d721b2c0d947938cfe183a3c8c2810b5e3b44074478f823607cc016478b8e3a3d8a3c4c37106d11e1e0eb82088d8f3d5c363478586e20f6a3c1c46706d11df61ce8ea50b411dde14e80be8eeb3f84035476d81ba111404f476b86e20ed23b3c37706ea18ea128c27f04c6072c7cd82508ebb1a3c75c475b8dfe154a3a3c0c7007609ac3a3475581ce126a3a8c6e3011d1b160a586c48e9b0c640e2430d8cba0c1a182c3050c5a0c323a3c07d1f3d1d1602e8f4e8e030174380474385123fa2210c2810841001602f80048e7b066c7c3473b88b63eca39cc0671e6d08360cd820c8183019c060473383363e82396c06d1d651cae3398ec480df0164037406b80b201aa105c05d0415024e03e809284a30204128417380fe05ca1e2c05f0789023e03e808e8833020c20c43c380be0f0a1e4c05f0791083e02e820e84230174108413980b604e209ac05b026904de02d81368267016c09944178106105a20dc0830835024603e809087c318f41f047298f361e3a393c79b0eb51b7e3cd86de8d471e4c351471d8f4640e238dc7290e4d1c4e394871a8e071ca438946ff8eee1dd237ec7770ecd1be63bb875c8deb1ddc3aa46f38f121df2378c7890e891bb63c4873a8d531eac35446dd8e3a1d3236cc71d0e591b5e3b687868da71db437946cd8f0a1daa365c7850de11a7e3d2869e8d931e94395461b8f22186a354c78b0c350036354800c8d4f1a9c00646a38d46003234fc69f00191b1e02e86cc8d8b03cc02d8f788d83022476f466f8c7a19ba338c63d0ce1027e042809e8b4718fc2d142e98c860ba2175c64305d5109604584248853022c214425f8112097a12cc08904b1096e044825a84af022412b425d81120972267c641099d142e339850a8a1b19cc286450f8ce6143a284c6730a110f6e03383da80f7018403d414380c6050a2d3c63f0b4d169631f85a489ab190426a44d18c821342266c6410999134e32084d285cf190c17342e58c860b92336c63d0cd91446339851087bb019c1ee43df80ce0f7a1ecc06707b1194e3298f088d570de4763466980da30422fbc06d180d172e0368c028b7f01b45fb44f180da2fc223fc06d17cd10ce0368be8885701b460a4415853a3fe20c7c0cd1fa106360c7868503190f8632a866886d3019c1f043658a92152c258850e86bb19f4342835e85970d9433f835c857314c44da42938e3a1d0a122c48d088d084e03e80c704d600ec047420d81de051c09941b1810e029a0bbc06d17f505c60248ea882db0a5c2fe40e980ba083206dc0890cf23dbc12d40d580da) (ReplayFast.packedGroup 6 0x1a1a7d0c06118193e7e0308d8a814302ec0338063014116fe030872f0b7d2e5e247815a9167007c00786410c7e0ed23efc3bb0fbd1ef63de83c9a00a090a0adcb9702b60f242dac3ed07de16d463c88a68b6b01942da8e3087930f240ad8f531156018445988a70ba23692459c0bb1a56152c7ab45b59ea622ac2da85b30cc21e5445988ac87932e5c0308f9f07923dc66cd83e71b490f260ad8f53115621b40308f9f1b462e5c1f18067003e003c1c183b107923b4c7b843c9885a018421d8d9f00ca01846c38da5079216c44534f9f82b63d4c4558b9707d20fbc4368f719ee2199a7cdc3ef07d239e27c6ce7307ea3a025cbc15b1ea622ac0338e81172e17444534f779cfa0fdc7404f718f2e1adc26345c98b923e3443948b187da3742439c0611af91dce357866082b7153c0ad806700c236740ad8f7707c63d4c05d80af00ca01846d08da31b0e3dc424d83e70b6210b46cd843b1b3e0f24464877311620e9c4394f7182b63dc27cac60304713e4e2c085a2916317442e988b09eff18d431484ee9e9f018411c473d81061cf2695c6591eb931e61f180bb015e0fa473c8e891d16126c216843b07923a1a5cbc0bb00ce39fc2a586591e9d056e7c78f871eee0f8c69580bb015e019c7c98f7f07ea2e5c6a88e731cfa381424d815b08873d2c0e2844318f12e5e06583f507c602ec057806700c637ac7398e7d0296126c21684451b7a00c45cb4f9387de02ec745854b0cba3d3a7c7c5c91f1b0fbc6ea44278e1e0b821e4c36f08b202ec2d4854b0a92135c27a8427079117260338dcc8b8b172431485c49f0f019c7c14f85830a1a1a7c1ce5307de397a6e1c14b1b853b7e32c8ede9efb191c3444f779efa0fdc7bb8f7f80ce3a027becf771ef701840338d9c9ef302742274f7787da0fac7b8c0611b493dbe67b8666884f109c20b4d2b8176018433985490cd10f1638782dc801734ac33340038016000c1e24f6b834a057a7b4c3391ddd3d9608884c69ec70cac3ae4f6180ce01846d385b31b393d3e05d806700c6152c7a785489ebf019403180611b0e376c0a58dfa9ebb019c0318f59895213ba7a9c31f1ea53d5e0308da29eab06b47044f539cba02ec03380630a96152432a8f4f896213ba7a5c0af1e930ce40e24f478d1a1d6e3ad87b09e8b0d1c7a0c71b0f65232e19f88ca9e6f20ec3df81ad10493c5e34385231e2b14941d84eff867a3a8a76fc06700ca3b462c085c68edf127c78a85531dca1dba763c1111151001e1408006800b00140744ec583923b0614480e89d7332040974eb38086035c03d4ea99d920f6a3a0c47507b5140e2818f38883310642fa86d70e812ff602d81a317f90a362598271870218ea0a9c1530285095e146827104ad151628b841d0a891a962d985db0d493a5662d86668adf0cfc0c9856f01ee3ce26d8c471070210926bacc591ab9070e0318061038605826b7c0630286008405f4d698c9219826b2c4a91ac3197431d478388161e0c2074d5f8cba13b267ec6130c2a33f26aec51f0ad9356e18a82e69aaf16042d04ccf8b46168402a8cce9aa719742744d4f805a3a5c08e84ce9a9714b427c4d49867e027413b4d4587260e940164d4380f208fa69ece391b7609947224d3b8fea178c46948af84d636c244dc08b010e1464286488f915e223c298889a915f14a429b88ae9a2314746884d3783860d9a30dc61b0dea130269ac525089534362f48d0c9a6308042d14d2b8f2e1c3c1214d29a00a0b7a693c5e10fe1348e0fe82749a2b1e5c38790129a23022c042848f089534362f1885c9a0712842614cf98116021c28a8cf89a0312840888cfd89860b7c381c7030ead2fc604280210022021c5f8818c99f70214044827699f312ac2874cf5810a022413c4ced866e33b2677c031086b116421a4ced810a022415d827699d3022c04384b10a1d339e32a866c8e531ca43d747ed866e1fb2672c04f013d07860f081e30c75338e19f8cd299c3020c22d871c8d3f11d41ef43c181e6067c02d90231f7a3f7c34f8fe3078203a266ec7210e461c3c3cc8e9499ab011c03d4c7d871639e23d4c7a90f2931ee2e88e8f1c6216cc7404c6180c631ea27dcc6109f531ee03384ea989701440974c418162071261fc7f10bc21f6a5cbcb9700d5297637180908b7b030c018855f14ba126a0c4c1890b791d4603587510d690f1e02d83c6987301540164c378caa1a447734c338b0e30a632d863a919f11cc1ef43b788da0eda173c2d5067a0b9a3b9c5530ee21dcc35b8799098e130c1f386130cc1232e292809d032d22ce74d86889153127c2614753893e1d4a448c531110b1c5443ac5550dfe1ec23a9c71509861d4c3d7481b8a3e15aa3f6c2bb06cd1da628d86868ec7146c26647138c8e341a280c4b10a1513f61ce85a080bb01744548c7b11961a443f68891119e01fc04183e1110a128c29b85010ed21c4c40d405d8fda224463d88cb119e01fc04184fd0ec61d4c02e8875094230fc459868f18f6232c7738629118f16841c184c080bb148c620805d0742216626686350b41211e2558f2e8fdb30e428c867318f6232c21cc63d19a9017663d88cb0d1e01721dbc37907b50176423805d0872148c43a405d98521fb419f884718f6232c31e83b710ea017444886730d0d0ede61487ed067e0edc63d88cb0c7a13343188686876f)))) (q (q (ReplayFast.packedGroup 6 0x63c26d81b310fe209c36a86e30122031c1a585590dfe1c921acc061181a03541f181d18b7a3dc2064c0610abe31846d184db03761f12003c061181a0354369818f000204241f180af028a051c6c180071b360f946d080c9038a15942b1855f09aa31846d184db10d20e1c08888531dfe1ff2064c35906aa070403ec0bb015e3a8c24d400780c200040a38d83028a303406a86d307c602bc00f800f000e07147a583591e2d001e1f182e3031e01840008109028a051c6c180071b4201f40308c0d01aa323a03ec45500ca01846c380b9003a061c0be833f1af6360412c807d007203246c4828503a20f02003c061181a03542118d9f08860b8c2af8eb718c2368c26d817d000e3602221c0bb015e110a397c0631bbd110e221849a8d8700e4077819b0e5a1b0c7cb81328da701847c38d8c8b7b02ec057800f088a126c671869505c61a1a0f7c6d303dd06ce0d184db0269063e7bd80671f0606cc7bd800100ce1d6472483e30eea22cc0d980011ef6063c03380610b960f8c05d80af001e1cbc7bb849b19c63ada0c7c7a902120f8c0338f771b7a108c0a480cd017602bc033806500ae38b473d8281031e1acc35a86e30b7a1edc73f4423803e003c21d8423198e0ec23dbc1a319c11ea603380631bd51dd67bd80671f191d663ac806702120f8c05d80af003e003c3ba8f771f1a126c1d883b30ac6133c31a822d0b451dd60338f770a4a01842e58605091e0c747a5472f8e5e3dda3acc0671aa11cee1fa8d38836706cc0338e04836706cc0f4455b8c961d6426e434d8336032c2ad41b38172019c03181b3033637746f1873b069a0d0a39dc1b30336018c033819d1bda31947bd800100c2172c75a806300ce0534065803307c602ec057849b085a37bc1fa8de900d6111435a8dab0dc61cb20d9c73b07c602ec05781b3093610b47bd8001029a032c019806700c6015c03586b30d6a3e24371872d041a36aa39dc0bb015e0f8c0d9849b1ef6019c397c4451f191bbe0328f4e83673dec000814d019600cc0d987750ddd06ce2a78f7b0002053406581b28e5b031404846bf98c2222235cc52319250b8e00f800f0a360b8a2e4c5a10c6a134a2b6c5270176019c0318061003e006c31886270ce611fc65b8f3b09e6136c396887c8ab7052c35c806a812709ac04943c78d2a15b2050c6af0ccd001e28684f710f90006000851f000d002635784c0800f001c00083e3017602bc292849a800f00041f18067003e003c2e484611ef639f41f98e7309963c52000c1e900c6001c00483ef1be60f8c050855b000e01b435f800907d20fbc1e387df0a4e31846ea8e4b0e5e000475b814b1c150f1e0328e308013019c0328e2d00ce018c6f5855b00ce3924050855b000e1afc036852700ce00240a58dcd1aa238143978eb680130a0400380cd0142068c004400188be015c0d184db0f6e0334140871d078e1acc000806a8d7f0f8c05d80af093610b4032806300ae1cec1f78f9b1c9638c46f9843b088a033414081a31d0e1afc6e0473b87c602ec057849b085a019c032806300ae39246f58e2d1f1a03340d182810876111473d8dbd0d7f338401886bf0121001e2ad80a10f520f8c05d80af0936019c032806300c2015c6c58d9d1afe361c22f81a31b4a0f9c2d88d9b087611146cf8d7b0e76031c00347a98142019c0308d9d00c635fc26d80651b0e303406a852710e61cbc6308da50b62220c2e285ff0d0d1cf67ad8d2e8e5f19fc0c2856a8ab701842ad8d7d0ab63e3a2e4c06710e622c46e6455b8142156c0f480670b923e0c33f852718c20f8c05d80af00ce0194031822d030a15ac24d86030b8a1cbc1f78e311be63a3c26d85b311051cbe033806500c63e3421d8e191c0a37ac7168e831cf6118c144873c8b93019c03086031b3a019403385c50a4e318403180611afe361c7b084db110515761f68e5a8ab7156c0f4446182b611822adc55b0cf61cbc302455b87c6019c2ad88b31f423e6c6a8455b8e5e1a1a0f4c46102b607a2230c06700c23b4c6d2415b87da0fbc74440a187c617240ad80a10aba0fb41f483ef08c21ea474483e307da0fa423087df07de1a5403680670d0e06147c1806500c608b470e8e0b1c6237cc01a80cb029601ac3598f750c063a3c2d98ec488c3118473b855b1ce91ea62e4815b014215743d4818507de01940318e0b0fd738c46f987331c951ea61f183e90fbe1a543d447df916635023d4c06d0d0d15762e4815b01421a543d4806700da0f8c73e8d5107e639cc230855c8f53056c05087a900ce0194031855f1ca637ac7168e050196052c74087df0e6639223efc067045a386401a806700ca38b403586b31eea180c74185af1d891ea60338e7e83d3019c7bb40a182b61724033806103d236740308f5701420f8c6068da107ca366c23086950ab91d163d48c728abb3e142b84461803e003c26582e38a3a0ec20f4c0611b1a056c2e48f57172e019c0308d9d1ee20184050855b0aba0f8c6068fa51af6007c00783b31b4a02842ad855d1f520b8c19f806500c2361c0338d9d0b62157c6c180c500fa018c6bf819b0fbe3e7c30185c51b4e08b43f58803051211846c281e90e891f7e03280611b0e019c6ce85b1018a01f40318d7f033602e400e82810fbe099412c8d888fbf015c3f58fa71dbe1f7a7d4c061181a1a1a7d2c00f19c6) (q (ReplayFast.packedGroup 6 0x4442614f8f8bca290a7c6c5e516d53e2e2f189d68b83187431085c09f0f14c43444f85877e1744332879d0de616da7c1c5e317153b7e56c8c858bc625f25bfc5a70b460eac64249ab93563b7c2f38b7e935726ac2ef89ae8f6f408430746f9a052183a37ac6ff0df21bd4327849f0a621eda7bdcbe30bc6278a7bcc65b06153dde2b981e70b453dc632a8f0892d325a42f18a509ec30b2405f4f3b9e7625947adc5e714853d3e0d2834a82ab0b240aa4f4b891a181a79dc5df0bc6258a78dc4790bd6181a1bfc5eb0c1909c61bf82709e2f17842f189a49e2b1a3c3034f079f261714110860a9dff178c2f0895a9dbf177c2f189aa96bf3b7c5af85e70bca268a5afc9d30bd22d7a778c9df0bd22da2774c4710c0d3b7e2f085df0bc6267a76dc9650bd228526b4c5cd1ad133f610d85c6898733f42614e2d857a38b2769ced3178617945ab4ed38bc2177c5aa4e5b9cb62f5a762c5e10bbe2d82760ce9d08493ad659f84249d4717b43454e9d88ca11c43064e9588ca1092509ca130bc2290a73dcf07098939de15e860e9cb717945b44e4b8bc22b22724c5e5142938c61bc846d084938b60fe82729077000441d4e1d9d2e133270cc3370e5937ce3e086649bdf3c6c3334dc18a4237026f6c119005937a66538487089d378e2aa8edb0cc12e3e2988b8e9bab14841d48c768e331c646e6c647183537061d384cc9b7b0004427482580022092425c001109532363b08c8c9b5704241214da782d6309a6cfc029002e04ba6c5c09d067e362663686669b0f3ce40ca4d858c8e356a6c0c1a5069135ee259802c9acb40743324d5b8222341a6a5c2bd04f534ae08487129a4f086c2e24ce1821205ac0ca4cb78702329a636c5250f2e1e7c35b86ff18d931e62478c658d2a181a3efc48f0d2a1f7a62bcef10f552fae28e869518ad2f866398ee90f552e5e1218f1b18e52dbe6538b3f87020dcc2d04b1b83c607542d148b3827e13aa458c6350c5213a2439cef30d1520de1ce8d56898719943cb870f0d6e130a40ec81d0ccd200e2ef8a468ff714b42988b6e8fbf0af430647c1884e1e5a3dbc4c109ba0f942a94443896a18ea0adc15b08851bc625086f11a951d5e3ab871b068d1ed65df8be1167e2eac1df85291cfd1ea625a814119791e3e5e6852d17751de62ef8aea8eeb18743434773857e09ea3accc271de2404a3a8c5790bda177239fc38b1db11cb615d827a8e5702e401647258262137a37dc77309811b6e00087fa8dab07f42d346d383fa168a362c001106d1b0e56a86c18bbe2b62358c5df16351a9630185c28cd32de42ef8b7a89873c1c261441988ba10622fbc27f0d4915be28f856e89c307fc3c741e9819607a2210c0cd0841024e32584e0807700ec04945cb9f363e322dfc6411ac915b634a86fa82df039c0b744f180721cb223fc5251ef100260798008841b1a5c3f6405b80b60832219c06d0e5503ce00e80b904be006c79d8f8b00c6018423f843301e6019c2e5801f0ce602ec65385f708b216fc03284f1050215b4334854d09ae067c6978fcd17d63f7a328c69119cd17fe2f48d26824304846ad45bd809a08222dac2330c15159616e861909810016066800380060012270c49f09c1141628d84ce8a071944325864f17c1118632e865b07b9056e0ad8ed2888736940adc15b1eed095601882548847041428143c18956142a1dec63b0ece0eee2c4802c86b3191c74e868886ab0dc43d2434d837631642a1814283b7076c360425581861d420f4c19f0296095436241d188de14142a441c38a3e0cfc647418f8b663b02000c063031e00040e183ef1be5070e03180611afd06ce29281968337105c39f8172826f148426941358c46187427940c98942130203ec07d0f3d02462508cc080af1ac43444009916616f2003c4a1001100060c78461031e0244000800700ae0fbc705854f00660d3202bc091031e001c00081490abe318402b87c509b6032202bc001021202440e1855f18c206940c7800707de1b4c06484db00ae3a5441340c9831e0fbc745405789b6015a048c001000e05240c786d30122032429384db18c2015c3e240c9831e02440648007000205241f686d30212018c0308f530fa205840d285570ef21c6c09a84611ea60f8c1f487df07de0fb403680bb015e019424d85250d0e38c463c85ff119216cc7474135834a0d541a4882e819322ac0648f528123063c04880c90b6a001a064c52709b6318443f409187c602ec05781e9093610b40c7800707d21f7c000814907de0fb403686670f3e1bfc7cd85bd1b821b0c2ac407d8dfe156202bc32b1111001e00080ef031e04241f1806300c2001c03e8d8302c2066c02b8455077a0eec22c8da10f9e1f1409a8d9f1a561b5421187c30dc6366c1c380410f821cb421f8d7a80af001c03080010212018c03e81611b06063c3da819b00c2303406a80ef07c6015c0488f9101a603146d081d11af5024603280611b0e0a041448d8b1b4e180c0f4407d831e11840038061181a0354369818f07c60324048869706aa01f2048c3e3017602bc000818f000e032424d842d00ca01846c380ef0da60d646bd80390366135c09b86d50db61b8c7a88091018e362c3018da71ec208b47628d84836701840c780af000e03241f180bb09360d646bd842d08f206940d9854b1b4506ce000803901de) (ReplayFast.packedGroup 6 0x1ce427750bf82860c2a85ec06300592cae2478cd2951b1c84391870f0f323c145468b2b202614c45164ab1853a17f21edc47307b525be298896e8fd7382c3f58da493c72ac44f150bb9c52391c6ca8e030e66379285ccec9005a126c05c8e9ea16f0f9c6ce474197ea1d0430550b58a3212e40ba90b12167405428750b18a324204285842502ea3b223dac5470f6942be6ef8d8d1c8238843998dfea13b183c84e8608a0ff091c83f4b05967617845824a5f80ae3c145128d1514bd42b632d90990c752a3654e8531151910662ed8418971b178c59e4b8ba15a2e2c5c684a1177d2e2e33387970bc61adc5c580c9177942b685685e317c542b633387970d6e13047c150ab861642a6080863aa14f02c41a14ab197c6091c55850a58cba110a851c5a30c6e0b924cac99513c5273608d802c937726ec29889cca1330b5c84c507980ca02e483c476d809e1db2850c2cf0c35427e05880b30bf942462589080937b273c4e38529137941de84885fd1d9204ec83b509181720a74848802ca13b11ac24d509b8cba0ec41b884e8a1330b64016509788d2126a74fc5fd0c15390e34a8c8f1c47182479a8d2e9c03191c74f4a25944a28026f0c54b08ee11a430540578c8e015a309c6130981363e29184ab0a1e05fc6634b919c46363c7218de10e663802499c53117211fee3fd8932a12b0d0c18350939fa634ba848c13b0609226645688990a52222a838c3ff1ca50e4e1c9863f00ce0da46a2865d096a0b6431d506f8a46353a647c51f191d1ed63da8bd09e4719747914a5395621d6452940078cce41bc0039070a11f027469a508d827e0c1212acd8d04aa36e2530cd530cba18e41834a5f94c214dc52f493396e214dc5bb4931926224f429b8932927f24fc294893a81f303e407d863aa117064c844c0b30389421e16c8306836f06dc05f50858a4a1132841cf390319420628c8508a0ff315c809507d838a0632409c8130a62203a83dcd1518e541e6031907786860c1283ac4b90a1541ce3248ba4a0e32074511506f903a28da82fc02120bd41b632c85c2a0d700043eb4f0d8d223c32834c37107b91a76238869ca0cf08f466a8236a0a3193c8285065892a1032831c23102c10c8e1918748a0c306942938d5c89230e34248505f802204bc803505d8c9e413c344505b81661532248c38b160912162488485017d283e2f28a0ea0af17944d349ed8ba627b2829c6590c760eee2c383ba848b0e6c12242178b12085a828ce9b0a6e1a32389c7131351413e36884de8153034c054504d8d6e3c6a825c319201141262468f26a0131a5c8044dcd8e2a37343d741f383e607fc01643cd8cb6086c2c383cd0b8d411e1e885c6a08b0c9c3a44eff8cba3bfa821c5e315e93cf64ea85e317ad323608488a893bf179c2ef89de8ecb14a46468f3d0ec91b3616484970c15131638184c48a7b02ac366853c89f7193c251853709f61a3234ec08b0d3941064b185e3148540fe7c58bd8a07b05ac0c8487590ea1a3281dc52317d140e6195866a857314b415c49318a5a14c44984adf8a5a2b7a806d00d0a1d19b6190866ca06f0e2c064503587362d5a77dc47104e2329a3b2c7651df540ce0d688e0a06314a42aa502f8c1e08bc204502d89da13bc2398548a05306440c99025809604ba74fce9f0cc93cf61c18f3ca0470efc7404f1b8ee21eb478d5021896618ea80ec1ad0aa93c6e32785311e3540660278194a02f35142d0501588de10927fac3871db1085e10b85c69dff0c747914edd8cb60f4c2e34edb835a0d2a741cedd0cc930a661485e90bc226ba614cb430bc6265a5e4ceff1db52476088891c81b306440ca80d9013d26564ca85d113b92e6600a802b0761272e0248238812302444e54b518c7e160461449cb96a217842f1899a8df73fd44e545f78406169a22ece591cc211742fb46158c32185437d49c5938a2eea595cb2b17a22f345cc8bc9077e17b4741501188d21074223500d88de152a805c84b0002178c3eb4d8580021efa590c49308952c2648b8b2d16122cac6c28b208bef39847298e211c8238dc2fb8e58991b40442948c8c944b289451b8529145d2896298852d144939be05681c517e115467018e6f0aa239c2803c087010a0652802c1c5032540060c8819501b207126f4cde908993ffe1b984249e2f191c69449e193c217842f189a693c327842f48b6a9de33c5c7784ffd8a621d6c7be4b578a462d5a7fdc65b043616042e14b51938617a45a84adf8a622b7a7a2cf450d153fde2c285811d513fd62f185e113393fc62e385c31fdf11d41ec4fed8a620d627f5c3a11aad13fe0b584fe9fd30e042d04def9bde0b825abc12309a9272e5ab85e9139526262f389889fcf16142d04b8f8a5a2e3a7f2c65b0b1218ea7f0c5370a5a2e627efc47b0aa5172609185c89e1706b47854fdd8a420e9c42c4fd58a6e2e4a7e8ccf70cc93f362c281f50b453f2e255851509991f0633281e70f813f1e2bc8f849f8b11947e1c4710c153efe0848cc6877b196c1de4fbb8a2a12ac7dcc05500a2134a356c6ad0cc518362f582a10c193d3e1508f4e9e4314947904fb79f5e2eca7dac1111be53ece28f85669e371a2478d85529f5f17945a84fad857a15b27d4c05507693e962f1895e9f4317b43268688938b178c4e24f9f8bc2283a5a7c5e1169d3e6e246847e9f23))) (q (q (ReplayFast.packedGroup 6 0xdd433f8b7686eb18fc001852303ea0dd4868900b16ee19d42098e97112e169c2d084d30c6e18a408e8c10912f18fc001852303ea0dd4868900b08260e648374413875a17da1bac3390d2e329406e860f0382122c558836283eb0b1c15b81f521be3e4a0fac25b06ea16140fa821505ae07921bac2c9058e0adc4dd8ce50006148c4af8695075a0e6412d863f06ea04742648ec91d523ad46678185030215ac2878527082600b4031854d0cba13ba209c8970fea208440588d30826079c83f48979e562782209c7f510c6225c46984131b7d333e6478fa3189f0d4c6974375858e0adc4dd895f0006141431586350c720dd42d149bb8b4e1684110822d219d257e12d82b705920b1c0018399075a333c4dd90d112be04748059099189e00b2667c3ad073202dc05d9099189e02ec1cc83ad016e41ba530c3050442168c31b86290611257e1d6839904b60b24163852321a2257c18e907921322984627c58503ea08540f24a618a460eb486883991a9d26ee2fe849b1905257e04f81c5032d15062918c4e8007150400186950c1217ac4f08e011de11d0671d8e328007000c2fb8d570a82257c31f85a70b4218bc4dd8b770cfa19fc3a08d95219602c474f495f813e334c71a47418006355c2a08b770cfa18fc64c8fe70bee169c2d085830c5e26ec3a08e030c5218dc0f3825d063a41e453081171d9200b4043808506ca354c4af4a61863a41e433f867d200e304409d8a5386160c2410c834293c7418c0b149bb86721a5c6478b768a83000c2d086290c6e169c16382b706eb088411690948363146486440038c7e3b5c001851f0d2a06c470186090c1e122c12a85fd156208646978c8f0a82014c097818506ea0c742b5908d0a9915060d880030d2a183c245860904aa2ac431f8e031a5e323c28f8383193226ec0be850f0a8126ee0d880030d2a183c245860904aa17f410c85eb0eda2ac486b81710472079c76b818d02d63ce46db853f0a4e050c3f58dc30eb2015c4a885d1123d1cde4f18a52878f149c2b541b1869a000c76b82c70592339466783c70cf241540d8434d801e007c1d841b1878e0adc16482c70d2a147c31f81b106860d342d186370c522fdc00889ba869b3b5c1018221045a0ec4182802506e2050c1a68a60878f0adc16482c71dae0c7483c83c70762009439b43c783760044029818d078e3ce2667c6950a3e18fc8498686937731642458be68363147c2b8856b0362063239bc6950a3e06ec2b887370ad515064dd89e0878f147c05f848b0a820f1a4ddcef11e0a02463cb80911851000e76b8c991b8a09540018b770cfe26ec059909f0c161db47578755199e432c0c98f391b6e37847dac65d027e13ba4ddc25500062ddc33f863f1b8a037464c8ce5199e079c10181f504de365418e895f063a0ec400f80252136425c30587d508ee423410c85fc92bf37847da8e5f1b6e39744ca895f1375333e12a8b770cfe19d431f80dd0b4618dc3148bf70092014c11f8239032e0c7410c8e9e800709546e282c919ca096c00142559f26160410d90dd04061e6a001c2550406167c1178221045a0ec46678371000536560e290ca8007397c7298e371b72363472c8e2108b20fbc2d880c3050a000a12ac2b705920b1c76b8c990c7e168c31786370c522fdc008800f0092014c12a8d950c0217f46d890c72102420a6cac0bf2106422470690d481bb0ce434b909d0c1e06f406e8d94a1ab431c303908108ca126a6e2cc990cfa19dc6e2909d16ee02b40578f930b022d4410d90dd04060dc484c4dc5a1aa0adc6e290df845a436a86ec65b0b8d436e1a18e4c9b8b0b2467282b721aa146433b8ed70c7e3e4c2d186370c5216145fb82590092014c6e285fd210643661a190d7863a39326e2c67d0c0e371424d908904ab051418e8db904aa38dc1348e14a1ab1a1433e82c7213a06f418c836681d701d407550d3895612bc79c50d18a46401c0918e6e83ef16140fb85a296372c6c12f50cf8c6e18a484a50cd8bf6097a865c197032603dc6254e9fa1121d5474f5083a112420a82ac053025d3f862439054975f0b6479c49339fc224cc5d750c999d242d401650c7a12e181c862c4770bf909be137825f016202f414b849b0c1541ce2c285a2a043197481045038a0641ca83ac27904f60ad412f5005824606ec2b5818d0846133a439c87320250dd6029818107620dd42874fc58a7e14027e1c123198d38ee2f485e314f1257e78287951d361e5c3878e3320263c744b0852d12bd38ce4bb85e112d5386e13187aa888719642214e0d8cfe065a6dfcdbf1c3609a471d48af9c6622bc7064fb59c6e39041328db89c6b427c3054e13815a4012707c08b2189380e6d78b3f202a36de64c90811f8a3ad26d9c67f0c1136be59f8429194e121c7e146158ce618525c5cb8b1c6a36dc1348e1297172e2c131826b1b652e2e6d782651c1d185684c8d6082370cf408d81750329001e5c580070c2a26ca6fbc17520e9096e145825a9ac312c46b04d959f461a1a5bbd09d213e18220f4c5511c0636546f281e91bed28c60ea825c8eb324244a988fb11ce091c3ac47bf9b861efa49eca3116ee3ed449e4fa39f46064a862c3730059371629285190b46169c2c18ed70762014c8414dc3a18637146e18d7ca187430c6bf814d1bad430e0a381491b05430614a825e8e73) (ReplayFast.packedGroup 6 0x3b40cd802d1bee40442a5419b810e022c28740ed99d23dfc0a0802c806f000c29280071aae16842c181051f9a097431486370c6a169c075816f076210b42c68de9010a025c016819b036607a422384871d660a4c2a380ed044639446c68e531cba39646fa803706d613dc0d08173071e1b6437542238a8e079c1168223050a0bc46b78e71053e17ac4108b8d13790a4e2e58d9b216e3692142c223045a151c75981e705fe041c558810903060a143f5830112621fec4998a8d0c8e341c49e8ef915bd07a62d08cb71b5e02f44dd41b3800605bc0758d570b4e079c29285a10b0604146f48eb30a8e3f3412e86290c6e10b40b580fd01ee05ec17f8dc306863cd405e82b704322dbc3f582851262223c3ac419b9f9a16842c18de9010a00b40ad8105876e2fd4223400781d6000c0b783b10a4a3f341cb841b000e18d42c0859f020a37dc0ba83db0a1e10742a5815b82823dfa082c25d0c5218dc31a841b02060f7408281b30a8e03b4216815b1ca6397472c8df508be0dbc27b81a10335056e29281e901ea0bc4800815b088a124c83e415b8a8e112c759818702b639c42a38a250aa22c220f4c10703d2429c17782f6850b38fc7178285052507a60848547061e089c11581e9088a2e2c73889bd12660ae438989be83d3151c292844b030607a2180c88f0f6906ce2928441196e141484541058c5218dc01080fd01ee0414180821903660d0c1844301861e429c17bc34300f60adc11c41b3845608647f0816b0a4a112c0ad817b1b86244c48a89110eca245a082c441196e141484481b28207050427783db09d9001e0758007000614947e683b102de0e5c20d84b902ea143c20e8df7004218fc30a854a8203050418540079f9a000c1d8816f01d60e5c20d800703ea19640a08896800f3f340038003076205bc07583970836149431f8103020203d407f90010cf218ec17b83011c99040e001839702060f747e680070b460ec40b780eb08360084292863f21320414315863109760bfc2e4822d044242aa2e4c343053a36cc80042ff8612088c18741058a8e168c010863f020a429c66a80d50c760bfc1798e211cbe377c72e8e531b1a16c426d83ef163104162d18fcd04ba1cf4726823104461f8484f81c52175040e7e68003076205bc07583970836050425a80210c7e426432e87392149001e7e68003076205bc0758397083603dc082810301fa00841c185c902d6168c0f388870e6e001c0fa888f932a2e342f185d117bd221e0fa8fcd04ba05ac2d1863f110e1f84853834305320adc801906705e618ea3f0c73d0fc1221e0f385eb213e33540e28dc31262015c3ac47e18c161f847f0473d845a29822e4c10501fa1974816441b805a41540438085015a41f2075c0030a4a03ac1d385c881d7402c00183b10a4a3f3407585a10c6a18bc31b858308361cf40168ec908bb021c04583651135106e07585a10b0618dc31a8fcd00060ec42928de9010a00b408b841b08b91f867268223053d106e08b85a10b0614946f485a701fa05ec4f140eb80060ec47e6839701d618d431b841b0e7a383c016808718291cf629281171bee05d4083850f027a10742a5441b81d6000c1cb816f0762106c01080b5016e3fdc1a18549116202dc2a48e71111e1f842f188868e5704ec185441b800603ac2cf839716fe045c31b86350836117609d81068837000c075859f072e2dfc314863702de03f418e8a5281d7000c0b7841b01d5116e09f8c890c7232c220dc0b521b11066112830a882f0adc2fd860a852738fc73f8e8d1d1638bc74285b106de1062075c00307623f341cb802d0b46097431f845d0cfe0a4c25c8175182a110421d841d0f6e03aa149c0ed085a141439585470e7a0c7471b8e5d1cb237d422d81a109ee05cc3758293082e106c1b785db1ca63fbc730473d822e03f40be89e28e571cac08b813d0e7a225e25a902c8e5719e408190a48a0b10ec65384711905117600183b11f9a0e5c01681170a4a117425c8175182a11040ca445d80060ec47e68397005a045c2d1825d02de1494282872b063a04ec0fa816507ba0894117907708b9208652f89328e7b18ac31681068e57045c2208daf032a08bc11680fd02c9141600183b11f9a0e5c016816f0c7e04f418e909919621c7c85243b1875617da1bac31d20f103ae04580bf036e0b24075416f8a4a18fc19c8697058e329475286870c1e168422283a71f4634bc0dc905f02dd000e7e6863f00060cfc0fe82bd1c5a3e4c2d385a304f6022431786370c52160c0278095191e2fdc85c801b20dd07d632d821b1fe1035e06b809e830b160c1cc85a081bb169c2d185830761000e7e6863f000607d4291841306ea355c7c985810732079c06e86950c12183c2f585f90bf612645958eb5200a01ec3958505030a15ac29388970e7a202c3fa882120fe234a39ec05713c114162098d5707321a543078499165601ec2c08f930b52148c64985050f4a18ac2e382231b1a397c6dc8e591ca6030c677472b991e3e8c39e817681bb0dd40018d5707321604209852303ea3f3431f80dd0e56225e837806500ce4372395c0ad21a219fc84e43758006104c29181f51f9a0dd434a86090c1e122c44b85a10c6a160c26985fd023a02d4395489786ea07d434a860f0916182400184131f9a0e642fe80b5017241ba1bac1f51f9a)) (q (ReplayFast.packedGroup 6 0x16bc72a4005850200121e1cec51cb50296052846709d10dbe22c836f07850666078819902e50f062c98720865714541e0432986721904777431b84861c0c45442ff8c960f220a4c0bb0a96006417f814900c601840b2816f0c2a39720a4c0190652052478287951d361c540a483290c8e0bfc3fe8f2b0cda331c434832b0f8a044418d432b9e0a1e8438d806300c205840d281b90692209a0a4c32905fe02ec2a5806300c205243fe88891ea619b4663886906561f146e180af0f8a071408883511b95052600c806300c214c47a98f571be2374c0a487d102c20694442432985fe018c030880d065205840d284070656235a203c00110a2222c00c806700c23a643cb879f0d6e1bfc2aa866d198e101c43d432991160064057806300c21f4c6e181a5038a0ca446b8e990f2e1e7c35b86ff1d8e21ec663866d0aa90bfe0af810905fe203422f8f0911ad117e445864b0792208a17fc10900320bfc22f85311ea614c4795875310f1117e00d800f05fe04bc00c810902be1ff443485a5098640e422f45a59ea6130c444431b8792203a17fc2ff0cda3cac05d854b1eae3d4c05780631cba048c3e88df102961d3470442ff8176152c25585150a160c6c2d28f5705fe018c6f8854102f21a443dc42ff89563f2c2e582fe8d23052c70442ff9ea636f479783a105fe217a2e5cf570c9e12ac28a850b0a82018c6f8810902f238240a587bc8b4b3d4c08487fd1112203c1678f168637006429884ab1f9600042e58f2f06350bce779824282bf1acc0af82f30d5202ec26b854b1ea6235c00c85a50c5602bc34888790a821f440e28f548d670bcc3548f530cba2222354c2f30a4e1aa432b86be8d53195c179801909ae117a2d2c019105e3d4c32a85a48c8b14c441344d998c2209a179c15f09b20bcc293801918c2169641385311061136617984d90b49101e76c84070ab117262938c608b4b197433644d98a32057c17986b30c56149c285816b09b200640d680190c8a19943cb87170b4a14c41ba87d28b4b19740e6880e89b3191462e42f382be191405d86650f2a3a6c26c84d70cb6152c179882b10623e8441642f38c8a19943d0871b00ca018c0308349068e06941508b9105e638ac6cb87331bcd129e07784a709bd1366795865d1115057e2e485a5017619742a5815f0d52018c030801b001e04bc6e98df11b46052426c87d28b4b02ec32e854b02be0c9c72e45938e2e073226cc6451e510736167832e82bf1b6400c86a90cba1914315866d039a222c00085cb10260b3c0af86151a520424088851910d2134c1cd831b8742214c2f2888082bf0b3c322806300c234a408481b90636057a0e6c1cd09b2006429886a90cba19b436c86450c5218ac0008e990b961e5c38786b710460b3c80982430f1a079c08485190e2621ec76c83830b26169446041cd8db20064354865d0c5619b40e685310002172c39786f9064e185237cce990f2e1adc3878ec710f6145437c81090e27134c1cd83a110ca179446046f98486208a0e6c65d0d521b6432d8883111619b400c86450cca1e5c38781cd0636185440982430212044437c41cd80ce01940318ddd1bb216c40e646f9998e21a2375c49f09b91b6635486b3803219743fe8dcd10191aa632e85c90d26222443c801911ae117c348c49f00ce018434887ad0f621adc37f86f50982154c4278407870611e420346918c8a1a32336c019113214c4296887c8c2b1f4c29887c48b9720e429888508b93187407986971ed1117e46b853111110bfe2f288b8831f148426641478d2e0b04307401d834a3f4200cc14710fe197478788ab031e229c32480f300ce0194031800f003200747bf84ef1eba188c31c84b110da0bfc446831d06261f1c6ad87fe831f3c3c455806700ca17142f58e011159051e0c78f0f1156192c032806108be0c7418c83130f8e20a43ff8e990f421c6c1a383490542051c3e0823888bf172c2e4806500c208f415084d7057a1f9422f85e7113d117e414883b0eae117a2e5c06500c618dc314830a8b93019403082c70479154616786a8839b019c0318ddd0b663a820c7c06700c637ac397831d0e5e0c4c03180611e1e22ac3e38d7f0aa21cbc2e48dd70196430c000864b0ffe34a46f981cd006a01bc35988ad1eea063c70045c980c602bc0e283511bc9154603180651bb5141628a868689771a5c160860888bf21fc2d0838307423b64436444199861e5a20dc06700ca171208dc51902350ede04e908486470cd419142458a42091201dc0c700750e3e2898fc486d714646fb415381ea054a180c6570d2219b217fc65d21560c2c81090bc85ef011c78142bf857e0acc05f42b98b423f346a2429381ce3fe2142cc5b0cc5093e148824e84471be430341e98b0234c20d9c079027e05920b7cdc91b1a05246ef4105812a1dca003c007067a03b61008313214503ae04380851c25001e001800701730cfc04e81fd1a95001e00180070d2a123c0b7860f0c0e0a842f580b9104a36f400088510c8e3d1205cc0030a4a001c2478d110d2a183c164869517cd001e00183b10a4a3f340b78007074e06142d385a10c6a18dc31484d3023a00dc016806301720d0c17f4037810a022c226400781d6000c0b783b1000e006c0308063015e04bc0e280010f7d001e00183b10a4a3f340038d570b4218d42c18105006e) (ReplayFast.packedGroup 6 0xc42436c37107b101be547806e90d30a0c7de4865994e109428b850a827304e4766836e90bf078412f436988ea0da207fc0ff2151217603080e1017d214e3b38c3888cb00d4037c0cf00dd10ee21d84648e231c440e643e587ca366c1f68e7487cb0f941f48da0909b179c82b483b8a4a111a41cc0d104a1114e21784528fff204c13c47f58fea16bc2d88d588feb33642d68cc48ecb013c3b247bd8f7a0fac1fb8c008bff0dcc1da42bfa09a130200ec2bf0ffe197c00382bf089217fc3fa801c901b0ff42d045ff857e11242ff42bf901a0afc416c5df0bce1fc2413c12d104d0afe3ff880d0ba60afc2ef884c857f203415f848d105717942ef885c901b20343f485e3116920a610d823c904f0cf429190069017004401182091026202a224c48d0891208e29083a7006d208604280891369204e0088023102517fe15e801d9a1a17fc00e4813857a0822408c08b010a112a224c08b010a0e74224445d8ce602dc22e480f857a182215fc2bd057e33ea3ffc7ff101b0af4405c33f19f51ffe7878d3a8ffb204412388948feb02140448d228fd7100c2da47e5816a02dc2fe47e18436171c31b8306857f19fc73b427584360af411b8239063a3acc13d82750cfe183c30480e3219a005403d42b3867e02740ba802d056640ac6a442b385660afc20e8509014e112a3edc67315251ef660987bd1ad51f1e06f8cd48f83021c05f47bf8cf6183a3dec3ed1aa91ee63bd83c5878a185c2ce41d3985e170a0e4c1c903a60b72107c1c9041d1ed62ce861705b90a4e14e829286ff0dfc34447738cf618223abc31d1a3902963ab861d0c46029405f476b8cf6181c3db87570c3a188c76180bf08ea13a23b2c63f0c821daa3acc67b08d23b0a0d9c31d03651d5e30e862300c6019c277474f856e086411e424f849e181a3a6ca2d022224e239ec94f0222292a39cc5fb0c111cde498893f12891cce32d830e86670b3c12383328e5f190419f8eee81f303e401646cb802a1b2a127c477049d1ca6292851f0a322d32282c4a91f6913c632086730a090316327904f0d19023e24f864f0e2a14c482740398072031404785e909e1035e2918e1c8087010c06b471389523222381cc970a361be602984cc8db30c4c5dc46bf891e2fea359c089052e0a4a357c659042e0b9401646a9818601ba233c29704bd0f7e23383de8d230c6410d82368cdb148426a4657917a1fd40f6880a8b3f00c404742a784ca09fc153446d87fa0d52232c4651ffd0ab613f82ac882723cc478853111f903f607e8142877b0114097439381be07121bcc46d06f20da212ac3732029059e19b82bb04e5058609f8166803b3c3c4d2801d02c226342e985d1133e26846ab858103ea061412a41619e1e269400e899902c225ec74c87a10e360e4c4ce83bd05420d2c0d2851f19350ef61c9856d13390e4e1de81611e1e269400e899911be25ec74c82018f421c6c77c41e98a4613520b0c1e912b63c3c4d28161003a26641c9899f0b4e079c74c87970e1e08021c9c2c703d2256c78789a5003a26642e689a11d321e5c387831904360e4c11b43bd803a266478789a502c201e4336899d1d321e5474d8715134d0e4e0f38201a02625aa0b0cf0f134a05844d085cd133e0e844cb8383003a266476c81b18d5e3a620b0c1610362266c4d3801d13323c3c4d290510f2a3a620d8c39107461f6c3ec90990cb6190433984ab0a2a0ef431d85cb01ee331a0b0c383132e00744cc8f0f134a11044d3413d83720ce4822401d8cba00740f48f0f134a26342e98003133d007678789a50fb21f6c32b89a10b9a19244cf8fcd04020f3c1e581b100f2167c4ce8393027a351425a801c827b01e42d085f70c6a00b400ec13d09da0584293801c872706c410083cb1e1e269432b89a10b9a267c7e687d90fb60e4c4cb84131bd9167e34a84950ada1edc7b04393836208041e58f0f134a195c4d085cd133e3f343ec87db072617dc08b802c872706c478789a50cae26842e6899f02123f343ec87db0706351425a813d09da149c4d184c70e9e3a6c30a89a6836308041e583cf1e1e269432b89a10c9217344cf863f1f9a07a44ad87d90fb6237c348899702221aa41c183a51a8a0ffc06a839301f215cc0d8899b12d61284850439387fe03547578fcd1afa37443598dc70b3e0e4a359c0cf07c600d40378eb50d7a373c36e845388a61202354c1e912b6237c348899702223c3c4d287c10b4d1a460f4895b1e1e269425483a10b4e13440f381091be5080678789a50cae26842e6899f1f9a07a43ec87db0402237c348899709520e8420984ef09a203d475c420180f2102c6a284b504011a460f4895b02223c3c26189a48caf0f4c32b8b5e8cd7125c03b840c8caf160467e45878bf2170a18bc49518c9080609e84ee83d307a44d28657062d07a616a831303d208044d041e983d22d7a18bc3170cd50b962c383d50b8d08063ec87db0c9217342e8899f131a080417282e90b46169c7e68685021235141d080f7132e172c683899a8cdb125420746158c9217b434445cb8c6a142c287838120291696394868c8b2704b4663445f866a117a14dc2c70d2e3e4c30786090b4e11ac2fe909f053608dc11c83270092100c03d431186223c4a22fc31117710e7e24681b51a9211fc04e833f073e09ec0ea802c8883110478244078b66))))) (q (q (q (ReplayFast.packedGroup 6 0xb9a4d3c62d0c6e170a4d2c9df1e79268e6e0863519210f060b583c093331934296868c932b090419847138952133428289950e25265e03c8160807700ec7ce8fc0932b0dc41ed41198952324c282811906e213324c9c52d1e550f061e08348931321e456a445b8686116a4b2c3491e6631ca103c2070b41253e55b85d315cd24be1ed8f7e91f3177c001420798ea081c2d348c780ce103441248b383e207ec01648ab89521d8a413c3490e421c8c387879918e1202649585df125d1ff62ef8b6a8e331c640e6477995f2177c57e47038ef22bba179c2f31e391ace0f38fda8d5318b431286330c72217a34ec5df1651049e4998bbe82330464093802c8a0706b402042a78c9e3e1a063c0c7054d11960138808820b0ce40824415904e43421c9c3f708c90b0631082c0806300c4354415782ae0e4a172c65905c90d4e32f850285ef12a438140a381ce19cc14e869d01e6105400e8d63010e322c7568d7709ee0d4c6828679010a1acc13b80a30ffa33ca137c06105ed07560ea826e912f0b6485548918c963e12404c0132169201e28f9004900b19cc6b045038c8e140a3a2c2d71fc9167e3478f4a86ab1aac1aa844a87fb0ff43d1405180a23c0a181c303180d13c6132859e87cb12242fc83d11e0d0b161f288971ce50b0631486370c5e22aa159c12b023a0eea001c2b313f60b145278a51000601061a48f331e09000e1628a4f14a20104403874514a20b145278041100e31cc3cb87171312000c51e82c114860acc4fd81a9035e2014299852d146a12c428c850b0bce27ac0b5832f06623a8416882871289010652884f1058a293c1598003147a28ac2988040900f000c51e82b313f606b447c82c114860b1452785d3140e1734524898907a622ca278c003147a0acc4fd81ad11f23bd451582c1148613c450390351c9113c60018a3d14a214c415989fb035a23e4162899885830acc4fd8003147a06b447c82c5058228842918123193a001a160c4f11456000c51e82b3058a293c25e82c100811cb62a984f908f2104441d44f1800628f415989fb035a23e477a8a2109e21adc1628a4f13123224367c49d0c6a231a278c2c5149e1e5c4c944df893e31b2162c68f0589107e2988f46858b0f8451582b313f6000c51e82c5035a2652162c003147a224452841bd86720b140de8366873f12ec4a781468567000c51e84df056628ac160c53114a10ace26f852706721a5c0018a3d100e2024528852d146a19cc25890910a320dac2858c6914861b3c4b282c109e23a7451085e5142a02746a4841f05661cb41cf801500aa281c12f838b052a399a367cc691eb5195632f800689bf3c3c32a8a4e894f33dc74c411583aa119a020ca211456127c3258003147a27ec3328fd10f2e1e540d686b71dca22a476c84df094e010408a86cf1f12016a4c4c5270cab294432386548f13103c3c4840c8e4b127439283088cab195447c8989000628f452889a3132e27ea4d1c003147a294434b89a49333000c51e8a4f1d321e7c37f8a5107c6001c52186f51442048c0018a3d1fbe28542aa81a50bce266232ac65514a2268c7b18a4e9347000c6e68a3c8cab268c47c8a2b0caa269c52749b5874613424d3c9a311f2269c4b285e71792290c32f8003147a29447a38479000e0e7463f49a7800628f452882bd1e0a015c3cf85eb0dfe31bc30549a39456268c34b8a51000628f47758a4f134b3c1402b879f0bd61bfc77649a3800628f452889fb1312265e0d68997035a3c1402b879f0bd61bfc30584790aad087610e81e49343193c1a38f410d19267e084903c933b0e7436a499ba19609ea4ccc8cb12c9265e1508d64932b3d8c47c4003800626267878a4e8007000c50a89890cbe001c7c7400380062faa4c9cf0514a1262624a80030ebb1a547d945f78c8217da001c989092a123c50a875d00063e3a4c4c51f0d2a201c4048988931b0e9c6ab475d986e194c5158695132a281c467898d1486318c3ae89930916265c1168608932f194c52483bf156239aa4c9c9931e29265634a84950c0e264e23b8222931b1a5440388090bca285428e848f1313093c2b84897912e39f24bdc3370d2e308a4b5c65909dd257e2ef898892b706743a2416d83fa3e4c0b68e2c929f11ac19b90090e92039c3bb424f849e183a4a2c0811ecd24fe07281c4927b19cc60f46558caa40e249cc5df13251d7e293832a8863128c218843709f21d7c76c43778952324c266805307660ddc1b884ef05e20bb469785be9263345478249178642339a48ac4771561244631b82d905ae405a46fc39d0b4d235e0298d9f076923060468265115d0f6660383d89173009c0158b9916fe0ed2309c6130cc90dbe028804d03290926124836e916b085479140fb81f635ea456c5e50bc22f62278c33709e122ae60383dc8ed324cc5e845f78d2a1da218ac1fb1a950ba625484ad03e90ae615c8fcd18ea35142fb4137875204da092c2d5062a049417442eb82520baa453c33f0321227e1e98d269133177c5de41f9867607e436c43098c5618e4184489787ca0fcc6ce4895873619b2447c629190d22362f28a729117179454b48898a6e3c72443c5df15352216806850a91070e0c2204881906e001a43fc5df179d21f60168e97072a134243dc6370c520c1a43cc1fd1f2521a60688868866b19f47064311866a) (q (ReplayFast.packedGroup 6 0x34ba047c49f0a62196c047472b8b2a3b62368c5230c7213841d18c76811f137431b830b0262023a26ec6470cb643742e183b90bd613743688f7c86770b3c24f833a8db3148c10d865b003a170c353c6350566133a2d5c70f0b2e404a2becd5b1a0e290408482e68af714dc251830b0262031220dc2d90e55041e0ba81068347196c090833d05aa0074173801b06261b6410d841b06160b940a141338c8219cc255874509a20e8c1cd839108ca00b2049c49f0c9216ac2be857b0126137435381a31d9604ca000c11d0001224e49a8f9116e521f666e834690a7410c4c24851835a209c1a4810902221c8c5c187990a463a646498ba0909f25346e68e01126a17ac44f480795f23734570431185aa0c4440380f50615212e38f90dd180e07d2422c897217d07fe10d8edc824b07fc092483f8a62015a403c1f308bd17fe24786fd211e11fc02a85fe8eb312cc3ac4327864e201a419c2830bce3e9a262c4a1098a090a094c129166520c634a848f0a3b14742b8482f8a321402412c09d0a4a064a3eac5df1679135626a809d0fa9201e34c8d368587149416147d989521d623ebc34d099d10d606784348fab148c66384cf095e361a26ac523198e133c26a84af095a3ce43ea47d382121f4a3eaca4307651abe6ea86ae8fa7232c7a786fc82bf0cfc0af47d181fa4002174c12d05cd04e631a82e881df068c07781388847148c4038541024606ec0f485710ad6013c2228423106106c60d88ec68f9f079c2ab47cb8bbe2afa000c00113d51f1600089e2896f000425b411980020462028c00100a11f0e00088b2840f000410342b380020aca149c0010525093e000824e873f00041cf4155800205523e0c00112211dde00088b881f7000407d4763800235d21ddc00107751d6600090528ddf00047cc46db8002214a362c0010eed1abe000887c8c8b0004856461b800231d22e4c0010eb1035e00080d68b1f000435742b980020ae20dbc001036d15d60008e0e89ff0004837448580021212270c001213107ce00081f289b300046a241b5800206d2248c001183111660008c588837000427043a780021f521bfc0011125029e00080a686eb000476140bf800202fa016c00100590d360008e96829317940a440f381e62bfa19dc58f0b2a186a192c34704820a846a442e383ce3862161c33f013a0edc0ca841109fd0ad651e823d8bce24e20afc09d04f103fe07f8aff0293177c58141298bbe2cea07fc5e501e7178459840bb9622124459940af9dfa156203ec395031d019e000812913990196000809d0dfa0ad41618525032a1f04243908f083a41d40138f3880c703d40a1401981fe050a000c001058e0062030c1e71261006600c83190001006603280610479003e34c83391f91002608883c8800b145465f400180120dd483c800100ce0184007801910a223343e9840b081a191420d86030876001200cc009000200643228dbd108a0194033806280330024000806700ca00646de884500c7171400fc5eb1c01006600c800906ea02ec033806500c6018400f840d08f2123403e85c5084a17ac30180050fa220944b58ffd0f8900161ba80af038a0064004800109b206b403380611ebe360c7028e071bfa1164002407d89b20dd43e788c9035a01f4782400f8002194c4228645001d002678780090002213c3228375015e071400c84d900ce01943e881ad05c5003e784832502bd00263248f1900120dd4000870f0d6e003c19d8d85107e16842d3834d1d6218d40f386db0ec60b8408886c4801f00241c1864906ea019c030800f1b0a1f2c2068645074211e400c87c31db23a0c2e487c4801f19241ba84d9015e019c00780f30c8a00640e281ad02923d7a079c00101e620fc36283a710660d342fb833f0bd241aa1a6c375000202bc03380651e6e0714171cdfb029338142d88e0a801f0e0c26c8001097a199400786950c8a0d34171848f17d615c429381a506fe2142007c375015e018c03081c52186131a004c00f00120cec417400f8bca35a43cf86ff0f2e1dec2ba85cd0b1a05241c1859d0bce079c007806700c21bbc206400f8002007c00783b30fae155e15e86fc8293000419d88330bce1f5c23f8375000211e424780191e6e05242e485568677019c030840a801317342ba8d690f2e1dec1c1859d0bca179c2ef81e70002019c0308009081a212a004c6ef0fae002419d8d4a8ddf1bbc24687d890630644671818c86ff1e543d08e9b0e360d2c150837e905f177c42548258c6a18ac03380650b8d1bbe15e86ee8dfb0cfc37e464580ce0184832451b8a36159a26cc831104a0064322882f09b2231a322c0191ee219147a944d988f2191c74185270a621362412ca491049292e28d8c9a94931254463c061118d290e0299018947b2cc42f1898e946b29cc2f4897090b30e84773867d10b128b63478c6294570b3c38790131eee1e3200dc02900360b9c27086d8944b19ec3034a21867e09ca50ad01f04e5281e33d868306cd27ee1318dac89b72f145cf8b810ea62f6a09cc4db027127ae74b84d293c719cc31d84b7897212dc01649df8a523972458c635116238c428449bf83b63d3418349bb88e21092083c4b9020d24be7ea8bc6880f24bc75e40f980c2011407c40cb896213b2035ce63080e3892019c033019605340354207840e07dc6a242e78626) (ReplayFast.packedGroup 6 0x17e410d82e5003a13847f981a3803a3eec7e58155139503e6038813300ea0ff438f8f91081603e425486410cb616ec27440f980e204cc03a83fd1f22102c254821b05ca196c00e86330c6e0b6416b84e10a46190400e81a304ea134c02880f9047109d602a89ca83470af46ea8b5e826701c410d801d07a6227c09985fb0cd602fa03ac21b063a3bfc8468075024b0aa44d3407393da27da038c07304ea068c0928281011e01c434a801f05fd0a0610d865b06050496039807103460494140848b18c9049613a81a300e6049400f808e85ff0bfc140427580e601c434a82750bf20bfe245860684eb01cc038851f03461a5400e82810bd617ec22c82ff0346165c0d182750ba61f5213ace990f2e1c3c5ec8aa72026079c13a8f8a85ff0f1c02b42818436196c79f89a70b86171431083d88347086c099807300e2125420b801d0a3e116464d41338bf20f442e240738436196c00e8319058e0e7c3488829008e01cc03a82810f8e0c8c104407586320b1c4148691008e086c32d801d08361cc403a83bb0682161c05f4073808e0c6410d865b079a01e41888281041101c610d865b00e601c417f81a302660c0e16a83130979068e0d1808e85ff01c40398125011e04ce0998dcd05b728042e98a38826727fc2e98a26811f282c2e98a4680e301cc0388133011e0b6c4fa408f8436196c16a8313011e0c1a16dcdcd13e104ce0388073034627f2038c07302660b6c03881a30baa286a16dc07102660b6c2de8dcd02650b6e1e680730cb6086c00e831d083601e4414823b057a07cc79d413380e60b6c09981a3145d0b6e0d18a3e826701cc16d80711d321e7c37f83cd0cb600740d18a2311fa190436881ad206228dc33984ab02660acc31d42db879a196c10d801d063a106c03c823b03e6200c001415195d6174c55c407380e6054457085df15c905460a880731b9a1c0a0a8c77900e70c0c038807305b60bfc0a88b930ba62c520a8cf050f3e1b8432386130ba6244c0a88b068c273c143cf86e10c8e2dcc0a8893485ff373417f85d30d390bfe0388b790272148c267810905fe2a5a2cbcba10ba62c7a166cbc70ba62cb20a8c1ad0272190400e8523099e04241598d2902a207d4166806d1865102e58985d317050ff64a685d3123d01ce039830300e2196c10d82db0c8e3c143d0871b08160bc47008349068e17ac0d282a10d9a349c2e1860b0c6a12341fe84010472079c6f9810921861344404440b80e2102c2cb85bd0baa2dc22dec5d50a06249a2cbcf050f2a3b9474d86470b2e16f42eac01f0db116f64358a7f125221bc085459784360a9c29885eb1a4e269c1dc87330262138a205c40b172616462818934881716a41f185d50efe3dcc78287951d36373454b871900820bfc444819885b70c0c2c8887f05b63a643d0871b1df2102a2c8cbc710a22532205c5df12a90b6e2ef8ba880e70f3418182db0cb6086c00e884b10d201cc270830b01fa055c0a1802701ea3f4c0c682370b7a229c1a1867d0e710c0e309840b0af60c0c2e987ca86070c7410d865b083601c400e8abb15d62b8456a83030a621c54320813915ce1ec433986ff0e8a3f7c56481230d5d15ee56085d315f1102e18e807910520af4108c95f10a501c610d865b003a01c41088319058e0e7c3488829008e0a040d182088503009c16b90be84230844140840b0626000c2ef8a471472280c5138f050dea1e7a205c21100e2086c32d840b05aa12f618390a71fa6419a205c7e10ba61642140c21100e20aac32382810af612f420588928af725040048a9688173c143cf8f910dea2462155c2ab1f222532108c59700e20844189828111f10aae7c8840b1275023e7e98343105217ec20b84011a4d01c610d865b003a0c7420d8731011e0d04163882900ea01c405f83bb0b0d023e39181250e620c7410d857b0ba61f841558ab9156a023c56047e19402282c04789fe8e630c7410d865b003a1cc43f089a708ea17ec05f815500ea20a22bdc723024a0c7410d857b0c261642092c31d0436196c20d801d0249184e86b82ab863a086c32d841b003a21a403883bb0b860aa62fd834285033e44205893b09ba2402108c1a30b2e1c8c10d82ab0c26086c2d48e21109e098415e8e410502084476782a8909f213c0f688dd036225fa155c1a30b2e1c8c1e6821b0cb616a400e8d191c42345c43e8e41105208dc1408073042213847f1830b0e1200640ab86351bfe1e1c06882aa90fb0a842ca4869843620a411d82a103ce21f2425c21b0cb6421c0a183048e470c7403c874f10520b241a1884a8c2727c44fa808f13f916561a387210e461adc3cc85950c25213e4278af11262295a427c84f0bce262a427c21b011e24c452a484b863a196c00e87e107a202fa2cbc1a30b2e3e4451c8a2713ee06b42538531148d165e2cb884f1281165e10d831d00f220a411d82a103ce15ec43e8591948e28e40478a268af72bac570808f15f113762cb8930894b127c74c810f0f2d049632182d5024a1cc41dd884a8607128c32d857b0a6e18dc26e410b82160102087c70f059e404c2c8878c8217069c74c87a10e361e5474d87970e1e192c1e490131e3a0d1c181810f021607ac29c868b10d21294351440b9d321e5c35b872a8607404c2c8855085f7007410a82fb005a0e44181840a912f0de4204471f8e3e))) (q (q (ReplayFast.packedGroup 6 0x69c0d4c50311e9069e1e686650402240a0b0c0c500120c2432480d505ca29640b08ae1034e0ba44fb41a78a62243432482cf1e0a20fc3cb87950b5a129c3878ee50d42138a0b0c5231926042409683c913ed03160048ef5063a03547e18547171e3972004c30901aa00240628bc717263a643ca8e9b0c921a2c2f68bc2818b002406a80c502c22e0c1558ba11d32291c3cb82e70d6e32320b0c0d50612002406281610c92164460d87af0e290586172890d15aa2b840d889f705ce04243a940c5828a0354004830902c203140d38121148d031606a8309001205140b081a7018a048450e40c5863a0c2432485d101aa04845018a2700f214c424f80c50ea621d408481311ed5069e32481a7154e230c45f8b8317420b3c261849f1d32044c08687970f2a1e347728092834f0f345408a870a62127c199883e82c3002406a82e5100d002626b83090c92174406a82e503522a5c5e3889d11422bac5928b7902c2250400480411e56380451c81a7035617cc2f8853d1a560b9a0d4c3090c92035417281a9078e253457c81ad18b90f1e1e383d90a0623d40fc83fd91c2178c4a443d9879a2a047c88902879b3c143d0871b0f2e1c5c4988041068e1eac70081af0bb209421e3c64905ca243452c8ad5001227dc0fc885283530c242e880d505ca058459a8a650352048450141a98e32264c795816b03522c8a0b0c31d00f21d3c0b0430981aa01c455080d500e20b945798bd51782140c4a38309024229021cfc5e916b90c2638c89931b9a3cac0b58bb1173606a6293882e81ab03542e682e500e206a45768bcb1286191c452805d00823cac7008665034e06ac23187a10e3620cc1a341a981aa06a42e6807107b20c24555839f06a619943cb85ab078d0e7e2e68071106a0f32184c30900e21734174840b09ba0ff441a839e87fb173426e85e514ed0c262e682e500e2296c26e830887b303542e6807107b225445c38f91078d0f662e6807107b20ff4281892c87fb173403883fd081607e428182fe8817140c47b43fd8b9a3e4426e890487b3191c2e682e500e2243c52d8ad700120c221e6c5e516cd043e2ef8ba281ab0c740d480790e9e1734172807102c203541a98ba51556048452684a51d322e1c3cb8541093a043a1e3ca4d03f20cee2f389dc81ab0b940d4831d00f21d3c0b080710b9a017406a833b1e0a1e5c3d087170e360f1c54c88a5172a010479589310f560d1c700819d0a7207b41438fce878f173426e839f9b9a2a2219dc64705ca06a418e80790e9e05842e68071024228ec51487150a621eb43d786b70e4e1cac50f854106861c9206ac64705ca06a418e80790e9e05842e6807101aa2b8a184c5e713f207e44c340d594b601e418e812113f20cec56b864102462d5c2a080d505f705941d1862b0c7212bc17d909482c301e418e801d0cba04fc0b08343061213bc1e781b6835301c42e685d305ca2af45938b390352140c48d41a980e2174c2e68843164e0b9455e805d073e19f46e68b190e262c342ca80411e56380406882830bce06a42998fa6873f174c2e680711c02179c2f5880f13210cce2d6855a8623144c34342ff8bce238a172cca505ca0b1c34b860f003a0c64163869705260ce41b342e586320b6e19c9008859b12a4279429f966a17445ea4281925e2eb213acb9d136e2a1c1998a2684df0d0409941c98c8218ec33b84ce8347190433984ab0c75054603a802c8267122424b80be81f322b45b1408f8a461a9a03ac6f9099d01ce34a801d02a101c632d801d043601c4172807500e60c641638311073e08dc414804709c20824183830b0b12085c1a081a303fe0f5c05f87c71e86281c3c3407380e201d409980f9039201cc137827505b6140c0474275803a0b342fc85fb02aa0bfa137c8eb0ba623d20e4c075050105462478beb049e20c207cc07100ea04cc10d82e501f215ec32381c902a20f1c2e283d704de0f34607894f1ab609d414f43cd8d2a319c21243c781f204cc00f857a853f2acc2e98ad482a304cc2bd865b043601c403a8133003e171413783d720da162431a8151003a13b40a081550776182c23c8323078e253c458829f09260bc483343c78c8e14b4741429f8646182c31a88b10a1210fc24986ef0c120a7c33f831504b90c8e33e8608839324342e9890a81f303e40e482cc86070a8430442cd843601c42e283d70d2a00740aa8608839303e403880750266086c172801d0bd617e42fd81c900ae149c16682ff8d2a007405f84990c1d0b3634a86030ec507262fc8695003a0ff40aa873503920aa617b83b3115507267c8840a81f303e415481c904df149c79541c980e2086c2e283d720da188431a8f3f05ca196c00e84ed028205540e482f110d209bc11b41c9803a01c410d85c507ae01d40aa8f050f421c6c3cb870f0b520b347148e471e56380477c8349051207240688463033a1e4438085e711410b3678287a10e361e5c3878e291c8e3cac7008349051207240688463033a1e4438085e70f990aa6038821b01f217141eb807502660b341fe8f91035a102c13a88271f7e152213ac21b0b8a0f5c83686350cb60074276814102aa0eec13a812b194503e62f58e0101f1068e31a84e521b903e62fd85f9026601c403a821b003a0ff47c8840b0c8212a438f80f9055216ec7f983430e6605040d1858e8553) (ReplayFast.packedGroup 6 0x24cc3b481270a522eaa21ec62d0c723cb2211cc0709dd08fe34b823e882f110c3ac802c87e700a41da420d882e08341f883f31b4908366d083f51d1101ce039820c8837106c2d785b11cad106e70f85ad1c4d1066729855d1b19105e73c8e7507ee366a207c053076901ce6768072881710f474a4405973e2ed429b8bda880739446c683e91ca50f66339851918d10f3630d84e10b7d05e664b88ab181e0e3c29f843b02f10d76255835d06e6143a1e4c6fd02be0a2c42f43c78c963f1a125c24b0659080e15e821b040609ea161cd0301920424161439f8952063a1bfc089010a1ffc13b4369840e001a1b0c5e114e90d7625590b306550d4e2ef88f48677267400343358256047430d433388fe15d484743278bc625ca191c5e311b101c62c0807080cb0cfc0324309818613c2073c02301cd0bde2478eba816702cc17b430380521192062c58301890bfe33c907482db0cfc0b642fb85422302073c0150eed029607380a485ef02dc2e442f38012397a177ce6d1b320fa473442e9856208da12dc25b046d0b0e1c182c282f305e42b442e7866e0aec19342e587421b5216dc3a10b4d0aae27f839101ad0a7e1e9858e85032e3c1404099867e026418a428d942a08e2137c887152d09460808b5e847f0c8c1ae860f05260d9a080c48d07360914423810081bb0cfc37e827b0132037210fc6410fb1080e75982388403148459041f39ca60fbc6c641bf868e17ac18141a786d6048a0c6c5e3000505be2fc83d70b89059619f8e2c82c708fc1778238820712d408141078276045c08341578a3e1a647704131896e1422007c3190576003a091cfcd040600b2080ced50809019e1b0856b06fe15c2004c00900ce048c2b68495062e007434a87b702021a5411184771f65040616483e5017d03be23b856680cf002400e81231f9a0ae4009806707420d3408e84d080cf048c0048fcd00ce1b5415e833f03fa09cc077840308ce182a077d01f0471027e03c831d047d019e0048123037e04c400e82b90052004c08081650402019c07e80f501de027c0218157031903be24b8cd320f9019e0048123003a1f0415c8029026208040b281f3070606fc009810108ca10a40b1810901de019c04f8077046208ac2da80430466168c3078629066a0c3c84486c4813f1e2420680b321120da404f40678012048c00e87c1057200a4098820103e6100c244847902023f3403383530266055410c823903ce069a077c1090a8e0f8c72e8ddf1cb21cdc077907102dd019e03382e684030024091801d057200a4080865d028212d4232902c813f181c04f833482c7058c3cb8f0513c105960048123003a0ae403c831d0276045c0b241f38b4e1e0c11885a10b4e1e0c3148418837f00740d8c31903570b1c792826f05b504c60918009003a0ae40098fcd02021f0431f8d570cb6160410d8ffb10f207fc1c187c51da217ac4068aa916a2127409889e08353136430d85a0834f2f2437d89e112623a0c71d896e82c71adc2638c2882c30da4303414f8cb617ec10f85c282633c1402b879719821fea080c01d0f820e7441b84fd11be123431482b91076103c2028231044a04041bc41238caa0022081c65d0205042e2f0800281ab00b430d80c5872e1682039c4bb028e0a4c4bd40718b06101a00dc493090e02fa004c0090d2a007400d812305ca002400d864100e20af419f8e4280e301c4172800900360314174829f00e6035408585d11406263c532812d9e0a1e8438d87970e2e24c470d834682170e7c4e840c58012006c34a82e500e200741748093018a042c091c4950a36093c525410b8b9a01742e98b3910862af458c891b140a042c53340c58012006c04982e90ba61734320869505ca01c400e865d09520bdc64b88ab00e6042408e80c51f5a125428d8a4b0722149c2a181a5037e1b4438f84ff00a2055410a860b047217ac1d38069061e04c419d8f7d05fe1ebc36f814e818b325c08488ab0952197459c82a9140a0dc4274852705e6299a049c6950845006e00d8093018903ce4eb85e916c503160048fad16bd024e0398008803701c4062801b06a603cc2e88b0b162e024c0fc8a3c8127127c2e8883d1082280c74c87951dca3e442618113021a024c2a88a6481e7006c03882e5018a03540048bd5165e2df45cd8e990f2e1e5435b8e9b1fea048c5ae401b818a006c2e8800900e603ca00dc65d00e20314004801d17aa2df4323812d0c860c4c16a8121067a006c601894703e615f45d88673051a303a096ca411f22130c4a38109063a04fc0dd81628247191c34a8c790e6a123c2f582a10d1241846b240d595e6174455d40c58ba601c42e6800900e61794580400985ca03541848649001203145e38aeb05d228e40918941025a2e4c74c87970f421c5c38d8a97126201041a38e010f5606ac2f68250825b148c6498a970212090c3868bc31d363a8a091c2e501aa031400483090ba22c94320831d00f2048c5ab854102ee1d3c17d40c580120c2432480d505ca031457c812d129a06b433287970f3e1c3c37f852305d2291c0b08ba120622edc2558aa71e02090a0b0c523192636ac553412d81aa0314004831d1dea2e847e1854713be2eda062c0c5001203540b0812d0b22069c17481a8834f14c474c83cd0f3e3c2c481412d82c2031400483090c9203542918c93025a)) (q (ReplayFast.packedGroup 6 0x1c3c7ec8721064a1eaa156c525013a0cfc4658195034a0f02140c56d000d096e04e825b0e421c3c38b824319c2073212dc349068e069415088250dfa05ac35942559a5e1a1a122c335000d088e34b8222847f0c643f6421997ba17842f185df16ca276c19d8bd2841f14c43ad82a683d303b400141d188d202fa0d3c8f5032f179447641939c361ab20c7cc570485058615d81fd06f504e63588b171e1e001a06dc0db1a9104be00884b681ef2cfc2148b3f01ee04bc4dd860a825f058409c812f03a22cfc04581a682c303dc2d18db1167e3c542c281390a0e04bc0e880070b4e0e9485841398326168c59f808b031e19fc342813902c1064e59f8635202a1244205418f831e18041ec418f967e03dc0458607084a19f423781618a1612e4091413981ee181c6d882550b4104be07b808b0d2a183c303812588e2055207bce9508763fa206cc42f08a60db436440ad832e064c07b83bc811f002402ac65b011d013e02a804e811f023c07681e90212177c00185111bdd023e097821b015a023c2e190dd06e2049431884ab095e04e426483a307fe13fc0b085230c8229b411c81f101b105862c6833f16bd04962c68641011e086c86e812506e20ecc32283ff085504be056882a811f03b42c6808f101620845af412581322d7a056c58d015a04bc0478d11082a0cfc41640ad825e086c2918641029e04942e1839b07520e540fa81391dea02b432283431a5d02b607680ad1022202c03d8f94825f0c6434b8d1f06510496320821b031e18c431c84ab0272091477d869a80b301641408ba0822f058420440f5873a001a061c6ab07be41a422340598502110a022c01307e500be1798219007a01142d4865b0cde14a4710843f1a2e016408b80f5024a235c0978c4b204a39440178e151b7202ec21680c3077a3632061c20f0186297437b41258a3201d412d8c80822f19bc21f8d17198e146432d811708b60492022c219007a08fc0848f0f087e345c28c805906f2394c15688d70916394405d82af0806011428642af94122c7418d8a6a855b01d422683050686429c15b807b038a42ba12dc44d01de3c44182423f9e1e10fc11f8e530a320de210cc03d0432436a11fccc71b92122c2ad873d077e1d320dec98520662722048c8df012106c6518825a8357268c048403d807a1a4c0cfc3190355054e342823e819b3f5c170403d836200f202cc62b02a500f619c904b06820ce418c83450d2e0b1c3a481bd1c8202fc01e8d8d1d661f1c6dc8e151c321d1c7a6827f1c6d00f62288e410d2e345c1a280cd00b238dc7a682610e5e3a9c15783af03123a743838e511b723964371803c80b3033402c8081084209fc1568e210e0e1c1417e86e30e3a377c184819f1b7205ec6fa43a1867e266a19ac3a1066a16821bdc6fd02610de6467837907ba0dec284455d8d2e1df20d5c1ab000d03567e683b101a914562f6800285830b0483485a0872f0e5c1d584e088b71a1433c80190c6a14521b2c57508950c0623f908f0706104437840b5860202dc05a808b010e245c33a867d06ca116a2adc91d1411050e00c8ee302850aae1558543825626d228ac0fd1109054e31a86391089049609280fd01da1f4407a81532051113607e83ca824b086c08bcf79024a0c1207ac2d901ea045a1aac6ab06aa11321e5c5150956221208fc75f0d19045e10d8f7881f704fc32e81b3022e047c01680fb079613ba2a0c2d711690ba610c82e88a7f20d429087128a7b004401283b5006d14a601382d7042a42fa28ec70f0e2e137228dc897107500060f881fb00021f0a288c59b1cf112f600484bc8a1f01f427f450d80f6038c79044f18c4e1dd225ec4bd0d2e149419c8d731ae21a1a272c0f520511376121899f039912f626e84bb097a177c7c644e38bce25b226ec58d16bd06fe3ca87a11d361c6c0df868a89b30b1c348435d863a265a081c51506b900a60148102843b162410e407d895a01f21a7c88f10b1019e3398c4f1a5e11cc2a486750cee19e41478343069e019c00e86331f56189c54a830a89ab0cfc26a441f8c9e107a25ec5eb1d411176043808b0a19088e19c893c82633e4c04840ef8aea04c2048c6550122169c19f82bd02ca0a3458d84cf052e1faa048c65505b6169c0778655074a0e0c00485a320e618dc31480910c7e0c0c28c845d09790246048866681df147c32f8007092a1a5430380ef04450f362518550875b0c7472f43358c6a0cd42684399875a0e641e6421d85ae0872267d01f0b4607dc860887a86231a5418840d99e720362263c767062512f630d87c4892319f42e5436f804600942c541f9890a07e4248851c8627075c60540d986de0362027c04f20e903b678780ec8037006c30541f9890a3afa076c313067a07e407689a4860f0894183807a896f02b403d448b96ea2e141df8b108177122c05d4247848e2f5a25ac02d01f603d42764307a14e0c1a189c0090626397a079c84d01e5129e7628bd6815f06b405744a5836a08e224cc69f07be181a177c2ef093236441f78e6489330fd41f38d92848f2a9412389d48927177c5dd4435806a10d2129c0170056022c3e282528917122c2498b80892f343461f4493870e0e2c5b0448b87120e2c5a2440b8a1614442058ee910c90c463398310890f178c4a9446581c209ea221d00f176d10fe2a38e5d024f) (ReplayFast.packedGroup 6 0x1d632e80750cea3b9a03ac523063e01f432e864105261d9c2df8c93095201d419f80ed023a1a4c328829901d607640f081df060a3f4c139407d9dea05e403e80b105ae0b5419f8bf10256035a0bdc2bd05e60a320bcc07d1945040e15e81d480fb05e40bd82d705b201f4042802d07220dc42828eb3072a18cc1cc865d095207440bf84cb020613a41bb8eab0381074616c807d02f60b5c2ba8d8f01620cfc5d78523032105e63198641038501f6058807d02f215ba03ec2d7067e41d40fe82d7067e41d416a82d900fa0dfc3e182bd072207520e0c41901fd01f619f84a90a4201f44119075102633ea0bdc2d7067e013a058c0b10952148c03a40b18c661cbc25480b1115615846a98d5f06e20be417681c109c102c619f80b109c233ec1ad841481631a5c33e82d7004a046419f817b030602c20bdc67d05ae009408c833f200205ec058c1c5127e02c40e841d583aa09da025c04b067e0c52179ceb308ca01ea14cce6f00590a4e5f4867d07c10746354827683830074727402f8012199a00dc2290d2e183c1798697044a117c19c81c104560d7c00d801d1cbd006e14c82fd044a05c42d380df0526074400d81331f021e8c275802e85e71a5c19c901b06cd0b8e6238c490d0d0b6e179843e858708b430542c1814603fa155d0130199042e08582ab12050afe73d810900ca079c3da42b58012198a155c2ab0172236c2f189068557242447f81310bd207f446d406180120a0438785e30bbe0aac076865f00b60ad447088db01ea01842d342b580b602e404e8903055e404c171890c855717842ef8009124223fc076813100b6079c83d42818c8e3c62054c64b0cc21e7c37f8c9f1fda14c44ad85f30be202a42a940b5864202d2048cf93012109be18e854084ab011c183424f8966108a107c0b90bfd03be22e80ee8327028c0b3ca65041e3c3c59a8b330c8e002433187970e2e41ec0f3819315760ad40b382410f55064e59a8b330c8e002433187a10e361e5c38b907b03ce2f841a3819304820a84510898e841f03b4501416d8bda21ca0a3c147097611ac0b641ab8d6e1d8416141a783fa28b20cbc1970006177c2f08a39017228420cbc18d12c1061625482aa82470c6403940cd832e03b44f3800902462a5c2f3820f12e21e5c3bd870f019a079c16e8617034d048e0918185106e06aa091c12300122a6432486630f2e1c3c3bd80ed13ce03340f382dd0c2e069c54b80b9035729cc2f08a9a819b03b44f380cd067606140d5848d0d6e1c3c032847f02120e0c73d41ab94e604c444540cd81da279c7878a9d0356033454b820f0f2e109c2f38971057a079c37e888c841f00246398a9e819b06147878a9d001203b44f38feb05b62a640f38649019906ae0c2881503560cd454b41ab8212061444a888c834f06142ce85e507063e6c53941859e1e001c137412392e2178c54d402984de00a44c6826f10f228d2014cf0f153a00241378a63153200a454282c1204500a61378f0f153a06ac40a81850052048a0cbcf0f153905466098d5507d2351a08bc8e712ce04444d8410b8bbe241a05bc5e70bbe239202dc8fd016e23e447a80a30216016a05bc8fd032e23b408b80b702a223ec47c88f501463fac209828082a323b41a78150832f000c7ee8352822f10b408b88f30146069a08bc42d11d623f423d819711ea001c34783e1083e23c2085c8fd016f3dc405b40d3821623b202dc8ef11e623c4209849f049e0954347811711ea0afc34783e3093e193c1c688ed0b3e3c6c2f586b7054e083c82e88a90f5e1ec439386ff0dd6155422a80d309021d2c7cb805a822f23c478d86b71db20e0c6ab85a711ee045c00184790bda083a12ac8fb04aa0a0647b80090a2a0d6212ac8fb11f223d447888831aad093e47788f1082623cc47586f50f3e093c78288fa849f1bd43d882a70bd6194c47b876f08f23c520a8c5e511e902de19188fa81470a0405180b702a20c0c15c40a3816e144c0a880a319f2066c64d8c98816f02dc34a80a3103502de34a824f062e15b423b82910bfa3e4c2c082211dba02da127c2550d2a02de12780b70a99095661b8006849f416c35d837482a320c4051c2550d2a028c2af824f0c1e00741168e5e81471d741ce863f0d2a3adc0a880a3189e18221cec6950d0a159c24a82819e1a001a12ac69518c60a042d38f93057a001c07a80911de1054631f86950ac60952035c41b00d501f603e815087370f4c32c84f3026a10f43188635082d02b675980ac86fb02e4184436d82d60cc2191c0030646002463987951d361e74379864700061eec1be85df11ea21e40fe8131012223dc47585ed1f4216dc1e3852707720db4478437d8aee15e447a887911ed045e307822f0b4240bc1be811686f710c420f42c389420b0a1bccf9117050656292833f013a06540af40178056005c104436d8f52035219ec5d91c010cee19d89a916f619a42f080b916810cee2f18b7a85d70cf417540318d8e00c20e9c0b10522074a194c0cf151d0c960048218863711440aa40398d6a1b8c01c430d98aa314c3434195832a09046d342af867e31cc4b287970f42069438b871b104a0d1c150816b132a3522005c2cf0cce002c40e82af0f410c260fe8130822b1bf408a8d48860b138418642e18a4a0cfc21c833a855f079c38d87d2855b0ab408482430e1a)))) (q (q (q (ReplayFast.packedGroup 6 0xafa087c007025104160048d8a820706dc45340ff9c962bd205bc9ab1f2202dc1fe40f7890a1d8c6ae8471031234d2006c1ef001900e6457803913f636d2075ce871d1613dc6fc40dd83ee028c06e854b017a097c0b240dd83fa169c19f81f70042059415e828d099e119c3f580dc81d317b470040e38556065a06dc64d02d9035e33982e106060da2063c10f173602e44dc85e31745015e76f80570d8207f456a405781ae0cec56e80570a5a2b4c33980db15b61b0456a82e10261015e06d82bd15b6031c56b8add0c9a035c19d80571d0617ac23c860a81b71b0456a8ad9034e321206bc0a30d85031e56c8c850bbe2622054c4e31501014602880a8817f01443c540b580a22ff2055c05101550036028800c8163014435140a780a21d0a041c0511f4d007e07688f90582020c0f687d51272007c3ef408381da020c04ac797005d020e38788f90bbe404c53440818bca2b1203fc5e3176501f603e8f0f177d01f603e89c70bc62ef203ec899176e02e444c8309176d01de03b826904d6336a03bccab04ca32b201cc8af05f609a47084033807200ca03ac0a3078501c603a89530bbe1784038894a80eb121c473407181722492035c109032901760d583010ee231ba028c05d0bbe01fc04088d500d6014202ec05100ba01fc04088d500d73c143cb87170662207a02ec051001201743c087990ccd0176038805d00ea01ac2c08f93029e0144004808301023db407b8e3c80eb0144038805d0cbe01d43088617056a1e5c38b888101020cb440b407580a201c402e8083010217742f58ffb11860a0403f80810e2e0cc440b4071810602043a888c30bc617843fb80b910cd01ae2f0885680a709b476d40519e1e2344787805100a61fca028cf0f00a1014e2ef88bb0172178443040518bc62342023c1ad1995009e250872c80370514039805100a6009c00d80230022082426c40279e4e05c46ab401b858e1a5c3048051058e054c02980730ce21a5c0a285f90c1e05c40718d57003608dc8338047002e412424a840104123b040138217053e18ac2a5850905b5006e02981450035014e02882c71051014616386970c120144163874f0d2e3cc2028c2c7028a01d41a282c70ce201cc02880532092010c0388145044a0b1c34b860f00fa01dc2008489092a01ac5588f49201101f6163874905961e4c6d984891561014e1638697028a01f40298cd480fb05141638075803608da038c219001239146dd8e391a7a09fc063897513b21c24383824d1fc61b8c0748e21044a084c70b405183b606c2025d02704f50086038804b004203b40f8880b0309008677a804b00420144033c6970e5d014633a8319047e1f1c0bb40218042012c038807d0cba12a43208051045a019c26386751c45019e028804b00ea01c4010822d012a19d402780090432182408a8066812b148c32e807d00e2012c77a805101620cfc0768bf1000208c43208271180e0edc05386410a46197403e807100963bd402880b1067e03b45f8800104e20edc6038231012a11a416682f105de03fa04ac6410a46197403e804b1dea02c419f80ed17e2000413883b71156126c04a810281630144010804b00e201f432e84a90c8202c42638675045a388a058c0510a46008477a804b00fa197419f84a90c8222ac2688415188242240c18001045a02c4138838101b6094a058c3b70eaa17f416140a7858a03fa028c04b00e212a42918fb90c82197403e8ef500a2075c01084c70b7e0dbc06b4067894e173c582405381c6183a028c25502ed013e68f82310855008602581fb009e190432e804b0952075c02880530042143a029c04f067e0144290807d0c82087c408860519f50146254807d0c82013c619865d00963bd4038833f05520ecc29184d3023a014467680ea809f013c317865d1a5e41647ac404f8cee12a41ea83d7099a3bd4027801d025e10aa027c4a9009619dc7dc8071076634bc3398ed5009e1524254804b0cee3ee4317807d0cba07240f884b4809f19d40fc828f052a3522025cef500e201f432e84a90c82013c0258023010a0dbc17f863a8097012c81d83910952150c35c811d005a0854254804b2076014c6a983cf07fe1292029c04b207601f432e84a900a60c3c27783cf07fe06d40b14053809640ec25485430722014c2738067060a02c415880a704661032058c4a90096014c35c903b0722150c08e802d0c82197438f81e11441019e17882e90685014e029804b00fa013c03885bf06de06140ef82bb1f61014e027804b0cba0cfc2548cf51a5e04141a080bf079e13a448a870a809f012c027862f03fd013e02584a90c821d1441081848097012c254804f026e0cfc0bd404f809612a42688071067e1b2c027817a8097012c058807d00ce16fc19f8071016a014c03e80670b7e02c42c48406816b080c2c540b180fa019c029865d0c82093a033c053067e0bcc03384a90cee1332033c33f19ea01c403e865d095213bc6af83710a4e11cc1ed83b3016219d433980671a5e10cc139829503f21522058c2b30b7d014e19f8cf500e201f432e84a90c82050481d805305e602c43b383b3005a07840af40b182ee0bc46974071816207f419f8cf500e205041cc85a680e301f405885bf05ca01c2058c62f0da501d6349807d0cba12a4320852300ea04fc48b80b506420c2c33a81dd0231) (ReplayFast.packedGroup 6 0xcc0978d17003a005c341863d0c82190c06f815d0462056403d8eb3002a012413d803b022e00c414b82588077005c341827b0d0218fc33d863d061a310c6228c4d1b52166413589d48067007434086830c82190c056401d981a007400f80331aa20fbc6b84033803a007c6068129008a007460680350d0218fc32083af088a0dc4236842d0a7a103c7d48cb5186a314401d803304fa02946504045802e33fa021c0170ee5007601a8d2d1ae2005c33d8609053a00740994035802e1efa018c01700ee309460e8263184100ae2d88218802f02cc018801f0056005c01a804308ea21b40228bff0c060392022c04300de08cc68980310166005c021823308ea21b401a8115003d010e01a8017005600c415e860300c630046a6822f00860112031c017006200d4301802b003e0fac0318c08806b00ac07040178056005c114822717f1005e01a8031016619ec24c8035002e00c400f863f0c7a02343fa82bd0432174c4e8408d8182023401580091825023601a802b006202cc340863d04320234061811c806b188430e85c3006a1702046c02b006218fc31e8641011900d6059803100561a0431f863d0c8208a41108c1718262fb4004803506aa02361d780bb17fd00d6004802b016600c43558c050c7e18f43b2825717fe2fcc2cc85db17ad00ae01580310d0202cc01a83550eca1aac223808d057a03f201ac63f057a2d7a015cd710062007c1f78d50802f00c400f80b30c7e188430e86410c8609840158017045e3ea41108ff107ba0492015c261005600d40738c0d01fb00c405980fd08da007c094cd4107ea35c207ec0e70062007c07e876d024b0544092873b180104961f383ef17fd03f661d8c2d07de2f92073c229046601bc30e86210b8e18f468e86030fea0c92037c229006202cc310861d0d4a0f7a01ac06f006a018e1198d12806b01bc01580350062007c0318c091a9a0fbc6b5406f805600d41308031003e010c3de806380621d94018820d003d010e01880b30d02010c03186ab0eca111a031c2331a1608cc018801f07d6347201ac031003e02cc340863f0c8230c401a8c2b075e0d542258c2d06e60fb41da804917c900d6018801f07e230ea015c035011a0984018801f01661a0431f864100c635c4015804506aa0ebc03780e502562ffa072c3f507e23022037c63f0c8200c434080b3011a098401a80631ae200ac0228355075e007c1198d0907e2359a022c01f0d0218fc3208d4d07e20fdc69c8045180100ae6a8828b006202cc3d2802b04b1018e018801f00de0fbc1f480631a8d01be03780e1982603061198d1c808b0ebc02280e700920d92037c031003e0f9c6a08063851600c432080e704b100d66758269196900c60188035003a3472018c0350112007404283e3044e08cc66b8c1319e200c461d403580c608cc60680351942049401a806f01661a04341814b029a03040c880fd18790306092803500de052c0598c6b0d021a0c320864301fa1392037c0e11ae1018e31e81251a3a00d405980c101ca018c1148e210252086403781548253002468e40e5824a038631e80e0818300d431e81251a3a02cc060806301c3002403840c181c2188430e8229208e2172031cc950d021a0c33d8bf90182053403182e2806b188430e80351a3a055407285a907a2342c2e385c1044208a42358471195e2fe468984351a1d03960728035024a18f468e800902aa114405e83e3043201bc7108221045232bc5fc82c702660714689854f06520e4a037c5b10b5e342c23a8d20806b04941ab893f044e188430e803501c2171c1e88458806b18f40978219044e153c119822d07c600d424a8135025201bc5f785b10b5e05040aa4129995216c42d78cb3025232ea037c0cf07261af436e806e826b33342d885af1a9a35b4094c29108ea17f2037c31b090500d61f18137182600d40aa82b7026611446b580cf00dd049609280090ead049631e863f057a2692060c0c118bd04561f88d0881c3188430e80bd03a502ce05986810c4a1a0c3208643043605bc77f905f02a903065fc814b192902ce31f8643057a02cc0448085003a204c65c8cf1187609a43f287f10ff21fbc2f68d78816702cc07081150c7a0adc11981491a3a342c71085b1064902ce08a863d025e04a410c813903ce08ec09282b70c46055405980c1197a0bc46994125822a18f40978129043204e415b813517de00d409281550183030423a8a24824b135c66287f507de180c66680cf049204946644135822a18f40978129043204e40f3823b05920adc2d8813505e234940a4c0c10ed505066008475182d04d631e812f043216bc2d88115059204a430e8625061e05046ac83a7026905060978129056e19ec0a080c10c0d050608a86250c3a04bc094830f0592188c1d384ec827304dc68b822d195216c42d78cb3197611d40aa4137997208b468e412f801235c2095c3f71a7d04a615e863f0c7a190c00e88130cae32e208ecbef180216cc60b4115844e345a087c20505d50176296805c80a314b402840558bbe07a200fcf0f003d014625085a4803f043c028801f03250146028800702cd01460878149047a177c59480ed000610b401787970d6e1c3c3bd8009013a0cfc0288b0f098604546c44051967a2124004802100aa04e40288b36823325940d284dc820b130c0828115897e)) (q (ReplayFast.packedGroup 6 0x1f3c541838b0f71001601787970d6e019400f873f0086015438b870f0012025405f81090bbe01ac54187cf000a0e0c3dc40bf805e1e5c02a80bf0129010e02a802f0f2e1c3c021871700d60252021c095005e010c010802b0bbe2a2c0548aae808700bc3cb86b700ca007c01590370085027e15e809e80cb015401787970ef6002404a80c900ca079c246847f07060f12064c09500aa00bc3cb8109017f1f3c21340b3805e1e8438d83470c1a380204ac4bd012902c632583cc815f11f404140958b1a0254387802f0bce03b44af85df1e7601244bb4097812e0802055c283010502a63ca8e9b111100fe1ae803b807e00ea039c26f01f500ee09081bb032e033477a833b007600bc3cb86b70e2e1c3c00481b9034a01cc2f385e5015202ac064806b0e522b1c08c8b5a81531c3c2cd80e280e706ec01f81a5037200f201fc1a51dea06e401f802f0f421c6c03980a906922be2054c1a5005e1e7c37f80091ede149c09f865d015101ce017879f0dfe06940048f6f0a4e04fc32e80730153332c065802a80e706e401781a50bce1e8438d80730692262a039c009034a3dbc293813f0cba032c01787970bca00ac0d587fc8087177c541403f805e1e8438d803e8077048400481b903763bd40d28685067e061c0be80730bce177c055804312fa257405487dd136624c40f5803a8157273c0208982808700bc3cf86ff0f2e1adc004804280e700bc3d0871b007e00bc3cf86ff0f2e1adc004803d008715647b784790a4e1404015852d01923c7c079403f8692015a01ecaeb00822f1a01ac03500e60d44697403586720aec33a87ed0c3e0d8a007c03d006a003a01ec03515ee2694072803f00e22a9416788bd008600ac6808b81004200f201fc035027a2bda01ac0e5006a2f6c55282cf007e2e7c202864f13421a3415087ad0e1e1c5c809832d03ce09041318a2113a900fe01f8bdb015e3cf201fcaa501ee269201ac9a5006a010c57b867317b60294057403597b62e7c01a8aa50c9e010c57b80ed148a0b3c01f868d0f5a1ecc38b871b065e0d240d280e6807f03b452282cf0c9e146427a88b70a4e14ec055870f0e2e0b7c16e832d065e03c401f81cb02d605cc28586e5093a02c43c6857f17ad02ae29d853900862bdc2a7864f01da291445b87210f5a0d241a3868b01a20a0c05f80ab028a1b9c06c8711022202cc5c040d9834a149c1b580ed148a146427a816b03320cac0c79029067e091a01ac04301b22bda007caf7001e2bdc34c83390a3e00d42788247063218cc4df8cde815f0f0c0108aa50cba2f1404e82ad148a0b54090810f129603f4057802b08f219cc258808102360ccc0ec80a681b32f145cf87150f661c6c06c8ef9129503665e28b9f0e2a1ecc38d87ad0e2e1c3c0908a45068e0d240d281af154a07343d5901301ce098c01589d5067e2e7c2518bc50e2a1eb43b0853109f63a440b580d90a463bda06ccbc5173e1c543d886ff0f5a1adc2988b8109b61bd408984c101b2154a059cbdb198e164c0848a4501661c341218aa48167164c5228fd901662e7c1c78aa502d60732059ce9b198e193c0598181023d03f602e8b8081ef0ab403a40e7954a1c3c1218519021205ac45389a481cb03b452240e18f2e1e543b08e9b1d26175c15340318062007a06fc4c9081d030e1b580ee80d7404c12181e700d5030632f8244802b005407b40bb802a050a059c015062102b600a8312814f00541e44019802a0062052c0150385028600a86da811b00547534081802a201203fc0150e8901f600a81e080ef0054302406f802a075a01ec319007a19cc2a381271a35017e3cd85450f09011605080c8808700541114035802a055a018c1f31cbd00ae787807d0086178c021803100be00d454880b9005500d602f8031006a00bc3cb870f00de404c12181e702120194098804480df017c0768031008628cc05c8f9e80bf177c02140318062260401a800912ca00bc3d0871b068e03443f187951d363c740ce8e010506010c2f780828087010c01a802f0f421c6c3ca8e9b0f3a1bcc3cb87170e1e0024323803115d22a4c4e18965068e380478e819d05460a9423180ed00be000c13190128093404c16780328087010c5d980490a4600c47d780ed15d20cfc549825b0005012600a80490fb6070c021806f176603b401a802f0f2e1adc387877b00122794066810514f901be0218fb68093010c03780ed0091017e19683310c2e0b4c16881730dd21b9c36b80a7015617d402f85b880df0cfc01a802f0f2e1c3c809824303ce04240328031006a018c0408ae680c700bc3cb87170e1e002432381190cfa06fa024c043006a00240188a3313e60abc507404386fa00d201dcc730f421c6c3ca8e9b0f2e1c5c0e68be112ca3c741a38e0103420a1c0688463128900c603e80ed006200ec5198a910086011601a8009176631cc5cb907b0f2e04240f38717032a2d3a021c03100762704018807f007712f401a4031806a01f4004816100620a6c00381e70aba41ec3a04031806a05840768030806b00d45a985e1177500d62498bb501722712019c7a10e361e5c38b8349068e20e419640319f4a000a015c5e114e1007645687fd16c5005e0768a46802b010c0978d17003a00541158016802b005400e84010069005e6688d710c42187431e8d510b8e00aa00acd17063a) (ReplayFast.packedGroup 6 0x16e40aa8289046a082c18e8f51017602d46f54033803a003400d8001072a118432d8627006617ac84f87e500721a5424783750f6e005201cc01b0cba009400f8005007200ec1df8e01174100ee0048e808073196c32e8025003a00140638bd5107e2f02019c005004a003400d801d00020e54230865b0cba00bc3ca8e9b18f200cc063803797aa1c545e040338036197401980250012007c00280371caa0efc5d085ed173900de00f82f518f500ce0048e8e8003003400e839f003a00cc000883b082200ea000c001001a320425684ab003a148c01b80391bd100ee0068c81095600ac24e8025000a00bc3cb876100b213e201cc01d001a062c3364037803a0034291803700363204318803901360d3410a8077047208dc18e8eb2807300346408523003a12b42558de8806700345ab801d0036007c24782f70d7e3acc35582c4804f344400e4001803a00342918037004e00042568c80804f079c00bc025000a00bc3cb870f01da005a012c01d001a197c4118244803b009c0128303001a12ac339801b0a4603b40198021057a02640528c810d9603bc2a580bd04be28840f3801c80672d7c013c025001a33e406040258036197c003802b001a00bc00880ed000a2d7c509802101f200942f08af500922a8a012c02f000a02a45a440238012013a00dc01101da0014006801b05ca0cfc08085230012199c3cb806714261c3c38b80948037006c128800c80370034080849700450046008831901da001400d813d0075004600880238182003200bc06520263cea008c319002e00340768005004602240088085092e208c10487e9058e00e200bc063001b00341be8024801b00340138005002e24343e480331299005e00b8f91007a009c0128017000a015c19f851f150200bc3cb87a10a3a1c6c6c0403d807a005c0028378807b00340138017007a3b4c7c88086807b0034013802501da149404e82bd1a921bf41d08c411ed900ee4a680611291009e0918024801b00941be8027004a005c002833f005e1e5c3878717008a0104084800d013a232c03581a5037200ec01e84df150d0036013802f0f2e1adc387831d004a005c006803f0982186402382dc807f003403c80270082042418e803f02d1011e15e81e71a8500fe006803f008a00bc3cf86ff034a011c017879f0dfe00142f084370ab22f0a023c00516c6027c5aa400d804e007c0238041005e1e5418e800500aa0e1c006864716c501561d78e50801b00141c38a75002e044c086802504c200141c28387097e21542a881cf0019011e01787970d6e1c3c00b800505ba404c30c84c1070e29d2022c31d004a34640524027804a0df40028b8310e2009c56a80338012191c01282611c023cac14286ad08c606740234027804a0cdc173833b004e00ec8224027800a2e0c6e68b72804b002400b802f0f2e1c3c35b805b004e079c019802507061592019c02f0f2e1c3c01381e700b6005c809865f1f22042a012c02f0f2e1c3c00b802703ce404c019805b0cbe355c0038741004a123403980790a35009e01985a700b6009c01787970d6e005c1c18f65088201141d68061126d011601981310122016c1c180450056145c01787970d6e130424e819b072e0eac7c9808100be056c30d402780aa016c017879f0dfe1e5c3b08033002e197c4f08f910762031404185e3139e1fe447484c301aa13840848107000e03d40d9802b137a009a041c01700b63e441d6895480b7016c7c189b280b700bc01980170cbe016c2f18877033e015c0248a8280b730a4019865f135e220407489ac80ab028c01940498f2e1c3c0244033805e1e5c38b870f000a005c05b903f00ca04f480982cf0422015401940418986005e0768005002e028c02082bd1f5a083c5094041802e028c0768f3a802f03b400b813d00b60c6400d401781da001400b89e901da0df400185e312ad005e07680050082005c1be8968808303b4002804113ee0df40c689588083191c0768197000a37343328f2b1326010470087970f42149c29a8533005606bc38b871b113614641b583470506022c4008a2701061404133836c8117197c15c8006810f001402b85031255009632f8007005e1e5c35b8009010e008c00880250116112424b86cf01ba42c4075802a81571054122409f993e2d2204ac0f9023203fa047c02f0f2a3a6c3cb87170e1e03b4002806b148e1c54513401d80120014509801d20f6019e1b08aa280cb0c9c5514055867a0cb2021c695016500162f280550086001404a833f0042023c031800915a22b0c5658c730f2a3a6c03285f7158e14c430a8acc80cb19cc566802b0a6e1852031c03500cd015600287fd001231cc3d0871b0f2a3a6c0028043012a008413085df10b62d2c78e8349068e380429d8539008f0344055404381da010c017879703ce17942ef870f000a000c8098a788087010c002858d075e002473c8047000a010c00f83890bbe2d0a023c58d0012010c00283af18fa007a021c095000a0cfc25e80ed013e3eb402180570bca28345a3806314dd010e00284bd01da00bc3cf86ff0f2e1adc2f280470056340c02185df0222248a023c005012a12f4076833f0a32177c01787970e2e1c3c0048a7900062b3408c8b6a808728640cb80d3008e27ba002c065003e015401787970e2e1c3c0048095000a177c0358a8b0042))) (q (q (ReplayFast.packedGroup 5 0x352413c822f045a00c2000c01d000a0004011855680030014019801d001a00041ca83a9004a006c004807d01be1352004c08909fd00160058033003a003400083950752007c2708015000a09740ed8f4d03c634bc18785bf0031001600b8025005e1e5c38780ed000a0024084824320810026005800d192e004405e801d00020e5400487a7198e434c0158ca70a9a03aa00ac09300190046006801d00020ea41ca801f09c2005c005802f0f2e1c3c29180112026090c0f381090fae1a5410a821d03ca18bc63c90c50029004600e848f004a0044076800513ee010c523401f804e002a00bc025000a0192005c00b0bc6009400280171146007c4e440178052005c2938025000a00bc3ca8e9b1e3a275c012801d001a00840474029804a0044006800512e60cfc20a801f803a027419f800d004200041d4839509c2005c01982bd0a8e1bf40258673079605d4050400b80220094002801d001203b457a8003003e274c0058aa2803f009400280ed0006004457a8aa3025a2f6200bc011004a001400e800d005e1e8438d8037005a008429f8017003e2bd45e189d300a6252200fc5e300360094002800d003a00dc016853f004200a40158011005e1e8438d879f0dfe1e5c38b8009003e03b44b187e7130a27244e88973037a19241678de30ab20d2c125852b0a5e02ba014c0290066003400e80010752009401787970e2e148c07680050ce612ac19580c302d601bc05382750066003400e84ab0ce6148c00083a9018601bc0538025000a019400e800d095600dc29f803300020ea43398523018601bc053832b02d6009400280ed00763cec2f1871913ad00ee0088025000a00bc3d0871b0f2e1c5c38780ed15ea000c5e189d31292404c61382631db500de006801d00020ea429180370ce612ac03f80c2806f00340168021002e079c77a801b043600740008395075205bc653809700f608e41508025005e1e8438d8011068e0842016c02900220094002801d001203b45708a27173a178c4db800b150d00a6006802d003a00041d4802f0f2a148c01480370b1200ec82880c3005500ee2b98025005e1e540768005118a291c1dd80b100730dac0154037801a006c26b801d00020e540fa4029801a006c01684d7003a00041ca81f5005a0094002800d003a00041d4801b005e20645538aa307760dac01580e1005100b6012802f0f2a3a6c002803709ae006c0009069003e0efc73f800d0036007400083a9072a148c017879d0dda0e0c00f800907f211e401284d720d20efc40884e107f6033c03680690c96001401986f300b2115c255836b03464204056802d0ae6077c20e81c71122) (ReplayFast.packedGroup 4 0x51c005400d8016000a002c003000a002e2ef8000800b051c19f80aa80070014001801f04890016006802d000a002c012800f003100362f28000800b000c00f82450009000e006801f000600ac00980050012145c00c8007110203d427e88df091a00ec227858503ce013432681a906d6149c34687ad0e1e404c0f44013800600ac0058025003e146419f80d7006e006412d81e88007003402180210046000c002805d006d000e0f4800303ee003427a8043006a008401184a10016009400f80dd00320b3c68082ad000e00f401682070276004c022803b07360dec00e40458c9a266451587ac800700340218021004600240768003000e220400c84fd00760b3c2b9864d00a1010e02180a30009010e00c800b004a00fc007c2ad03d10006000800e808300047bd403f800201d201ec00100e100ee0008218806f00041e1403580021e3a019c00110c500c60008b44805f000450b402d80022da2014c001159d009e0008b58804b000457d402380022e22010c0011799007e00088d2803b00045d3401b80022db200cc0011559005e0008a7a802b00044bc40118002259a006c00117c5002e000800b0d2e051c01a808d0785002e00089a500021a5c003877d1de100260008ef0800b2694000c01d00360034291800500420cfc04e83550002)) (q (ReplayFast.packedGroup 3 0xc01b85e10066037401c83688003002c0078001003a005a000c00f0002007400d40018002003c00e80308003003c000801d007e009a000c007000200742968029024200f40d68efd2039001e01b82cf1a0200f4250804500763e4c2c08d57029e000c0f383830bc200440038fdb098a00cc1f2816b0212040a007c00d0032003c00980b90081003e05c800f0029004e07a88810006169c01d81e701b5004600e8525003603b400080370a4a005c00885230062128428f8027008a004c01d401d8bc2000a00cc0ed0001004e43c80088023146401540018006178c2f085df002200bc05c8000801f178c001400b8006) (ReplayFast.packedGroup 0 0xf0f001a028c0008005001a00047ee80088003003c004800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26256 : (runProg 6 (evenMask 217) (s26256,get4 s26256 0) p26256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h44 h46 h54 h64 h78 h79 h84 h91 h93 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s26256 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4289,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),Z5356,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1851,Z6002,Z1851,Z1851⟩,⟨(R u120 Z2913 120),(R Z7450 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4598,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5545 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z6268,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3205 126),(R (R (R Z7828 u44 44) u108 108) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4817 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1386 91),Z5658,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2321 u61 61),(R (R Z6520 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3519⟩,⟨⟨(R u78 Z684 78),Z5239,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1704 65),Z5777,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R (R Z6775 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4416 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),(R Z5378 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1918 u117 117),Z6054,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2951 121),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4651,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R Z5572 u93 93),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R (R Z6334 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3320⟩,⟨⟨(R u78 Z478 78),Z4853,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1430 91),Z5680,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2391 126),(R Z6566 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3615⟩,⟨⟨(R u7 Z720 7),Z5263,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R Z5806 u127 127),Z1752,Z1752⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6874 u44 44) u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4491,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5403,Z1023,Z1023⟩,⟨Z1957,Z6112,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,(R Z4690 u127 127),Z334,Z334⟩,⟨(R u120 Z1223 120),(R Z5597 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6412 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u91 Z535 91),Z4883,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1584 91),Z5710,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2429,(R (R Z6614 u44 44) u108 108),Z2429,Z2429⟩,Z3668⟩,⟨⟨(R u78 Z800 78),Z5286,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1779,Z5838,Z1779,Z1779⟩,⟨(R Z2660 u116 116),(R (R (R Z7032 u44 44) u108 108) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4547,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5524 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z6196 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z7765 u28 28) u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4778,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5619,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),(R Z6460 u31 31),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3437⟩,⟨⟨(R Z594 u108 108),Z5201,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1655,Z5741,Z1655,Z1655⟩,⟨Z2490,Z6664,Z2490,Z2490⟩,Z3735⟩,⟨⟨(R u65 Z854 65),(R (R Z5309 u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,(R Z5868 u127 127),Z1817,Z1817⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7254 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4300 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,Z5361,Z915,Z915⟩,⟨(R Z1867 u116 116),Z6010,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z7483 u44 44) u108 108),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4614,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5554 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2062 120),Z6284,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7844 u44 44) u108 108) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R Z4824 u93 93),Z440,Z440⟩,⟨(R u91 Z1390 91),Z5665,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,(R Z6538 u28 28),Z2342,Z2342⟩,Z3547⟩,⟨⟨(R u78 Z693 78),(R Z5243 u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1724,(R Z5784 u117 117),Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R (R Z6825 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4442,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),Z5385,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1922 u117 117),(R Z6068 u31 31),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2955 121),(R (R (R Z7601 u31 31) u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4655,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5577 u93 93) u117 117),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2112 121),Z6350,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3325⟩,⟨⟨(R u78 Z483 78),Z4861,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1438 84),(R Z5689 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2402,(R Z6580 u31 31),Z2402,Z2402⟩,Z3620⟩,⟨⟨Z768,Z5270,Z768,Z768⟩,⟨Z1756,(R (R Z5813 u117 117) u127 127),Z1756,Z1756⟩,⟨Z2613,(R (R Z6897 u44 44) u108 108),Z2613,Z2613⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4497 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1034,(R Z5408 u117 117),Z1034,Z1034⟩,⟨(R Z1973 u118 118),(R Z6132 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3020 57),(R (R Z7714 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4702,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5602,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2171,Z6426,Z2171,Z2171⟩,Z3385⟩,⟨⟨Z548,(R Z4890 u117 117),Z548,Z548⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5719,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6624 u116 116),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3690⟩,⟨⟨(R u1 Z814 1),Z5292,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z5845,Z1791,Z1791⟩,⟨(R Z2664 u116 116),(R (R (R Z7133 u28 28) u44 44) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4025⟩⟩,⟨⟨⟨Z141,Z4554,Z141,Z141⟩,⟨Z1082,(R (R Z5528 u93 93) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z6216,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7774 u31 31) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4783 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1338,(R Z5628 u117 117),Z1338,Z1338⟩,⟨(R Z2236 u108 108),Z6476,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3447⟩,⟨⟨(R Z598 u108 108),(R Z5207 u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1659,(R Z5748 u117 117),Z1659,Z1659⟩,⟨(R Z2502 u108 108),Z6680,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3741⟩,⟨⟨Z869,(R Z5334 u93 93),Z869,Z869⟩,⟨Z1822,Z5968,Z1822,Z1822⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7265,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4392 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5366,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1871,Z6020,Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z7512 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4631,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1165 71),(R Z5560 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z6304,Z2071,Z2071⟩,(R u126 Z3302 126)⟩,⟨⟨Z456,Z4839,Z456,Z456⟩,⟨(R u91 Z1421 91),Z5670,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2347,(R Z6548 u28 28),Z2347,Z2347⟩,Z3566⟩,⟨⟨(R u78 Z701 78),Z5253,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1740,Z5794,Z1740,Z1740⟩,⟨Z2564,(R Z6848 u31 31),Z2564,Z2564⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4466 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),Z5390,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u54 Z1927 54),Z6082,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2959 121),(R (R (R Z7628 u44 44) u108 108) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4674,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),(R (R Z5586 u93 93) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2121 121),(R Z6368 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3341⟩,⟨⟨Z493,Z4868,Z493,Z493⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5694 u117 117),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2407,(R Z6592 u31 31),Z2407,Z2407⟩,Z3644⟩,⟨⟨(R Z779 u14 14),Z5275,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1760,Z5823,Z1760,Z1760⟩,⟨Z2623,(R Z6972 u28 28),Z2623,Z2623⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4510 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R (R Z5414 u117 117) u127 127),Z1046,Z1046⟩,⟨Z1977,(R (R Z6154 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4715 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1253 57),(R Z5607 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2186 u108 108),(R (R Z6434 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3413⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4897 u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1638,(R Z5728 u117 117),Z1638,Z1638⟩,⟨Z2463,(R (R Z6638 u44 44) u108 108),Z2463,Z2463⟩,Z3708⟩,⟨⟨(R u1 Z823 1),Z5298,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R Z5852 u127 127),Z1797,Z1797⟩,⟨Z2674,(R (R Z7163 u44 44) u108 108),Z2674,Z2674⟩,Z4042⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4565,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1105,(R Z5534 u93 93),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6236,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R (R Z7791 u31 31) u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4790,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1373 91),(R Z5637 u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2240 u108 108),(R Z6486 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3472⟩,⟨⟨Z618,(R Z5228 u93 93),Z618,Z618⟩,⟨(R u65 Z1689 65),Z5754,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u108 108),(R (R (R Z6694 u44 44) u108 108) u116 116),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3759⟩,⟨⟨(R u84 Z891 84),Z5343,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1830,Z5980,Z1830,Z1830⟩,⟨Z2842,(R (R Z7287 u44 44) u108 108),Z2842,Z2842⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4400 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5372 u127 127),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1894,Z6032,Z1894,Z1894⟩,⟨(R u57 Z2947 57),(R (R Z7548 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4646 u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1172 71),(R Z5567 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2076 120),(R Z6316 u31 31),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 Z3306 126)⟩,⟨⟨Z470,Z4843,Z470,Z470⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5675,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R (R Z6556 u28 28) u44 44) u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3593⟩,⟨⟨(R u7 Z707 7),Z5259,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,Z5800,Z1746,Z1746⟩,⟨Z2576,(R (R Z6854 u31 31) u116 116),Z2576,Z2576⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4478,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5397,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1946 u46 46),Z6092,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2963 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4686,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1217 120),Z5591,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2128 121),(R Z6394 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨(R Z519 u27 27),Z4874,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5701 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2418,Z6602,Z2418,Z2418⟩,Z3651⟩,⟨⟨(R u78 Z796 78),Z5280,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1765,(R Z5828 u117 117),Z1765,Z1765⟩,⟨Z2637,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2637,Z2637⟩,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4535,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5515 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),Z6176,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4768,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5613 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2202,Z6446,Z2202,Z2202⟩,Z3427⟩,⟨⟨Z583,Z5195,Z583,Z583⟩,⟨Z1651,Z5736,Z1651,Z1651⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6650,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3716⟩,⟨⟨(R u65 Z847 65),(R Z5303 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1813,(R (R Z5859 u117 117) u127 127),Z1813,Z1813⟩,⟨(R u54 Z2723 54),(R Z7217 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4210⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4582,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1127 u118 118),(R (R Z5538 u93 93) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2030,Z6252,Z2030,Z2030⟩,⟨(R u126 Z3199 126),(R (R (R Z7813 u44 44) u108 108) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4795 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1379 91),(R Z5642 u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6500 u31 31),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R u78 Z679 78),(R Z5233 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1698 65),Z5768,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R Z6710 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3764⟩,⟨⟨(R u84 Z901 84),Z5347,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1839 u44 44),(R Z5990 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2857 120),(R (R (R Z7393 u44 44) u108 108) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4252 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4294,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),Z5357,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1857,Z6004,Z1857,Z1857⟩,⟨(R u120 Z2914 120),(R (R (R Z7457 u31 31) u44 44) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4602,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z6272,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3206 126),(R (R Z7829 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4820 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1387 91),(R Z5659 u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2334,Z6524,Z2334,Z2334⟩,Z3521⟩,⟨⟨(R u78 Z689 78),Z5240,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1712,(R Z5778 u127 127),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R (R Z6789 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4418 u93 93) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),(R Z5381 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1919,Z6056,Z1919,Z1919⟩,⟨(R u121 Z2952 121),(R Z7594 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4652,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1184,(R (R Z5573 u93 93) u117 117),Z1184,Z1184⟩,⟨(R u57 Z2095 57),(R (R Z6336 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321⟩,⟨⟨(R u78 Z479 78),(R Z4855 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1431 84),Z5681,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6572 u31 31),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3616⟩,⟨⟨(R u7 Z723 7),(R Z5264 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,(R Z5807 u117 117),Z1753,Z1753⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z6878 u44 44) u108 108),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4493,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R Z5404 u117 117),Z1025,Z1025⟩,⟨Z1961,Z6114,Z1961,Z1961⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7694 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4691 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),Z5599,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6416 u31 31),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R Z541 u79 79),Z4884,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5713 u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2432,(R (R Z6616 u44 44) u108 108),Z2432,Z2432⟩,Z3670⟩,⟨⟨Z803,(R Z5288 u117 117),Z803,Z803⟩,⟨Z1787,(R Z5839 u117 117),Z1787,Z1787⟩,⟨(R Z2661 u116 116),(R (R Z7049 u44 44) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4548,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5525 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z6200 u31 31),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7768 u28 28) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4779,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1326,Z5620,Z1326,Z1326⟩,⟨(R Z2214 u44 44),Z6464,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3443⟩,⟨⟨(R Z595 u108 108),Z5202,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1656,(R Z5742 u127 127),Z1656,Z1656⟩,⟨Z2495,(R Z6668 u116 116),Z2495,Z2495⟩,Z3737⟩,⟨⟨(R u65 Z856 65),(R Z5312 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R (R Z5871 u117 117) u127 127),Z1818,Z1818⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7258 u31 31),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4308,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5362 u127 127),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6012,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R (R Z7484 u44 44) u108 108) u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4618 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5555 u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2064 120),(R Z6288 u116 116),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z7849 u44 44) u108 108) u116 116),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z443,Z4826,Z443,Z443⟩,⟨(R u91 Z1391 91),Z5666,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2344,(R Z6542 u28 28),Z2344,Z2344⟩,Z3550⟩,⟨⟨(R u78 Z695 78),(R Z5246 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1726,(R (R Z5785 u117 117) u127 127),Z1726,Z1726⟩,⟨(R Z2556 u117 117),(R (R Z6835 u44 44) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4450,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),(R Z5386 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1923 u117 117),Z6070,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2956 121),(R Z7602 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4666,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5580 u93 93) u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2115 121),Z6354,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326⟩,⟨⟨(R u78 Z484 78),Z4862,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1440 84),Z5691,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2403,(R Z6584 u31 31),Z2403,Z2403⟩,Z3633⟩,⟨⟨Z775,Z5271,Z775,Z775⟩,⟨Z1757,(R Z5816 u127 127),Z1757,Z1757⟩,⟨Z2616,Z6910,Z2616,Z2616⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4498 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z5410,Z1038,Z1038⟩,⟨(R Z1974 u118 118),(R Z6136 u31 31),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3021 57),(R (R (R Z7728 u44 44) u108 108) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4703,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1228 120),Z5603,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2180,Z6428,Z2180,Z2180⟩,Z3386⟩,⟨⟨Z551,Z4892,Z551,Z551⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5721 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6632,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3691⟩,⟨⟨(R u1 Z817 1),(R Z5294 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,(R Z5846 u127 127),Z1793,Z1793⟩,⟨Z2665,(R (R (R Z7141 u31 31) u44 44) u108 108),Z2665,Z2665⟩,Z4026⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4561,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,(R Z5530 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R (R Z6218 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3119 u116 116),(R (R (R Z7778 u31 31) u44 44) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z386,Z4787,Z386,Z386⟩,⟨Z1339,Z5632,Z1339,Z1339⟩,⟨(R Z2237 u108 108),(R (R Z6478 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3449⟩,⟨⟨Z599,(R Z5224 u93 93),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z5749 u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u108 108),(R Z6682 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3754⟩,⟨⟨Z873,(R (R Z5336 u93 93) u117 117),Z873,Z873⟩,⟨Z1824,Z5972,Z1824,Z1824⟩,⟨Z2825,(R (R Z7274 u44 44) u108 108),Z2825,Z2825⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4394 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z943 u27 27),Z5367,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1879,(R Z6022 u116 116),Z1879,Z1879⟩,⟨(R u57 Z2940 57),(R (R Z7518 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z270,(R Z4634 u117 117),Z270,Z270⟩,⟨(R u71 Z1167 71),(R (R Z5562 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2072 120),Z6308,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u126 Z3303 126)⟩,⟨⟨Z460,Z4840,Z460,Z460⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5671 u127 127),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u126 Z2377 126),(R Z6550 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3570⟩,⟨⟨(R u78 Z702 78),(R Z5254 u117 117),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1741,Z5796,Z1741,Z1741⟩,⟨Z2570,(R Z6849 u31 31),Z2570,Z2570⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4470,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1013 84),Z5391,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,Z6084,Z1928,Z1928⟩,⟨(R u121 Z2960 121),(R Z7633 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4675,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,Z5588,Z1210,Z1210⟩,⟨(R u121 Z2123 121),Z6374,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3351⟩,⟨⟨(R Z514 u27 27),Z4869,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5696,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2409,(R (R Z6594 u31 31) u116 116),Z2409,Z2409⟩,Z3645⟩,⟨⟨(R Z780 u14 14),(R Z5276 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1761,(R Z5824 u117 117),Z1761,Z1761⟩,⟨Z2632,(R (R Z6978 u44 44) u108 108),Z2632,Z2632⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4518,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1047,(R Z5417 u127 127),Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R Z6162 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4716 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1254 57),Z5609,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2187,(R (R Z6436 u44 44) u108 108),Z2187,Z2187⟩,Z3422⟩,⟨⟨Z573,(R Z4899 u117 117),Z573,Z573⟩,⟨Z1640,Z5730,Z1640,Z1640⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6644,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R u1 Z825 1),(R Z5299 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1799,Z5855,Z1799,Z1799⟩,⟨Z2680,(R (R Z7167 u44 44) u108 108),Z2680,Z2680⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4570,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1124 u118 118),(R Z5535 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2021 71),Z6240,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7799 u44 44) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4792,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1374 91),Z5638,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2241,(R Z6488 u116 116),Z2241,Z2241⟩,Z3495⟩,⟨⟨(R Z621 u14 14),(R Z5229 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1692 65),Z5755,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R (R (R Z6696 u44 44) u108 108) u116 116),Z2507,Z2507⟩,Z3760⟩,⟨⟨(R u84 Z892 84),Z5344,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1831,Z5982,Z1831,Z1831⟩,⟨Z2843,(R (R (R Z7288 u44 44) u108 108) u116 116),Z2843,Z2843⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4403 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5375,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1895,Z6044,Z1895,Z1895⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7553 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4648 u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1174 71),(R (R Z5568 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,Z6324,Z2078,Z2078⟩,Z3317⟩,⟨⟨(R u78 Z472 78),Z4844,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1426 91),(R Z5676 u117 117),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 Z2386 126),(R Z6560 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3596⟩,⟨⟨(R u7 Z710 7),Z5260,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1749,Z5802,Z1749,Z1749⟩,⟨(R u54 Z2579 54),(R (R Z6859 u44 44) u108 108),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4486,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5398,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1951,(R Z6094 u116 116),Z1951,Z1951⟩,⟨(R u121 Z2964 121),(R (R Z7674 u44 44) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4687,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),Z5592,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2131,Z6398,Z2131,Z2131⟩,Z3357⟩,⟨⟨(R u91 Z522 91),(R Z4875 u127 127),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u126 Z1544 126),(R Z5703 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2420,Z6604,Z2420,Z2420⟩,Z3656⟩,⟨⟨(R u78 Z797 78),Z5283,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1770,(R Z5833 u117 117),Z1770,Z1770⟩,⟨Z2651,(R (R Z6999 u28 28) u116 116),Z2651,Z2651⟩,Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4537 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5516 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z6188,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4770 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,Z5615,Z1288,Z1288⟩,⟨Z2207,Z6450,Z2207,Z2207⟩,Z3428⟩,⟨⟨Z584,Z5197,Z584,Z584⟩,⟨Z1652,(R Z5737 u127 127),Z1652,Z1652⟩,⟨Z2482,Z6652,Z2482,Z2482⟩,Z3719⟩,⟨⟨(R u65 Z849 65),Z5305,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z5862 u127 127),Z1814,Z1814⟩,⟨Z2735,(R (R Z7223 u44 44) u108 108),Z2735,Z2735⟩,Z4212⟩⟩,⟨⟨⟨Z189,(R Z4586 u127 127),Z189,Z189⟩,⟨(R Z1128 u118 118),(R Z5540 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2041,(R Z6256 u28 28),Z2041,Z2041⟩,⟨(R u126 Z3200 126),(R (R Z7819 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4797,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1381 91),(R Z5648 u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6512,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3503⟩,⟨⟨(R u78 Z680 78),Z5236,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1700 65),(R Z5770 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),(R (R Z6727 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3776⟩,⟨⟨(R u84 Z902 84),(R Z5348 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1842 u44 44),(R Z5992 u28 28),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2858 120),(R (R Z7419 u44 44) u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4297 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,Z5358,Z907,Z907⟩,⟨(R (R Z1865 u108 108) u116 116),Z6006,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 Z2924 120),(R (R Z7470 u44 44) u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4603,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5552 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6276,Z2058,Z2058⟩,⟨(R u126 Z3209 126),(R (R Z7837 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4821 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1388 91),Z5661,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2336,(R Z6528 u116 116),Z2336,Z2336⟩,Z3545⟩,⟨⟨(R u78 Z690 78),Z5241,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1714,Z5781,Z1714,Z1714⟩,⟨(R u121 Z2542 121),(R (R Z6802 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),Z5382,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1920 u117 117),Z6058,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2953 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4653,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1196,(R Z5575 u93 93),Z1196,Z1196⟩,⟨(R u57 Z2097 57),Z6340,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3322⟩,⟨⟨Z480,Z4857,Z480,Z480⟩,⟨(R u84 Z1435 84),Z5687,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6574 u31 31),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3618⟩,⟨⟨Z758,Z5266,Z758,Z758⟩,⟨Z1754,(R Z5810 u127 127),Z1754,Z1754⟩,⟨(R Z2611 u118 118),(R (R (R Z6879 u44 44) u108 108) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4494,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,Z5406,Z1027,Z1027⟩,⟨Z1963,Z6126,Z1963,Z1963⟩,⟨Z3018,(R (R Z7695 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),(R Z4692 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),Z5600,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6422,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3382⟩,⟨⟨Z546,(R Z4888 u127 127),Z546,Z546⟩,⟨Z1606,Z5715,Z1606,Z1606⟩,⟨Z2438,Z6620,Z2438,Z2438⟩,Z3675⟩,⟨⟨(R Z809 u79 79),Z5290,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1788,Z5841,Z1788,Z1788⟩,⟨(R Z2662 u116 116),(R (R Z7078 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4550 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5526 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z6206,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7769 u31 31),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4780 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1336,(R Z5621 u117 117),Z1336,Z1336⟩,⟨Z2230,Z6468,Z2230,Z2230⟩,Z3445⟩,⟨⟨(R Z596 u108 108),(R Z5204 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1657,Z5745,Z1657,Z1657⟩,⟨Z2500,Z6672,Z2500,Z2500⟩,Z3738⟩,⟨⟨Z859,(R Z5332 u93 93),Z859,Z859⟩,⟨Z1819,Z5954,Z1819,Z1819⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R (R Z7261 u31 31) u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4310 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),Z5363,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z6014 u44 44) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7502 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z247,Z4622,Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z5557 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2068 120),Z6292,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z7850 u44 44) u108 108),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z450,Z4832,Z450,Z450⟩,⟨(R u91 Z1392 91),Z5667,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,(R Z6544 u28 28),Z2345,Z2345⟩,Z3563⟩,⟨⟨(R u78 Z699 78),Z5247,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1729,(R Z5788 u127 127),Z1729,Z1729⟩,⟨Z2560,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2560,Z2560⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4454 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1007 84),Z5388,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R (R Z7614 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4670 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5582 u93 93) u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),Z6358,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3333⟩,⟨⟨(R u78 Z485 78),Z4863,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5692 u127 127),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2404,(R (R (R Z6586 u31 31) u44 44) u108 108),Z2404,Z2404⟩,Z3641⟩,⟨⟨Z777,Z5272,Z777,Z777⟩,⟨Z1758,Z5817,Z1758,Z1758⟩,⟨Z2619,(R Z6949 u28 28),Z2619,Z2619⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4500 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,(R Z5411 u127 127),Z1041,Z1041⟩,⟨(R Z1975 u118 118),Z6138,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),(R (R (R (R Z7737 u28 28) u31 31) u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4706 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5604 u117 117),Z1235,Z1235⟩,⟨(R Z2183 u108 108),Z6430,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3388⟩,⟨⟨Z557,(R Z4893 u127 127),Z557,Z557⟩,⟨Z1633,Z5725,Z1633,Z1633⟩,⟨(R (R Z2453 u79 79) u127 127),Z6634,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3696⟩,⟨⟨(R u1 Z819 1),Z5296,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1794,(R Z5848 u117 117),Z1794,Z1794⟩,⟨Z2668,(R (R Z7154 u44 44) u108 108),Z2668,Z2668⟩,Z4027⟩⟩,⟨⟨⟨Z163,Z4562,Z163,Z163⟩,⟨(R u54 Z1089 54),(R (R Z5531 u93 93) u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2016 71),(R (R Z6220 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u108 108),(R (R Z7780 u31 31) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z387,Z4788,Z387,Z387⟩,⟨(R u91 Z1370 91),Z5633,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2238 u108 108),(R (R Z6480 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3469⟩,⟨⟨Z612,(R Z5225 u93 93),Z612,Z612⟩,⟨(R u1 Z1666 1),(R Z5752 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2504,Z6686,Z2504,Z2504⟩,Z3756⟩,⟨⟨Z882,Z5340,Z882,Z882⟩,⟨Z1825,Z5974,Z1825,Z1825⟩,⟨Z2836,Z7275,Z2836,Z2836⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4396 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5369 u117 117),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1885,(R Z6024 u116 116),Z1885,Z1885⟩,⟨(R u57 Z2941 57),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4636 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1169 71),(R (R Z5565 u93 93) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2073 120),(R Z6310 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R Z461 u14 14),Z4841,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1423 91),Z5673,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u126 Z2380 126),(R Z6552 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3589⟩,⟨⟨(R u78 Z703 78),(R Z5257 u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1743,Z5797,Z1743,Z1743⟩,⟨(R u54 Z2572 54),(R (R (R Z6852 u31 31) u44 44) u108 108),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4472,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),(R Z5393 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,(R (R Z6086 u44 44) u108 108),Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R (R Z7639 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4680 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1212 120),Z5589,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2125 121),(R (R Z6386 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3352⟩,⟨⟨Z515,Z4870,Z515,Z515⟩,⟨(R u126 Z1539 126),(R Z5697 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2411,(R (R Z6596 u31 31) u116 116),Z2411,Z2411⟩,Z3647⟩,⟨⟨(R Z782 u14 14),Z5277,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1762,Z5826,Z1762,Z1762⟩,⟨Z2633,(R Z6982 u28 28),Z2633,Z2633⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4529,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,(R Z5512 u93 93),Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R Z6164 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3047 121),(R (R Z7752 u28 28) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4719 u117 117) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5611,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2188 u108 108),Z6440,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3424⟩,⟨⟨Z574,(R (R Z4900 u117 117) u127 127),Z574,Z574⟩,⟨Z1644,Z5732,Z1644,Z1644⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6646 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R u65 Z843 65),Z5301,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R Z5856 u127 127),Z1805,Z1805⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R (R Z7168 u44 44) u108 108) u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4571,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1125 u118 118),(R Z5536 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2022 71),Z6244,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3195 126),(R (R Z7808 u44 44) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4793,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1376 91),(R Z5639 u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2295,Z6492,Z2295,Z2295⟩,Z3498⟩,⟨⟨(R u78 Z632 78),(R Z5230 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1694 65),Z5759,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R (R Z6700 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨(R u84 Z894 84),Z5345,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,Z5984,Z1834,Z1834⟩,⟨(R Z2848 u56 56),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4405 u93 93) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),Z5376,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1899,Z6046,Z1899,Z1899⟩,⟨(R u121 Z2949 121),(R (R (R Z7562 u44 44) u108 108) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4649,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1175 71),(R Z5570 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,Z3318⟩,⟨⟨(R u78 Z473 78),Z4847,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5678,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u126 Z2388 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3613⟩,⟨⟨(R u7 Z714 7),Z5261,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,(R Z5803 u117 117),Z1750,Z1750⟩,⟨(R Z2584 u58 58),(R (R Z6865 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4489,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5399 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1952,Z6102,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7676 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4688,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5593,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2136,Z6404,Z2136,Z2136⟩,Z3359⟩,⟨⟨Z523,Z4876,Z523,Z523⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z5704 u117 117) u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2423,Z6608,Z2423,Z2423⟩,Z3663⟩,⟨⟨(R u78 Z798 78),(R Z5284 u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1771,(R (R Z5834 u117 117) u127 127),Z1771,Z1771⟩,⟨Z2656,(R (R Z7018 u44 44) u108 108),Z2656,Z2656⟩,(R Z3994 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4540 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5517 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z6192,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u91 Z3060 91) 121),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4771,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5616 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),Z6452,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3430⟩,⟨⟨Z589,Z5198,Z589,Z589⟩,⟨Z1653,Z5738,Z1653,Z1653⟩,⟨Z2488,Z6656,Z2488,Z2488⟩,Z3722⟩,⟨⟨(R u65 Z851 65),(R Z5306 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R Z5864 u117 117),Z1815,Z1815⟩,⟨(R Z2745 u61 61),(R Z7250 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4213⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4590,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5543 u93 93),Z1129,Z1129⟩,⟨Z2048,(R Z6260 u31 31),Z2048,Z2048⟩,⟨(R u126 Z3202 126),(R (R Z7823 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4798 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),(R (R Z5649 u117 117) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6516,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3505⟩,⟨⟨(R u78 Z681 78),Z5237,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1701 65),Z5774,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),(R (R Z6744 u44 44) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3789⟩,⟨⟨(R u84 Z903 84),(R Z5351 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1845,(R Z5996 u31 31),Z1845,Z1845⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7440 u44 44) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4298 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5359 u117 117),Z909,Z909⟩,⟨(R Z1866 u108 108),Z6008,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R Z7475 u44 44) u108 108),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4608 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5553 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2059 120),(R (R Z6280 u44 44) u108 108),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R (R Z7838 u44 44) u108 108) u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z436,(R (R Z4822 u93 93) u117 117),Z436,Z436⟩,⟨(R u91 Z1389 91),Z5663,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2339,(R (R Z6536 u28 28) u31 31),Z2339,Z2339⟩,Z3546⟩,⟨⟨(R u78 Z692 78),Z5242,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1723,(R Z5782 u127 127),Z1723,Z1723⟩,⟨(R u121 Z2547 121),(R (R Z6814 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),Z5384,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1921 u117 117),Z6060,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2954 121),(R Z7596 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4654,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),(R (R Z5576 u93 93) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2099 57),Z6348,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3323⟩,⟨⟨Z481,Z4859,Z481,Z481⟩,⟨(R u84 Z1437 84),Z5688,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2401,(R Z6576 u31 31),Z2401,Z2401⟩,Z3619⟩,⟨⟨Z764,(R Z5267 u127 127),Z764,Z764⟩,⟨Z1755,(R Z5812 u117 117),Z1755,Z1755⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6880 u44 44) u108 108),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R Z5407 u127 127),Z1032,Z1032⟩,⟨(R Z1971 u118 118),(R Z6130 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3019 57),(R (R (R Z7701 u31 31) u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4695 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5601,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6424,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3384⟩,⟨⟨Z547,Z4889,Z547,Z547⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5716 u127 127),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6622 u116 116),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3689⟩,⟨⟨Z811,(R Z5291 u127 127),Z811,Z811⟩,⟨Z1790,(R Z5842 u127 127),Z1790,Z1790⟩,⟨(R Z2663 u116 116),(R (R Z7091 u44 44) u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4551 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u54 Z1080 54),(R Z5527 u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2010 71),Z6212,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z7772 u31 31) u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4782,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1337,Z5626,Z1337,Z1337⟩,⟨Z2233,Z6472,Z2233,Z2233⟩,Z3446⟩,⟨⟨(R Z597 u108 108),Z5206,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1658,(R Z5746 u127 127),Z1658,Z1658⟩,⟨(R Z2501 u108 108),(R (R Z6674 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3739⟩,⟨⟨Z864,(R Z5333 u93 93),Z864,Z864⟩,⟨Z1821,Z5964,Z1821,Z1821⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7262 u31 31),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4386 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5365,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z6016 u44 44) u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R (R Z7508 u44 44) u108 108),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z268 u14 14),Z4624,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1163 71),(R (R Z5558 u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2070 120),Z6300,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R (R Z7851 u44 44) u108 108) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z454,Z4833,Z454,Z454⟩,⟨(R u91 Z1393 91),(R Z5668 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2346,(R Z6546 u28 28),Z2346,Z2346⟩,Z3564⟩,⟨⟨(R u78 Z700 78),Z5252,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1735,Z5790,Z1735,Z1735⟩,⟨(R u54 Z2561 54),(R Z6845 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3837⟩⟩,⟨⟨⟨Z35,Z4462,Z35,Z35⟩,⟨(R u84 Z1008 84),(R Z5389 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,Z6076,Z1925,Z1925⟩,⟨(R u121 Z2958 121),(R (R Z7627 u44 44) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4672 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),(R Z6362 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337⟩,⟨⟨Z490,(R Z4864 u117 117),Z490,Z490⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5693,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2405,(R (R (R Z6588 u31 31) u44 44) u108 108),Z2405,Z2405⟩,Z3642⟩,⟨⟨Z778,(R Z5273 u117 117),Z778,Z778⟩,⟨Z1759,Z5821,Z1759,Z1759⟩,⟨Z2620,(R (R Z6955 u44 44) u108 108),Z2620,Z2620⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z5413 u117 117),Z1044,Z1044⟩,⟨(R Z1976 u118 118),Z6152,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3030 57),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4707 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5606,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u108 108),Z6432,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3412⟩,⟨⟨(R Z567 u28 28),Z4896,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1637,Z5726,Z1637,Z1637⟩,⟨Z2454,Z6636,Z2454,Z2454⟩,Z3707⟩,⟨⟨(R u1 Z821 1),(R Z5297 u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1796,(R (R Z5849 u117 117) u127 127),Z1796,Z1796⟩,⟨Z2669,(R (R Z7159 u44 44) u108 108),Z2669,Z2669⟩,Z4030⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4563,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1103,(R Z5532 u93 93),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z6224,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R (R Z7787 u31 31) u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4789,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1372 91),(R Z5634 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2239 u108 108),Z6484,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3471⟩,⟨⟨Z615,(R Z5226 u93 93),Z615,Z615⟩,⟨(R u1 Z1672 1),Z5753,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u108 108),Z6688,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3758⟩,⟨⟨(R Z887 u20 20),Z5341,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1828,Z5978,Z1828,Z1828⟩,⟨Z2839,(R Z7276 u116 116),Z2839,Z2839⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4399 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),Z5371,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,Z6026,Z1893,Z1893⟩,⟨(R u57 Z2946 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z288 78),Z4644,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1171 71),(R Z5566 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2075 120),(R Z6312 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u78 Z467 78),Z4842,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1424 91),Z5674,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u126 Z2382 126),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3591⟩,⟨⟨(R u78 Z704 78),Z5258,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1744,(R Z5798 u117 117),Z1744,Z1744⟩,⟨(R u54 Z2573 54),(R Z6853 u31 31),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4474,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5396 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u54 Z1936 54),(R (R Z6088 u44 44) u108 108),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2962 121),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4685,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5590,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2126 121),Z6392,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨(R Z517 u27 27),(R Z4872 u117 117),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u126 Z1541 126),(R Z5698 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2413,(R Z6600 u31 31),Z2413,Z2413⟩,Z3649⟩,⟨⟨(R u78 Z795 78),Z5279,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1764,(R Z5827 u127 127),Z1764,Z1764⟩,⟨Z2634,(R (R Z6988 u44 44) u108 108),Z2634,Z2634⟩,Z3939⟩⟩,⟨⟨⟨Z88,Z4531,Z88,Z88⟩,⟨(R Z1070 u93 93),(R Z5514 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),Z6172,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7753 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4730 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5612,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2189,(R Z6442 u116 116),Z2189,Z2189⟩,Z3425⟩,⟨⟨Z577,(R Z5194 u93 93),Z577,Z577⟩,⟨Z1649,(R Z5734 u117 117),Z1649,Z1649⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6648 u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3715⟩,⟨⟨(R u65 Z845 65),(R Z5302 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,(R Z5858 u117 117),Z1808,Z1808⟩,⟨(R u54 Z2722 54),(R (R Z7198 u44 44) u108 108),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4206⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4576 u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1126 u118 118),(R Z5537 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2023 71),Z6248,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3198 126),(R (R Z7812 u44 44) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4794,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1377 91),Z5641,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2310,(R Z6496 u28 28),Z2310,Z2310⟩,Z3500⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5231 u93 93) u117 117),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u65 Z1695 65),Z5761,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),(R Z6704 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨Z897,Z5346,Z897,Z897⟩,⟨Z1837,Z5988,Z1837,Z1837⟩,⟨(R Z2850 u56 56),(R (R (R Z7366 u31 31) u44 44) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4407 u93 93) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z961 91),Z5377,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1902,Z6052,Z1902,Z1902⟩,⟨(R u121 Z2950 121),(R Z7590 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z296,Z4650,Z296,Z296⟩,⟨Z1177,(R (R Z5571 u93 93) u127 127),Z1177,Z1177⟩,⟨(R u57 Z2086 57),Z6332,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3319⟩,⟨⟨(R u78 Z477 78),(R Z4848 u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5679 u127 127),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6564 u28 28) u116 116),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3614⟩,⟨⟨(R u7 Z716 7),Z5262,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,Z5805,Z1751,Z1751⟩,⟨Z2596,(R (R Z6870 u44 44) u108 108),Z2596,Z2596⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4490,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5402 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1954,Z6104,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7682 u44 44) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4689 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1222,(R Z5594 u117 117),Z1222,Z1222⟩,⟨Z2145,Z6408,Z2145,Z2145⟩,Z3372⟩,⟨⟨(R u91 Z529 91),(R Z4882 u127 127),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5707 u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2428,Z6610,Z2428,Z2428⟩,Z3666⟩,⟨⟨(R u78 Z799 78),Z5285,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1773,(R Z5837 u127 127),Z1773,Z1773⟩,⟨Z2658,(R (R Z7023 u44 44) u108 108),Z2658,Z2658⟩,Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5523 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z6194 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),Z4773,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5617,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),(R Z6456 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3434⟩,⟨⟨Z593,Z5200,Z593,Z593⟩,⟨Z1654,(R Z5739 u117 117),Z1654,Z1654⟩,⟨Z2489,(R (R Z6660 u44 44) u108 108),Z2489,Z2489⟩,Z3733⟩,⟨⟨(R u65 Z853 65),(R Z5308 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1816,(R (R Z5865 u117 117) u127 127),Z1816,Z1816⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4218⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4594,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5544 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6264,Z2052,Z2052⟩,⟨(R u126 Z3203 126),(R (R Z7827 u44 44) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4815 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1385 91),Z5657,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6518 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3517⟩,⟨⟨(R u78 Z683 78),Z5238,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1703 65),(R Z5775 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),(R (R Z6760 u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3794⟩,⟨⟨(R u84 Z904 84),Z5354,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1848,Z5998,Z1848,Z1848⟩,⟨(R u120 Z2912 120),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z4286⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26256 ok26256)
