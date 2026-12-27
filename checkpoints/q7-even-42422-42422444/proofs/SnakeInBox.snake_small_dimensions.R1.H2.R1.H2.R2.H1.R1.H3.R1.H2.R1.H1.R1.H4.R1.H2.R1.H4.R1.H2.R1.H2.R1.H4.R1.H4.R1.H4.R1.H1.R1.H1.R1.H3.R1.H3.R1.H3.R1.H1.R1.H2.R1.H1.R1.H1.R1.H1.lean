import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s40079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 1103496270666399806) (lf 57349)) (node (lf 53328528777241) (lf 8855247886883911794712) (lf 8781415882289246978086) (lf 53328528777241)) (node (lf 109964384813188) (lf 119858981978170) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906676909) (lf 131948912394324) (lf 15906676909) (lf 15906676909))) (node (node (lf 13490004101) (lf 85767544340491) (lf 7674521149379438624776) (lf 13490004101)) (node (lf 12282290339) (lf 100066027733020) (lf 12282290339) (lf 12282290339)) (node (lf 6375989323) (lf 1117024661198012528) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 1130511267736879112) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7674638256168252833928) (lf 12214919294) (lf 5903624713299868942348) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 1116992774689718316) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950489) (lf 1026926274868248640) (lf 16711950489) (lf 16711950489)) (node (lf 3326217) (lf 1130488178931875862) (lf 3326217) (lf 3326217))) (node (node (lf 10805780631) (lf 126450682986503) (lf 936830091722801172) (lf 10805780631)) (node (lf 2039961) (lf 100067638411316) (lf 2039961) (lf 2039961)) (node (lf 7181475939) (lf 123151745450060) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 1130500274499485732) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597573) (lf 3219847) (lf 134705073340486) (lf 1597573)) (node (lf 123708011454609) (lf 1080947480969297944) (lf 936845484885590064) (lf 123708011454609)) (node (lf 57729259987013) (lf 1080969475899916352) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192058031) (lf 8855464095949909688410) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 80999653353768227677749252) (lf 1035922481624170540) (lf 8191075019440519381000) (lf 80999653353768227677749252)) (node (lf 1450121) (lf 900805693018800156) (lf 1450121) (lf 1450121)) (node (lf 53331750395977) (lf 109959619084346) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161192) (lf 1130485979237498892) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1220629) (lf 7114014731) (lf 675616916899020812) (lf 1220629)) (node (lf 132504104607917) (lf 864785694911365164) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331803290) (lf 8265123235300205346880) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211543) (lf 1103496267982045206) (lf 3211543) (lf 3211543))) (node (node (lf 50029725442067) (lf 117656804900950) (lf 6125057705276382412822) (lf 50029725442067)) (node (lf 35738356244511) (lf 864790091615698996) (lf 35738356244511) (lf 35738356244511)) (node (lf 1603338648727093284) (lf 119855223881804) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260743) (lf 1130500274633703462) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 702645114081869848) (lf 1130534362313244752) (lf 4630585349)) (node (lf 15235063971) (lf 1035911484024717336) (lf 1071978764487606342) (lf 15235063971)) (node (lf 50033081294923) (lf 123157516910676) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192107217) (lf 1080989263351119972) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9961593097067841011718) (lf 963869285364187188) (lf 7010528434717234380808) (lf 9961593097067841011718)) (node (lf 26941055131685) (lf 85769021194268) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 136347495596090) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 69826438225983) (lf 1130514566540247052) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 810733705035423890) (lf 109960223162440) (lf 882782499758440460) (lf 810733705035423890)) (node (lf 12282388643) (lf 1116987273641558060) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701915) (lf 1080969472141819968) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 1130514567479771162) (lf 3277089) (lf 3277089))) (node (node (lf 2214830107) (lf 1080990361923141643) (lf 1071939182069088278) (lf 2214830107)) (node (lf 1441187619047604256) (lf 1080962874132234292) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798918) (lf 131948912394316) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539285) (lf 1130500274902138922) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 1080947482513244184) (lf 630578721601978376) (lf 13221798021)) (node (lf 15369281699) (lf 83571340296216) (lf 15369281699) (lf 15369281699)) (node (lf 119860392116362) (lf 119858982109274) (lf 119860392116362) (lf 119860392116362)) (node (lf 1666396739890462770) (lf 1130485978969063432) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731785) (lf 12214919252) (lf 7674728314962298044424) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 7379508371979579588652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65427317907527) (lf 1080989262411497530) (lf 65427317907527) (lf 65427317907527)) (node (lf 3252619) (lf 1130496974890811412) (lf 3252619) (lf 3252619))) (node (node (lf 963870385950048390) (lf 123154631229516) (lf 6272613642368306118676) (lf 963870385950048390)) (node (lf 16577388711) (lf 981879285223211052) (lf 16577388711) (lf 16577388711)) (node (lf 123160269373646) (lf 8855401035659521736776) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178801) (lf 1130511269347491872) (lf 3178801) (lf 3178801))) (node (node (lf 846764701413179532) (lf 8412417942723020161048) (lf 7674728328156437577760) (lf 846764701413179532)) (node (lf 15235326147) (lf 8855446060660679245876) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 119855223881812) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359079) (lf 134701986136112) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548869) (lf 3482023) (lf 138001460822078) (lf 548869)) (node (lf 53328528744465) (lf 864791194214334488) (lf 91266445000742) (lf 53328528744465)) (node (lf 125357748953220) (lf 12214681658) (lf 125357748953220) (lf 125357748953220)) (node (lf 69826572574827) (lf 131949851967572) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1138699) (lf 1026906486276390940) (lf 6272586614173472079880) (lf 1138699)) (node (lf 15503646887) (lf 85767007715356) (lf 15503646887) (lf 15503646887)) (node (lf 7449862223) (lf 105558753935418) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 1130514566271811592) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 5100748807) (lf 6493920523659648335884) (lf 1812127763)) (node (lf 1369155862660481040) (lf 94563100737580) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 136353804779672) (lf 1116998268757835840) (lf 136353804779672) (lf 136353804779672)) (node (lf 3260685) (lf 1130493676490096662) (lf 3260685) (lf 3260685))) (node (node (lf 88520954912905) (lf 131950455947348) (lf 999880488116797460) (lf 88520954912905)) (node (lf 32439015923739) (lf 1116992775226589236) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 131948912214092) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 134701180829732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3408255) (lf 134706147213382) (lf 1597575)) (node (lf 1008911880453030032) (lf 8855301930079440338968) (lf 936853181466984510) (lf 1008911880453030032)) (node (lf 57729259986953) (lf 12214501452) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957436039342) (lf 1080983764853407834) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 86321394720901) (lf 1116987274916986924) (lf 7453223270889304653832) (lf 86321394720901)) (node (lf 58827831861283) (lf 1008892084881031196) (lf 58827831861283) (lf 58827831861283)) (node (lf 101553310987325458780586000) (lf 125351037075514) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105593) (lf 1103472078054785036) (lf 2105593) (lf 2105593))) (node (node (lf 29139004497941) (lf 105562176585792) (lf 6272613637970259607564) (lf 29139004497941)) (node (lf 16174686353) (lf 8486403088396713525292) (lf 16174686353) (lf 16174686353)) (node (lf 745557) (lf 8855419045659984740416) (lf 745557) (lf 745557)) (node (lf 3326231) (lf 137998776467478) (lf 3326231) (lf 3326231))) (node (node (lf 85231410240267290920763402) (lf 1117012563684425818) (lf 8191102048734865047574) (lf 85231410240267290920763402)) (node (lf 1432179870104240158) (lf 900818887158333492) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1099008066820260004) (lf 1080987063388209228) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195211) (lf 134701315047462) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 100065759813656) (lf 134706147213416) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 8412679151501408124952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829174300739) (lf 131953610063956) (lf 58829174300739) (lf 58829174300739)) (node (lf 141303419117745) (lf 9150666050922397696102) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1695889) (lf 1116991672695062580) (lf 8191120055436793167880) (lf 1695889)) (node (lf 1351106279510458404) (lf 8412679153700431380508) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107619411) (lf 1008926169741606970) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884026638398) (lf 134699570495500) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1237015) (lf 1026930675263766600) (lf 6124994653782087483412) (lf 1237015)) (node (lf 29140480991253) (lf 1035922479140995116) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364451407) (lf 1035937872303718472) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309861) (lf 137999044902938) (lf 3309861) (lf 3309861))) (node (node (lf 2214830101) (lf 126452293746699) (lf 8191102050933888303130) (lf 2214830101)) (node (lf 106115691323553) (lf 1008905279020630068) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941351) (lf 131949851967564) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244383) (lf 1130514568553513002) (lf 3244383) (lf 3244383)))) (node (node (node (lf 188423) (lf 774704907143184412) (lf 666607516339306504) (lf 188423)) (node (lf 12148056197) (lf 774704901707366428) (lf 12148056197) (lf 12148056197)) (node (lf 44535388921869) (lf 1080987068085960800) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 1130491476527284232) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 125356540198919) (lf 909801896486158344) (lf 5436088337)) (node (lf 11879702695) (lf 8855247897879028072492) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 131948912394298) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3318163) (lf 1103489670777962516) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 131950455947340) (lf 720657311219318804) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 1035922479409578028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338129) (lf 8486529204579442917448) (lf 6510338129) (lf 6510338129)) (node (lf 3309873) (lf 1103496268653133856) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 9150287705672744402968) (lf 87967910117408) (lf 6375612447)) (node (lf 55530236715075) (lf 1026919679543509044) (lf 55530236715075) (lf 55530236715075)) (node (lf 66528037642313) (lf 1080987063388209236) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211625) (lf 1103496269726875696) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 1103496271069052996) (lf 286739)) (node (lf 87046201075363972919820304) (lf 1026920780799967256) (lf 792726999885283370) (lf 87046201075363972919820304)) (node (lf 56630687948871) (lf 900825490804768832) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324327) (lf 8855446079352376918102) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 614411) (lf 94567328596012) (lf 693629114103578632) (lf 614411)) (node (lf 1368229) (lf 864776895462899740) (lf 1368229) (lf 1368229)) (node (lf 14966972619) (lf 1035933474257109050) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 1130525561388253192) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 9060384826) (lf 7453151215494289850380) (lf 12013707411)) (node (lf 132503030849709) (lf 94565114003500) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376087627) (lf 1008911876090396736) (lf 6376087627) (lf 6376087627)) (node (lf 3211535) (lf 1130496975025029142) (lf 3211535) (lf 3211535))) (node (node (lf 1253525) (lf 136348770959444) (lf 693636810684973078) (lf 1253525)) (node (lf 1414162721943142426) (lf 1035926877187293236) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 1080981565829988428) (lf 15504007331) (lf 15504007331)) (node (lf 3473729) (lf 1130517866685792292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 83571943604235) (lf 1130525565817438282) (lf 1335443)) (node (lf 3422855203) (lf 8412616101106624823320) (lf 107759119417412) (lf 3422855203)) (node (lf 57729796874249) (lf 125356540198988) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913489) (lf 9150666047623862812768) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 702640716170477700) (lf 98965106671668) (lf 7010510420318724866056) (lf 702640716170477700)) (node (lf 10994736881380117200906) (lf 1080949679992700956) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 132505178595529) (lf 136347495530554) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056381) (lf 1103475376589717516) (lf 2056381) (lf 2056381))) (node (node (lf 46732801155093) (lf 963875882433953856) (lf 7010501415318493364236) (lf 46732801155093)) (node (lf 3959857203) (lf 900814491930394668) (lf 3959857203) (lf 3959857203)) (node (lf 794701) (lf 9150611986836148224064) (lf 794701) (lf 794701)) (node (lf 3195163) (lf 1130493676758532122) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 1035951068658057312) (lf 7674728322658879438870) (lf 120407060603027)) (node (lf 12886466742) (lf 9150485879449511854132) (lf 12886466742) (lf 12886466742)) (node (lf 1892455) (lf 125351439925324) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 1103496269055787046) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 83571944095768) (lf 5682227753418909384712) (lf 10000343173)) (node (lf 55528894341157) (lf 8855446045267516456984) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1026938374999277654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9445818464107209818288) (lf 131949851967594) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1695879) (lf 12214951994) (lf 7453277314084833198088) (lf 1695879)) (node (lf 95119232770189) (lf 1026906485403975708) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1080983764853276730) (lf 14430134419) (lf 14430134419)) (node (lf 17248952513) (lf 1130485979774369812) (lf 17248952513) (lf 17248952513))) (node (node (lf 84023517438318590189256710) (lf 5637767175) (lf 675621314945531924) (lf 84023517438318590189256710)) (node (lf 12148170901) (lf 94566456393772) (lf 12148170901) (lf 12148170901)) (node (lf 105785658228184424664121374) (lf 109959619117128) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 1103473178908606496) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 9329164394) (lf 6494001599448057430048) (lf 86322065875085)) (node (lf 17248559265) (lf 1080962874132299828) (lf 17248559265) (lf 17248559265)) (node (lf 135255434215590) (lf 1117010363385823316) (lf 135255434215590) (lf 135255434215590)) (node (lf 3342687) (lf 134701583761450) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1237127) (lf 100066028249116) (lf 5682272789415183171592) (lf 1237127)) (node (lf 125905692565637) (lf 7379508363183486566428) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 1117018064128245860) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 1130494775062216712) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 126456052146278) (lf 1071931485487415304) (lf 11879456909)) (node (lf 12819226795) (lf 864791195556511788) (lf 12819226795) (lf 12819226795)) (node (lf 16577650839) (lf 900825484228100160) (lf 16577650839) (lf 16577650839)) (node (lf 3482023) (lf 1103496267847827476) (lf 3482023) (lf 3482023))) (node (node (lf 1261025489527685128) (lf 136348770959436) (lf 747678906701889556) (lf 1261025489527685128)) (node (lf 16711688375) (lf 1080958476085968940) (lf 16711688375) (lf 16711688375)) (node (lf 17248821471) (lf 8855473093253559795784) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 137999447556128) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 774702704428941336) (lf 7010555471708161441828) (lf 4228112407)) (node (lf 55531042054213) (lf 1080962874132480052) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 125351439925332) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 134701986414640) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1130534361507938372) (lf 1106053)) (node (lf 106113677893777) (lf 83568521330712) (lf 936842186350706730) (lf 106113677893777)) (node (lf 98531217821735768226848774) (lf 1008911881861857344) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503521126143666995278) (lf 8486511200076538052698) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1663115) (lf 94567328809004) (lf 693629116385280008) (lf 1663115)) (node (lf 1368201) (lf 8412580074508629049372) (lf 1368201) (lf 1368201)) (node (lf 1712209) (lf 109956263641146) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 1130534357481406472) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 119855827861562) (lf 8781316788803793485836) (lf 14161207443)) (node (lf 12953460909) (lf 864785692092792876) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066907) (lf 1080969471202066496) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 1103489670912180246) (lf 3326223) (lf 3326223))) (node (node (lf 1253513) (lf 1035945568885194763) (lf 6493974572352735019030) (lf 1253513)) (node (lf 12685058205) (lf 864790089602433076) (lf 12685058205) (lf 12685058205)) (node (lf 57731139018789) (lf 1035947767908483148) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 1103512761596231716) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 117656804573195) (lf 1130525566220091472) (lf 1089541)) (node (lf 3422904355) (lf 1035911484024651800) (lf 999913472794427462) (lf 3422904355)) (node (lf 13490495625) (lf 136351656640588) (lf 13490495625) (lf 13490495625)) (node (lf 1657386792662138960) (lf 1035953267077333092) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 253969) (lf 98961684070407) (lf 7674593206973476683784) (lf 253969)) (node (lf 95669055742090) (lf 981870486714220572) (lf 95669055742090) (lf 95669055742090)) (node (lf 132505178546321) (lf 125351037141050) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007277) (lf 1130507969470382092) (lf 2007277) (lf 2007277))) (node (node (lf 99516339658901) (lf 105562445267008) (lf 7010528436916257636364) (lf 99516339658901)) (node (lf 3959840787) (lf 1008900880974053420) (lf 3959840787) (lf 3959840787)) (node (lf 630813) (lf 1080969471202246720) (lf 630813) (lf 630813)) (node (lf 3326235) (lf 1130500273828397082) (lf 3326235) (lf 3326235))) (node (node (lf 119857170497674) (lf 1080989262411497483) (lf 999881586957139990) (lf 119857170497674)) (node (lf 1581121) (lf 1008905279020564532) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 126450951569484) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 137999850209318) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 1008889888475185176) (lf 7231754255613330292744) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 1026904286380720152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860593516738) (lf 117659959017558) (lf 119860593516738) (lf 119860593516738)) (node (lf 974899) (lf 1130480481410842632) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 109963377696840) (lf 7453340364479616499720) (lf 1140957193)) (node (lf 130303739076749) (lf 9150666010240467468316) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704818709) (lf 1080987063388209210) (lf 5704818709) (lf 5704818709)) (node (lf 3187075) (lf 1103472078591655956) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145171) (lf 117657073008716) (lf 693635711173345300) (lf 118209782145171)) (node (lf 12282388631) (lf 8486484153190006341676) (lf 12282388631) (lf 12282388631)) (node (lf 123710025162959) (lf 109958277005384) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195179) (lf 1103478676466827296) (lf 3195179) (lf 3195179))) (node (node (lf 720662262378037388) (lf 6346382606463792283672) (lf 7674593220167616217120) (lf 720662262378037388)) (node (lf 4765294659) (lf 8265123228703135580212) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 1035947767908483156) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 1103486374122078256) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9739988966106397196292) (lf 85770967285788) (lf 7010438362724686807048) (lf 9739988966106397196292)) (node (lf 161630826807302) (lf 8486313007608072929308) (lf 161630826807302) (lf 161630826807302)) (node (lf 5436465223) (lf 126456052039782) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 1130500272620437512) (lf 2056371) (lf 2056371))) (node (node (lf 14026940553) (lf 131953610063879) (lf 999873891047030792) (lf 14026940553)) (node (lf 16040583343) (lf 981884785868357676) (lf 16040583343) (lf 16040583343)) (node (lf 15101255833) (lf 900825487046672448) (lf 15101255833) (lf 15101255833)) (node (lf 3211529) (lf 137998642249748) (lf 3211529) (lf 3211529))) (node (node (lf 10268893333) (lf 123154362794068) (lf 882786895523250196) (lf 10268893333)) (node (lf 1482905) (lf 1080958477025542188) (lf 1482905) (lf 1482905)) (node (lf 15101206689) (lf 9150666034429723279432) (lf 15101206689) (lf 15101206689)) (node (lf 3522869) (lf 1130494776941264932) (lf 3522869) (lf 3522869))) (node (node (lf 35736342749209) (lf 810731500911099928) (lf 936838887815823396) (lf 35736342749209)) (node (lf 97926681079912863791333380) (lf 105565330604090) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545428901930) (lf 126450951569492) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3162479) (lf 1130511271360757822) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 1130517868430622782) (lf 90117)) (node (lf 53328528777233) (lf 9150395792063801491480) (lf 909818389160575014) (lf 53328528777233)) (node (lf 1026930679425286276) (lf 123157516910650) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131957302001836) (lf 136347495776340) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 13490069641) (lf 85771235786780) (lf 8191029983444245594120) (lf 13490069641)) (node (lf 15503515811) (lf 100066027798556) (lf 15503515811) (lf 15503515811)) (node (lf 7449731147) (lf 131953610178672) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 134699301781512) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 12214952062) (lf 6051198665889813790732) (lf 1204243)) (node (lf 62125695672337) (lf 100067101884460) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354475983048) (lf 1035933474257207360) (lf 136354475983048) (lf 136354475983048)) (node (lf 3178765) (lf 1103469879702585366) (lf 3178765) (lf 3178765))) (node (node (lf 10268893321) (lf 126452897726548) (lf 999880487445512212) (lf 10268893321)) (node (lf 1116998272919437464) (lf 1026920782679015476) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 6778806339) (lf 125351037141068) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 1103486373316771876) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138823) (lf 3416479) (lf 138003608223814) (lf 1138823)) (node (lf 864779649611399312) (lf 864774696976515096) (lf 96764003139632) (lf 864779649611399312)) (node (lf 40136939708425) (lf 105565331112000) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957436235982) (lf 1035947768177016922) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81000833945388945089052676) (lf 94567328989228) (lf 720650714149552136) (lf 81000833945388945089052676)) (node (lf 96768164659336) (lf 8265042150715703230492) (lf 96768164659336) (lf 96768164659336)) (node (lf 62127843418185) (lf 5637767226) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161192) (lf 1130488178260787212) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 29138736029715) (lf 9329000506) (lf 6272586616372495335436) (lf 29138736029715)) (node (lf 132503030833297) (lf 900814488574951468) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126020317460381850) (lf 8412697187890150195264) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227927) (lf 1130517865746268182) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 1035947770123173978) (lf 738672806958759958) (lf 50031738724379)) (node (lf 69823350956091) (lf 9150449850652492824628) (lf 69823350956091) (lf 69823350956091)) (node (lf 130307497681093) (lf 1026943867054456908) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293511) (lf 1103486373450989606) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 774702707851493400) (lf 134705073422430) (lf 1409392645)) (node (lf 11476983971) (lf 1080947480969510936) (lf 1071978764487688286) (lf 11476983971)) (node (lf 58829174317131) (lf 125356540198996) (lf 58829174317131) (lf 58829174317131)) (node (lf 141303419363505) (lf 1080990361923174502) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1187979) (lf 1026919680415924276) (lf 7231889363602151653384) (lf 1187979)) (node (lf 26941055131661) (lf 1080949679992766492) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906933904) (lf 8456405050) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1720444884563640414) (lf 1103496267310956556) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 810731505810817156) (lf 109960491597896) (lf 936825693676290060) (lf 810731505810817156)) (node (lf 12282388627) (lf 94566456328236) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701911) (lf 109956800544840) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178789) (lf 1130517866014703642) (lf 3178789) (lf 3178789))) (node (node (lf 15944730714125) (lf 1117019160485757030) (lf 6272613645666841002010) (lf 15944730714125)) (node (lf 175926222913568) (lf 1116991671688069172) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798886) (lf 136347495776332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 1130507971483648042) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7231862348606289805445) (lf 1116976279532273688) (lf 5903624711100845686792) (lf 7231862348606289805445)) (node (lf 125905692565667) (lf 9150666008041444212760) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 1080983769551077466) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 1103466580228128776) (lf 2023669) (lf 2023669))) (node (node (lf 3288473609) (lf 12214501387) (lf 8191237149027105013768) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 810742496027377708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641372183) (lf 126450951569466) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 1103478675661520916) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 125353386082380) (lf 7010483405318030360596) (lf 1253401)) (node (lf 105015642841255) (lf 1026915280154820652) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269340878) (lf 8486484168583169130568) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211569) (lf 134700912394272) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 8486204919017992585240) (lf 8191237162221244547104) (lf 2214846491)) (node (lf 15235375299) (lf 8486529193584326639668) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642341) (lf 1026943867054456916) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408231) (lf 138000521019440) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 1130534361105285182) (lf 155659)) (node (lf 53330676293657) (lf 900819991233363992) (lf 8191264187117543702566) (lf 53330676293657)) (node (lf 56630151028807) (lf 131953610063930) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856929871) (lf 136347898544212) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 106507) (lf 1116978478823964700) (lf 6493947543058389352456) (lf 106507)) (node (lf 127005875298467) (lf 85767544586268) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 963875879145439290) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 1103496267042521096) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422740499) (lf 5100748811) (lf 7010429357724455305228) (lf 3422740499)) (node (lf 11216124835161333661712) (lf 94563637608492) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1117015867253129368) (lf 105561572606016) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3293453) (lf 1103473178237517846) (lf 3293453) (lf 3293453))) (node (node (lf 10805780629) (lf 131948912214027) (lf 1071938082557460500) (lf 10805780629)) (node (lf 1414164371814629418) (lf 98961147248692) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789635) (lf 136347495596108) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 137999715713060) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3441023) (lf 138004682096710) (lf 1204363)) (node (lf 1335331) (lf 864774699795087384) (lf 104460584534078) (lf 1335331)) (node (lf 57729796874309) (lf 117659958689868) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080995317645164718) (lf 119855224012890) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 95118293082253) (lf 94566456066055) (lf 8191093033839028895752) (lf 95118293082253)) (node (lf 10994520700901422022666) (lf 1026906483658948636) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 101553901283135817486237712) (lf 126450682921018) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056411) (lf 1130493675819008012) (lf 2056411) (lf 2056411))) (node (node (lf 46731190542357) (lf 105558753935367) (lf 7010483400919983849484) (lf 46731190542357)) (node (lf 132504104607889) (lf 900814490588217388) (lf 132504104607889) (lf 132504104607889)) (node (lf 745549) (lf 981890280339488832) (lf 745549) (lf 745549)) (node (lf 3490073) (lf 1103512760656707606) (lf 3490073) (lf 3490073))) (node (node (lf 85232590831888008332066826) (lf 119855828156506) (lf 747680008495218710) (lf 85232590831888008332066826)) (node (lf 1432213954964701214) (lf 8412616116499787612212) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1099004218327990436) (lf 1117015860944044108) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244363) (lf 137999849930790) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 900803497686532120) (lf 138004682096744) (lf 4630683653)) (node (lf 1351717) (lf 8855401009271242670104) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 136351656640596) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153054011731837136) (lf 1080990362862747750) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1433739) (lf 1116991672963498036) (lf 8781415865796572561416) (lf 1433739)) (node (lf 1351106279510458380) (lf 963856090620674076) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839151171) (lf 1026940568519524410) (lf 5839151171) (lf 5839151171)) (node (lf 17249018097) (lf 137998105378828) (lf 17249018097) (lf 17249018097))) (node (node (lf 47830433718291) (lf 1117002667811340360) (lf 6272568606372032331796) (lf 47830433718291)) (node (lf 169328347856932) (lf 94565114216492) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364451359) (lf 109958276939848) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162407) (lf 1130534358689366042) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397525) (lf 131948912394251) (lf 8191210137324945391642) (lf 88521223397525)) (node (lf 12953559201) (lf 1026919677798547508) (lf 12953559201) (lf 12953559201)) (node (lf 135255904018658) (lf 136347898544204) (lf 135255904018658) (lf 135255904018658)) (node (lf 3277151) (lf 1103496269324222506) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 810733703893778460) (lf 7674512142180183867400) (lf 319495)) (node (lf 15369412773) (lf 774704903452196892) (lf 15369412773) (lf 15369412773)) (node (lf 5167996997) (lf 1035953270835429476) (lf 5167996997) (lf 5167996997)) (node (lf 2007219) (lf 1103472077786349576) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 125356540198923) (lf 936823494653034504) (lf 5436219409)) (node (lf 12819243183) (lf 9150395803058917769260) (lf 12819243183) (lf 12819243183)) (node (lf 14430134423) (lf 136347495776314) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 134700107087892) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 136347495530503) (lf 7453223277486374420500) (lf 18143619751945)) (node (lf 12953510069) (lf 8855473077860397006892) (lf 12953510069) (lf 12953510069)) (node (lf 53332689952801) (lf 8855464086054305038408) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326257) (lf 1130517866417356832) (lf 3326257) (lf 3326257))) (node (node (lf 2080595991) (lf 702645113209454616) (lf 1071944679627227168) (lf 2080595991)) (node (lf 55531042021443) (lf 8855473082258443518004) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282196226605860044900) (lf 1117015860944044116) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3228009) (lf 1130517867491098672) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 1130517868833275972) (lf 548883)) (node (lf 87046201075363972919787536) (lf 100065759543320) (lf 8781442906086034505770) (lf 87046201075363972919787536)) (node (lf 98530627489893313900199942) (lf 105565330702400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833871) (lf 1035945570495938646) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155211) (lf 94563100622855) (lf 7453178234893030866952) (lf 1155211)) (node (lf 11208532105) (lf 864776895999770652) (lf 11208532105) (lf 11208532105)) (node (lf 16040714443) (lf 105560230330426) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 134699302060040) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 5637619723) (lf 7674512144379207122956) (lf 14161191059)) (node (lf 12953460911) (lf 1080958476085575724) (lf 12953460911) (lf 12953460911)) (node (lf 6376087579) (lf 1026926274868314176) (lf 6376087579) (lf 6376087579)) (node (lf 3244303) (lf 1103478675795738646) (lf 3244303) (lf 3244303))) (node (node (lf 10805780617) (lf 9060728916) (lf 8191048005539336503318) (lf 10805780617)) (node (lf 12953559213) (lf 98963160514612) (lf 12953559213) (lf 12953559213)) (node (lf 1035953273856082082) (lf 1117010363385823308) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 1130525563267301412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 12214919179) (lf 134703731245130) (lf 1597587)) (node (lf 2886000675) (lf 8855337958876459368472) (lf 8191291225207982391364) (lf 2886000675)) (node (lf 12101532530700077006856) (lf 126456051843148) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129856913457) (lf 1080987064327864416) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 774698310208405636) (lf 900818886352863239) (lf 7231871349203642138632) (lf 774698310208405636)) (node (lf 96218878664867) (lf 1116978477548535836) (lf 96218878664867) (lf 96218878664867)) (node (lf 132506252353743) (lf 8456339514) (lf 132506252353743) (lf 132506252353743)) (node (lf 2105589) (lf 1130496974353940492) (lf 2105589) (lf 2105589))) (node (node (lf 46732801187861) (lf 981890277923356679) (lf 738667311682322444) (lf 46732801187861)) (node (lf 3557187619) (lf 94563637755948) (lf 3557187619) (lf 3557187619)) (node (lf 794653) (lf 1026926276613275712) (lf 794653) (lf 794653)) (node (lf 3244315) (lf 1130494776270176282) (lf 3244315) (lf 3244315))) (node (node (lf 85772310036618) (lf 1117015861950873696) (lf 8191237156723686408214) (lf 85772310036618)) (node (lf 12886466734) (lf 900818889976905780) (lf 12886466734) (lf 12886466734)) (node (lf 57731273482279) (lf 1080989262411497548) (lf 57731273482279) (lf 57731273482279)) (node (lf 3391821) (lf 1130517866820010022) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074084997) (lf 83572212531224) (lf 6124949611188743929864) (lf 11074084997)) (node (lf 55528357404677) (lf 8486529178191163850776) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291233317385855918090) (lf 1035945574254035030) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1153054011731607728) (lf 136347898544234) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1695919) (lf 105565330604039) (lf 792708308187611144) (lf 1695919)) (node (lf 97318390243469) (lf 1035913683316555804) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 119855223881786) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 1130488178797658132) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256777031044749778950) (lf 9060384844) (lf 5903651739295679725588) (lf 10256777031044749778950)) (node (lf 12148056213) (lf 8265105209906579554348) (lf 12148056213) (lf 12148056213)) (node (lf 105785658223678075989245982) (lf 1008916274136907848) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309863) (lf 1130494776672829472) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 1117024657037197319) (lf 7231871362397781671968) (lf 88521223348365)) (node (lf 141300197630113) (lf 1116991671688134708) (lf 141300197630113) (lf 141300197630113)) (node (lf 135255904018598) (lf 117656200593492) (lf 135255904018598) (lf 135255904018598)) (node (lf 3514795) (lf 138000118644778) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 85765799510023) (lf 5903633718300100444168) (lf 1368199)) (node (lf 125906229436549) (lf 810733699934355484) (lf 125906229436549) (lf 125906229436549)) (node (lf 12248998395249496195084) (lf 125356540412004) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023603) (lf 1103475376321282056) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 12214919274) (lf 8191264170624869285896) (lf 14026940557)) (node (lf 16040452267) (lf 100067101474860) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951382) (lf 8043681241621995257920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3514795) (lf 1130517865612050452) (lf 3514795) (lf 3514795))) (node (node (lf 1261025489527668744) (lf 117656804573268) (lf 8191102047635353419796) (lf 1261025489527668744)) (node (lf 1499289) (lf 1116987273641803820) (lf 1499289) (lf 1499289)) (node (lf 15101321377) (lf 9150620998433449492552) (lf 15101321377) (lf 15101321377)) (node (lf 3424565) (lf 1103512761327796256) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 8855211858086892765208) (lf 792723701350400036) (lf 6375596055)) (node (lf 55531042086981) (lf 98964503085108) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 1080989262411497556) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391851) (lf 138000521297968) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 138002265882694) (lf 1138821)) (node (lf 123705863938193) (lf 981868287690752024) (lf 93465468256298) (lf 123705863938193)) (node (lf 98531217821735768159698950) (lf 1026926280371372096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584177088541573198) (lf 1008926170412744794) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1155085) (lf 981879282806915079) (lf 6125039683181291503624) (lf 1155085)) (node (lf 1450149) (lf 864776897476165660) (lf 1450149) (lf 1450149)) (node (lf 62127843434573) (lf 109956800512058) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577650871) (lf 1103463281961631756) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 119856096297018) (lf 6124994649384040972300) (lf 12013756563)) (node (lf 11879686289) (lf 8043645201829859950636) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 1116998268757901376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 134700241305622) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1080981567373705302) (lf 720658408449245206) (lf 1269787)) (node (lf 12684992669) (lf 864790090139303988) (lf 12684992669) (lf 12684992669)) (node (lf 1603338648727339076) (lf 119853881704524) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162439) (lf 1130534359360454692) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 123154362793995) (lf 134704133898320) (lf 872488965)) (node (lf 11208532131) (lf 1080947480969445400) (lf 114356189265990) (lf 11208532131)) (node (lf 14027399305) (lf 12214845516) (lf 14027399305) (lf 14027399305)) (node (lf 1657386792662138928) (lf 1080989262411546724) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 647185) (lf 98965106884660) (lf 8191102041038283653128) (lf 647185)) (node (lf 94569476931722) (lf 1008892084881096732) (lf 94569476931722) (lf 94569476931722)) (node (lf 132506252353681) (lf 126450682986554) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007229) (lf 1130511268005314572) (lf 2007229) (lf 2007229))) (node (node (lf 99516339626117) (lf 1116998270033264704) (lf 765688909446594572) (lf 99516339626117)) (node (lf 11289668610479358230546) (lf 1026915279751970860) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 12839366270349736509468) (lf 1116998268758081600) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3178785) (lf 1130507970409906202) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 1117018060974129252) (lf 82470351978518) (lf 1286173)) (node (lf 35738356162593) (lf 1026919677798481972) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365607) (lf 1080990361923141708) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 1103512761730449446) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 1008889888743620632) (lf 630578719320277000) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 8855473066865280729112) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 981897982089117834) (lf 1008926175513018458) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 1103463281693196296) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 12214919244) (lf 8191210127429340741640) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 1116978477951549468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1531270608053633044) (lf 123153758814266) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 1130493676355878932) (lf 3195139) (lf 3195139))) (node (node (lf 819738705199775878) (lf 119852807847943) (lf 7453178241490100633620) (lf 819738705199775878)) (node (lf 12819292327) (lf 981879283881033772) (lf 12819292327) (lf 12819292327)) (node (lf 122610245099727) (lf 1080973869248577608) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244331) (lf 1130500274231050272) (lf 3244331) (lf 3244331))) (node (node (lf 846764701413228692) (lf 7084252369413516525592) (lf 8191102054232423186464) (lf 846764701413228692)) (node (lf 5033746499) (lf 8412697181293080428596) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 119853881704532) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457381) (lf 1130507971886301232) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760533807327459983364) (lf 85771235721244) (lf 7231799291609604079624) (lf 79791760533807327459983364)) (node (lf 1324114368157466630) (lf 8855247889082935050268) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 6376005711) (lf 131953610063978) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 1103486371437723656) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 131953610285168) (lf 1071931485487693832) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 1026920782142144556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430052505) (lf 105558754033728) (lf 14430052505) (lf 14430052505)) (node (lf 3227913) (lf 1103512760522489876) (lf 3227913) (lf 3227913))) (node (node (lf 10268893333) (lf 123154631229524) (lf 7453367392674450538516) (lf 10268893333)) (node (lf 2039989) (lf 1116987274044571692) (lf 2039989) (lf 2039989)) (node (lf 17248821409) (lf 1080973870188331080) (lf 17248821409) (lf 17248821409)) (node (lf 3359035) (lf 1103475378200330276) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293663) (lf 810731501447970840) (lf 999889283538534436) (lf 53330676293663)) (node (lf 125907571876035) (lf 12214435898) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630361895557480490) (lf 1080990361923141716) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3244399) (lf 134702925660222) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 1130525565012131902) (lf 155653)) (node (lf 53330676293661) (lf 810731504266543128) (lf 936839987327451174) (lf 53330676293661)) (node (lf 1026930679425286276) (lf 125356540198970) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 8456585300) (lf 1957999) (lf 1957999))) (node (node (lf 13490135177) (lf 1026906483658555399) (lf 675614717875765256) (lf 13490135177)) (node (lf 12282355879) (lf 1008906382558887964) (lf 12282355879) (lf 12282355879)) (node (lf 6375989319) (lf 900825483422728250) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 137997836664840) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 105557411708935) (lf 6124985642184786214924) (lf 1543675923)) (node (lf 62126769446929) (lf 864785690750566444) (lf 62126769446929) (lf 62126769446929)) (node (lf 123159665246360) (lf 105560230428736) (lf 123159665246360) (lf 123159665246360)) (node (lf 3195149) (lf 1130491477466808342) (lf 3195149) (lf 3195149))) (node (node (lf 10268893321) (lf 126450682986507) (lf 81370840350740) (lf 10268893321)) (node (lf 34638576115755) (lf 100067638591540) (lf 34638576115755) (lf 34638576115755)) (node (lf 7181492323) (lf 126450682986572) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 1130507971080994852) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204359) (lf 3359103) (lf 16442523718) (lf 1204359)) (node (lf 1008894837687255184) (lf 8043645190834743672856) (lf 882809985267433534) (lf 1008894837687255184)) (node (lf 57729796874311) (lf 109963377213512) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957436235950) (lf 8855473103149164445786) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81000834017446539126980612) (lf 1080958477897957420) (lf 7231862342004387381256) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 85767544733724) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 119852807847994) (lf 62128917192777) (lf 62128917192777)) (node (lf 25233924214) (lf 1103469879031496716) (lf 25233924214) (lf 25233924214))) (node (node (lf 46730922074131) (lf 136348770959418) (lf 693631313126834188) (lf 46730922074131)) (node (lf 12953460881) (lf 900814489111822380) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956382669815962) (lf 8486484164185122619456) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 1130525562327777302) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 1035947770391609434) (lf 747680006213517334) (lf 50031738740763)) (node (lf 69823350956063) (lf 864790092957876276) (lf 69823350956063) (lf 69823350956063)) (node (lf 125909316706469) (lf 1035951066443415628) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 1130507971215212582) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 810731504870522904) (lf 138003608305758) (lf 2483134469)) (node (lf 12013887651) (lf 1116976278525345816) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 126456051843156) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507191877809) (lf 1117019159479009382) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187975) (lf 1035926879402246196) (lf 765686708141637640) (lf 1187975)) (node (lf 24741897609229) (lf 1116978477548601372) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 981902372551442490) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640382) (lf 1130517865075179532) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 810733704834072708) (lf 981894678989979720) (lf 76972793839628) (lf 810733704834072708)) (node (lf 819754100241744018) (lf 1008900880974118956) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332690001951) (lf 1008916274136842312) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195173) (lf 1130525562596212762) (lf 3195173) (lf 3195173))) (node (node (lf 1946378253) (lf 1117019160754192486) (lf 720660607472500762) (lf 1946378253)) (node (lf 12953575601) (lf 98964502839348) (lf 12953575601) (lf 12953575601)) (node (lf 108203214755541699262988326) (lf 8456585292) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490135) (lf 1130511270018580522) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 1116976279800709144) (lf 6124985639985762959368) (lf 1105927)) (node (lf 12148121765) (lf 1080947481909264408) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 119858982273114) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 1130488177992351752) (lf 2056437) (lf 2056437))) (node (node (lf 5435957257) (lf 117659959091286) (lf 882780300735184904) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 810742496564248620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104422856248672326) (lf 1080990361923141690) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3285391) (lf 1130500273425743892) (lf 3285391) (lf 3285391))) (node (node (lf 18143619768341) (lf 126450682920971) (lf 720657308937617428) (lf 18143619768341)) (node (lf 105015642742935) (lf 9150611975841031946284) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177982670) (lf 8486511190180933402696) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244337) (lf 137999447277600) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 702645111867277336) (lf 882793494874718240) (lf 2214846487)) (node (lf 1017928978064244931) (lf 8855464075059188760628) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 62129454227529) (lf 1035951066443415636) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457383) (lf 1103492971191943216) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 134703328313412) (lf 286731)) (node (lf 87045020344130017658339344) (lf 100065759297560) (lf 8191291208715307974694) (lf 87045020344130017658339344)) (node (lf 56630687899719) (lf 136351656640570) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574823) (lf 981902374967394390) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 221195) (lf 100067101990956) (lf 7010456377123196321800) (lf 221195)) (node (lf 8486322024707295297670) (lf 981870486714007580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 981890277923356730) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 1130517864806744072) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 9328754746) (lf 7231790286609372577804) (lf 10134659219)) (node (lf 1369155863667154960) (lf 981879282807029804) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 136354475868312) (lf 963875879145603136) (lf 136354475868312) (lf 136354475868312)) (node (lf 3326221) (lf 1130494776001740822) (lf 3326221) (lf 3326221))) (node (node (lf 10268876937) (lf 136348502523988) (lf 6125012669280108625942) (lf 10268876937)) (node (lf 1414164371814629402) (lf 98961684119604) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789603) (lf 8456405068) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 1130514568150859812) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3506559) (lf 1103496271471706186) (lf 1335435)) (node (lf 2617548835) (lf 900803493458673688) (lf 936856480001867844) (lf 2617548835)) (node (lf 44535120437257) (lf 119858981978188) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 1080983765792981082) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 94567329153068) (lf 738665112659066888) (lf 95118293049477)) (node (lf 10994736873683535806474) (lf 1035913683047907356) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 101553901350691461298454544) (lf 7114162234) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105595) (lf 1103473177566429196) (lf 2105595) (lf 2105595))) (node (node (lf 29138736029701) (lf 105562176651328) (lf 720652910891106316) (lf 29138736029701)) (node (lf 8855301943827497320592) (lf 8855337969871575646252) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 745501) (lf 8486529200181396406336) (lf 745501) (lf 745501)) (node (lf 3522841) (lf 1130534358420930582) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957989897477251082) (lf 119856096591962) (lf 8191210135125922136086) (lf 85232590957989897477251082)) (node (lf 106115691372719) (lf 8486403092794760036404) (lf 106115691372719) (lf 106115691372719)) (node (lf 9003074083391570215076) (lf 123153758814284) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260747) (lf 1103492970520854566) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630814725) (lf 83571944030232) (lf 5460866824533992112136) (lf 4630814725)) (node (lf 55528357404707) (lf 8486484142194890063896) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829979607107) (lf 12214845524) (lf 58829979607107) (lf 58829979607107)) (node (lf 1153054011731837104) (lf 1117019159881777254) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695883) (lf 98965107228724) (lf 7231916385199915925512) (lf 1695883)) (node (lf 97318390292645) (lf 8486484144393913319452) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 1035947767908483130) (lf 14698602707) (lf 14698602707)) (node (lf 17249018081) (lf 1130534357749841932) (lf 17249018081) (lf 17249018081))) (node (node (lf 47830836387863) (lf 1117002668079775816) (lf 7010438369321756573716) (lf 47830836387863)) (node (lf 169328347856916) (lf 1080958476085788716) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364418639) (lf 1080973869248512072) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211559) (lf 1103472079396962336) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397517) (lf 136348770959466) (lf 936833390257684506) (lf 88521223397517)) (node (lf 106115557105825) (lf 1035926877187506228) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846502) (lf 1035945568885194836) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293535) (lf 1130517867088445482) (lf 3293535) (lf 3293535)))) (node (node (node (lf 581639) (lf 810733704162213916) (lf 8191020976244990836744) (lf 581639)) (node (lf 15369281669) (lf 8043555121041219354652) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 125356540248164) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 1130493675550572552) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 125356540518500) (lf 999873890375745544) (lf 9731940489)) (node (lf 16040468655) (lf 810742499382820908) (lf 16040468655) (lf 16040468655)) (node (lf 16577716439) (lf 8456585274) (lf 16577716439) (lf 16577716439)) (node (lf 3416479) (lf 137998641971220) (lf 3416479) (lf 3416479))) (node (node (lf 1261025489527685140) (lf 136348502523980) (lf 7674584206371291693076) (lf 1261025489527685140)) (node (lf 1499317) (lf 9150620983040286703660) (lf 1499317) (lf 1499317)) (node (lf 6510223393) (lf 9150611991234194735176) (lf 6510223393) (lf 6510223393)) (node (lf 3195187) (lf 1130525562998865952) (lf 3195187) (lf 3195187))) (node (node (lf 4228112411) (lf 6641602569237720039448) (lf 7010528450110397169700) (lf 4228112411)) (node (lf 46734412161093) (lf 9150620987438333214772) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960349040712) (lf 123153758814292) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309929) (lf 1103503966308384816) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 1130525565414785092) (lf 548899)) (node (lf 88521223381137) (lf 100065759707160) (lf 8781505956480817807402) (lf 88521223381137)) (node (lf 98531217785703672605851654) (lf 105565330767936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324303) (lf 9150666042126304673878) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 94563100622859) (lf 7674539163777948139528) (lf 1269899)) (node (lf 1450151) (lf 7896071240443822080028) (lf 1450151) (lf 1450151)) (node (lf 16040845519) (lf 1080969471201902650) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 137997836943368) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 9328820282) (lf 8191020978444014092300) (lf 10403111059)) (node (lf 16174686383) (lf 94566456180780) (lf 16174686383) (lf 16174686383)) (node (lf 6107521051) (lf 1035933474257272896) (lf 6107521051) (lf 6107521051)) (node (lf 3260687) (lf 1130500273559961622) (lf 3260687) (lf 3260687))) (node (node (lf 10805780617) (lf 981902375571374166) (lf 6051252714582900473878) (lf 10805780617)) (node (lf 12953559197) (lf 1116991671687921716) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 1008926169741606988) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 134701181108260) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 9060319243) (lf 138002266128458) (lf 1597603)) (node (lf 3422871587) (lf 83568521478168) (lf 936856481612562500) (lf 3422871587)) (node (lf 14027399365) (lf 12214681676) (lf 14027399365) (lf 14027399365)) (node (lf 62129856716849) (lf 8855473108646722584676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 139275) (lf 98961147199499) (lf 747672309632122888) (lf 139275)) (node (lf 783720904639398026) (lf 85770363306012) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 132506252353737) (lf 119852807913530) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105581) (lf 1103478675124649996) (lf 2105581) (lf 2105581))) (node (node (lf 83417800140907063963435012) (lf 1008911878976176192) (lf 747674508655378444) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 963864884029259820) (lf 3557187603) (lf 3557187603)) (node (lf 696397) (lf 1035933474525855808) (lf 696397) (lf 696397)) (node (lf 3277083) (lf 1130496975293464602) (lf 3277083) (lf 3277083))) (node (node (lf 119857237680266) (lf 1117015862219309152) (lf 882787997316579350) (lf 119857237680266)) (node (lf 105565935550638) (lf 98961684267060) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029942616135) (lf 1117018059967332428) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 1130525563401519142) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 963853892201398296) (lf 6272523563778688778248) (lf 13221568645)) (node (lf 55528894275589) (lf 8855464059666025971736) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 117659958853718) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011597390000) (lf 1117024657439916144) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 927837190414745734) (lf 105565330604043) (lf 7231979435594699227144) (lf 927837190414745734)) (node (lf 130304007577741) (lf 8855473069064303984668) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 1035951066443415610) (lf 14698569875) (lf 14698569875)) (node (lf 1157561459784024256) (lf 1103469879568367636) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10256777031044682629126) (lf 9328820300) (lf 6272586620770541846548) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 9150548925446248644652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195735) (lf 1026930672914825288) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326247) (lf 1103475377931894816) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638221) (lf 1117024658312331376) (lf 747685503771656224) (lf 103914654638221)) (node (lf 9445602264933595480224) (lf 98964502904884) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720846502) (lf 1008926169741606996) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375461) (lf 1103512761998884906) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 85771235573788) (lf 6124994647185017716744) (lf 1122313)) (node (lf 8412526040113556504708) (lf 810733700471226396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 126456051875942) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 1130496974085505032) (lf 2056419) (lf 2056419))) (node (node (lf 10805715081) (lf 12214681611) (lf 909801898499457032) (lf 10805715081)) (node (lf 12819226791) (lf 100067101540396) (lf 12819226791) (lf 12819226791)) (node (lf 15101255881) (lf 8412616123096857378880) (lf 15101255881) (lf 15101255881)) (node (lf 3383707) (lf 1130525562193559572) (lf 3383707) (lf 3383707))) (node (node (lf 88520954929301) (lf 117657073008724) (lf 747678908983590932) (lf 88520954929301)) (node (lf 2039991) (lf 94566456573996) (lf 2039991) (lf 2039991)) (node (lf 123710025113761) (lf 1035937873914544200) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473717) (lf 1130534359092019232) (lf 3473717) (lf 3473717))) (node (node (lf 6375858207) (lf 9150359763266782461976) (lf 882795691616272420) (lf 6375858207)) (node (lf 55531042021381) (lf 9150666023434607001652) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098570) (lf 1117018059967332436) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441003) (lf 1103512762401538096) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 134704133701702) (lf 1204357)) (node (lf 123708011454621) (lf 1026904284635545624) (lf 1071950177185087530) (lf 123708011454621)) (node (lf 1646665) (lf 1035933479626129472) (lf 1646665) (lf 1646665)) (node (lf 13503584177088541540430) (lf 1008926171754922074) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 24740957921293) (lf 981879286095626284) (lf 7231844327605877866504) (lf 24740957921293)) (node (lf 11879620745) (lf 864776898818342940) (lf 11879620745) (lf 11879620745)) (node (lf 53331750412361) (lf 1026930672914726970) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117028512710705334) (lf 1130484879725854732) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161240211) (lf 125351036928011) (lf 7231799293808627335180) (lf 14161240211)) (node (lf 16174686381) (lf 8412580083304722071596) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967331868874) (lf 105561572671552) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195157) (lf 137998776188950) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 1117010364392734806) (lf 720658410730946582) (lf 32437673631771)) (node (lf 864795044384964764) (lf 8043645206227906461748) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1603338648727339044) (lf 1080983764853276748) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211591) (lf 1130496976098770982) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 126452897726475) (lf 138002668781648) (lf 1409359877)) (node (lf 11476967587) (lf 1116976278525280280) (lf 1071971067906097222) (lf 11476967587)) (node (lf 114362699776136) (lf 117659958689876) (lf 114362699776136) (lf 114362699776136)) (node (lf 1657386792661942320) (lf 125352782151780) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 253963) (lf 98961684070411) (lf 747672311913824264) (lf 253963)) (node (lf 95668988559498) (lf 1026906483659014172) (lf 95668988559498) (lf 95668988559498)) (node (lf 1008921229322158224) (lf 7114227770) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1941693) (lf 134699570216972) (lf 1941693) (lf 1941693))) (node (node (lf 6641530511650192507012) (lf 109960223096904) (lf 7010555458514021908492) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 1035922479140929580) (lf 12148170915) (lf 12148170915)) (node (lf 1826911) (lf 105561572851776) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 1130511268944838682) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 1117018061242564708) (lf 936831192845123606) (lf 18143888236565)) (node (lf 175926223028272) (lf 1035926877187440692) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 1117019159478976588) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 1130534359494672422) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 1026904286984699928) (lf 7453115184498247565320) (lf 11074183301)) (node (lf 11611185315) (lf 1035911485635477528) (lf 11611185315) (lf 11611185315)) (node (lf 113263322349706) (lf 1026940574022533210) (lf 113263322349706) (lf 113263322349706)) (node (lf 811059) (lf 1130484879457419272) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 12214435851) (lf 882780298453483528) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 810742494819418156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761367) (lf 1035953265466703930) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 1103473178103300116) (lf 3219847) (lf 3219847))) (node (node (lf 963853893275631750) (lf 119856096297036) (lf 8781343814799604269076) (lf 963853893275631750)) (node (lf 12819292311) (lf 8855419034664868462636) (lf 12819292311) (lf 12819292311)) (node (lf 1008928926708973774) (lf 1117002666804412488) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309867) (lf 1130507970812559392) (lf 3309867) (lf 3309867))) (node (node (lf 846764701413228684) (lf 702645110390882328) (lf 747685506053357600) (lf 846764701413228684)) (node (lf 13624713411) (lf 8855419039062914973748) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 1080983764853276756) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506533) (lf 1103489672657010736) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205138888510980100) (lf 85767544340487) (lf 675614715594063880) (lf 9740205138888510980100)) (node (lf 161635054706694) (lf 9150395794262824747036) (lf 161635054706694) (lf 161635054706694)) (node (lf 7449747535) (lf 136351656640618) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 1130507969201946632) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 136351656796280) (lf 5534689831825006821388) (lf 14027071633)) (node (lf 1450033) (lf 100067101720620) (lf 1450033) (lf 1450033)) (node (lf 16711950537) (lf 981890277923455040) (lf 16711950537) (lf 16711950537)) (node (lf 3260681) (lf 1130534358286712852) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929289) (lf 125351037140999) (lf 7674728321559367811092) (lf 88520954929289)) (node (lf 1581209) (lf 864791196093382708) (lf 1581209) (lf 1581209)) (node (lf 1153045214564843680) (lf 1117002667207360584) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391803) (lf 1130496975964553252) (lf 3391803) (lf 3391803))) (node (node (lf 18143888220177) (lf 8412526029114077249560) (lf 90166933372964) (lf 18143888220177)) (node (lf 125907571875973) (lf 12214501434) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177957) (lf 1117019159478976596) (lf 16175177957) (lf 16175177957)) (node (lf 3285391) (lf 138001460543550) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 134702925938750) (lf 286725)) (node (lf 35736342700049) (lf 100065759150104) (lf 999890383050162214) (lf 35736342700049)) (node (lf 125357547602052) (lf 126456051843130) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129856929895) (lf 1117024657037197396) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7379382255801213173892) (lf 1026906483658555403) (lf 6125012661583527231496) (lf 7379382255801213173892)) (node (lf 15503581351) (lf 1080963976596946972) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 105558217064506) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 1103492968507588616) (lf 2007221) (lf 2007221))) (node (node (lf 1812111379) (lf 109960491499578) (lf 6272559594774731063308) (lf 1812111379)) (node (lf 1369129474381414416) (lf 900814488306401324) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 136354475983000) (lf 1080969471202000960) (lf 136354475983000) (lf 136354475983000)) (node (lf 3244301) (lf 1103472078725873686) (lf 3244301) (lf 3244301))) (node (node (lf 1253527) (lf 131948912214023) (lf 936830093333495828) (lf 1253527)) (node (lf 34638576050203) (lf 1080963978207559732) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024067) (lf 7114227788) (lf 6913024067) (lf 6913024067)) (node (lf 3309887) (lf 1103489671851704356) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335431) (lf 3383707) (lf 16845176902) (lf 1335431)) (node (lf 1008911880453062808) (lf 8412580072309605793816) (lf 882809987549134910) (lf 1008911880453062808)) (node (lf 44535120453641) (lf 109963377279048) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317645164718) (lf 1035947769519194202) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000834017453136196747268) (lf 1116987274648551468) (lf 738665110377365512) (lf 81000834017453136196747268)) (node (lf 58827831877675) (lf 981870486714155036) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750363153) (lf 123151745384506) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924200) (lf 1130491476795719692) (lf 25233924200) (lf 25233924200))) (node (node (lf 46732801122323) (lf 900825487919087680) (lf 6125039685380314759180) (lf 46732801122323)) (node (lf 16174817457) (lf 8043681230626878980140) (lf 16174817457) (lf 16174817457)) (node (lf 794715) (lf 981890278997311552) (lf 794715) (lf 794715)) (node (lf 3293463) (lf 134700241584150) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707987) (lf 1080983766665396314) (lf 7674593214670058078230) (lf 50031738707987)) (node (lf 69823216705567) (lf 900818886621462580) (lf 69823216705567) (lf 69823216705567)) (node (lf 1099008066820260036) (lf 123152416637004) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457353) (lf 1103489671985922086) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 810731505138958360) (lf 1130534363252768862) (lf 4630618117)) (node (lf 15235113123) (lf 83571340115992) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 12214681684) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507057660081) (lf 126452293779558) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433745) (lf 98965375500340) (lf 7453250292487068925960) (lf 1433745)) (node (lf 26941055082509) (lf 85770363371548) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933443) (lf 1026938369496236090) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563509310) (lf 1130525561656688652) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 810733705035423876) (lf 1008916276754251848) (lf 5903633724897170210836) (lf 810733705035423876)) (node (lf 1482805) (lf 1026915279752036396) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 1026930672914759752) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227941) (lf 134700510019610) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 126452897923174) (lf 747682205236772890) (lf 18143888187405)) (node (lf 12953575585) (lf 981883680853753908) (lf 12953575585) (lf 12953575585)) (node (lf 131407143526567) (lf 1117024657037197388) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178845) (lf 138000118366250) (lf 3178845) (lf 3178845)))) (node (node (node (lf 73735) (lf 83571944439832) (lf 7231790284410349322248) (lf 73735)) (node (lf 15369347237) (lf 6641602571436743295004) (lf 15369347237) (lf 15369347237)) (node (lf 5436448843) (lf 123157516992608) (lf 5436448843) (lf 5436448843)) (node (lf 2007267) (lf 1103469878763061256) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 123157517230176) (lf 8781532959386884407304) (lf 3288604689)) (node (lf 11879702699) (lf 8043591158634331406380) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 126452293746746) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 1130507970007253012) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 131948912148487) (lf 7453205263087864905748) (lf 13745439023113)) (node (lf 135802505322663) (lf 1026915281496997932) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 8855446071655795523656) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 1130514567882424352) (lf 3260721) (lf 3260721))) (node (node (lf 4228128799) (lf 8855139800492854706200) (lf 936836688792567840) (lf 4228128799)) (node (lf 1613893) (lf 9150611980239078457396) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 123152416637012) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178857) (lf 1130514568956166192) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 138001863196740) (lf 548875)) (node (lf 87046200935750735069642768) (lf 100065759363096) (lf 7010555475006696325162) (lf 87046200935750735069642768)) (node (lf 56630687883331) (lf 12214845498) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826572574799) (lf 1008923971389489238) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 352267) (lf 94561892663303) (lf 7231817306008113594376) (lf 352267)) (node (lf 11879637157) (lf 85769020981276) (lf 11879637157) (lf 11879637157)) (node (lf 16040730831) (lf 1008911876090232890) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 1103503963624030216) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 5637619719) (lf 666609715362562060) (lf 10403094675)) (node (lf 11879702701) (lf 1035922479140782124) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 981890277923520576) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 1103475377260806166) (lf 3162383) (lf 3162383))) (node (node (lf 10268876937) (lf 136347495596043) (lf 7010456384819777716246) (lf 10268876937)) (node (lf 1414164371814563866) (lf 1026919677798334516) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007363) (lf 1035945568885194828) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 1103496268921569316) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3539327) (lf 1130517869235929162) (lf 1597579)) (node (lf 2885984291) (lf 900803493995544600) (lf 999906875724578884) (lf 2885984291)) (node (lf 57729259970569) (lf 123157516910668) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 8855473106447699329120) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 100067638861876) (lf 6272640657369000624136) (lf 6346382602072256233604)) (node (lf 10994736881380184383498) (lf 85769021128732) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 123709085573321) (lf 131948912148538) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056429) (lf 1130494775330652172) (lf 2056429) (lf 2056429))) (node (node (lf 46730922074117) (lf 105562445086784) (lf 7453205258689818394636) (lf 46730922074117)) (node (lf 1466419) (lf 9150485875051465343020) (lf 1466419) (lf 1466419)) (node (lf 794709) (lf 1026926275271098432) (lf 794709) (lf 794709)) (node (lf 3162395) (lf 1130491477735243802) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897410068490) (lf 1026943869403299936) (lf 882787995034877974) (lf 85232590957989897410068490)) (node (lf 105565935550638) (lf 8855337974269622157364) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099008066820014244) (lf 1035953265466703948) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293515) (lf 1130514568285077542) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 83567984181259) (lf 5534653800828964536328) (lf 9463472261)) (node (lf 55528894275619) (lf 981868290106933272) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 981902378725490774) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1085498367919390896) (lf 1117024657037197418) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1433735) (lf 12214919226) (lf 792708305905909768) (lf 1433735)) (node (lf 97318390292621) (lf 981870489130188828) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 119853881704506) (lf 14430134467) (lf 14430134467)) (node (lf 17248952545) (lf 1103464382010146836) (lf 17248952545) (lf 17248952545))) (node (node (lf 10256524826167014998022) (lf 109960223506504) (lf 675621312663830548) (lf 10256524826167014998022)) (node (lf 169328347742228) (lf 1116987273641623596) (lf 169328347742228) (lf 169328347742228)) (node (lf 105784551419033653416149022) (lf 1117002666804346952) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 1130493677161185312) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638235) (lf 8456585227) (lf 6125057710773940551712) (lf 103914654638235)) (node (lf 12953460897) (lf 98963160727604) (lf 12953460897) (lf 12953460897)) (node (lf 130857387704486) (lf 1080981565829988436) (lf 130857387704486) (lf 130857387704486)) (node (lf 3318163) (lf 1130525563669954602) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 100066028216348) (lf 666607518621007880) (lf 1122439)) (node (lf 125906229502117) (lf 8486276978811053899804) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436448837) (lf 1080989267109216356) (lf 5436448837) (lf 5436448837)) (node (lf 2023651) (lf 1103473177297993736) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 126456052113510) (lf 74773770584072) (lf 10805715085)) (node (lf 11745452199) (lf 100067101327404) (lf 11745452199) (lf 11745452199)) (node (lf 14967038103) (lf 131949851967546) (lf 14967038103) (lf 14967038103)) (node (lf 3449251) (lf 1130514567077117972) (lf 3449251) (lf 3449251))) (node (node (lf 1261021641035644936) (lf 136347495530507) (lf 738671709728833556) (lf 1261021641035644936)) (node (lf 1581239) (lf 1035922480751755308) (lf 1581239) (lf 1581239)) (node (lf 15101321425) (lf 1026930674659786824) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 134700912672800) (lf 3375413) (lf 3375413))) (node (node (lf 6375596059) (lf 774702703892070424) (lf 765702103586127908) (lf 6375596059)) (node (lf 55530505183301) (lf 1035926878798266420) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605860044872) (lf 1035953265466703956) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3342697) (lf 1130525564072607792) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 134703328591940) (lf 77978150488493595035746308)) (node (lf 123705863938201) (lf 83567984459800) (lf 909820588183830570) (lf 123705863938201)) (node (lf 98531217821732469624815622) (lf 981890284097585216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438291535) (lf 1080981566769725526) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1400971) (lf 94563637493767) (lf 8191047997842755108872) (lf 1400971)) (node (lf 11879637129) (lf 8043645193033766928412) (lf 11879637129) (lf 11879637129)) (node (lf 1071978771065200842) (lf 105561572507706) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16577781975) (lf 1103512759717183496) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 117656804573242) (lf 666609717644263436) (lf 12013723795)) (node (lf 132504104607919) (lf 864785691555921964) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909840411) (lf 105560230494272) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 1130507970141470742) (lf 3293455) (lf 3293455))) (node (node (lf 1319065) (lf 1035945571099918422) (lf 6125039690877872898070) (lf 1319065)) (node (lf 12685058221) (lf 7379562419573154644020) (lf 12685058221) (lf 12685058221)) (node (lf 57731139264549) (lf 1026940568519524428) (lf 57731139264549) (lf 57731139264549)) (node (lf 3178821) (lf 137999715991588) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 9060384779) (lf 1130534361910591562) (lf 7158066364012550996100)) (node (lf 6644097059) (lf 1026904284635693080) (lf 999906876395864132) (lf 6644097059)) (node (lf 114912455598217) (lf 131953610063948) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454063665) (lf 9150621013826612281444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 139271) (lf 98965375254580) (lf 7453232278088559411208) (lf 139271)) (node (lf 783720904639398026) (lf 963856087936303132) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085524113) (lf 123151745450042) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105533) (lf 1130500272888872972) (lf 2105533) (lf 2105533))) (node (node (lf 99516339626131) (lf 105560230330379) (lf 8191102043237306908684) (lf 99516339626131)) (node (lf 3959840803) (lf 981879282807177260) (lf 3959840803) (lf 3959840803)) (node (lf 696349) (lf 8855473088855513284672) (lf 696349) (lf 696349)) (node (lf 3293467) (lf 1103478676064174106) (lf 3293467) (lf 3293467))) (node (node (lf 981870491076804746) (lf 1035953267681312868) (lf 936831191234428950) (lf 981870491076804746)) (node (lf 12819284142) (lf 981883680853688372) (lf 12819284142) (lf 12819284142)) (node (lf 61029942616103) (lf 125352782102604) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 134701315325990) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 981868290710913048) (lf 7010393326728413020168) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 9150611964845915668504) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410416439491) (lf 1080981570527821910) (lf 120410416439491) (lf 120410416439491)) (node (lf 974947) (lf 1103458883646619656) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 105565331218496) (lf 855758700689211400) (lf 1187857)) (node (lf 103915460010125) (lf 1116978477548781596) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933445) (lf 123152416636986) (lf 5704933445) (lf 5704933445)) (node (lf 3162371) (lf 1130491477332590612) (lf 3162371) (lf 3162371))) (node (node (lf 118209782161559) (lf 117656804573260) (lf 7010456383720266088468) (lf 118209782161559)) (node (lf 12282388647) (lf 8412697176895033917484) (lf 12282388647) (lf 12282388647)) (node (lf 123710025195727) (lf 1035937872303784008) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 1130496975696117792) (lf 3162411) (lf 3162411))) (node (node (lf 103914386137229) (lf 136348771008632) (lf 7453232291282698944544) (lf 103914386137229)) (node (lf 1597507) (lf 8855401024664405458996) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 1026940568519524436) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391845) (lf 1130534359763107882) (lf 3391845) (lf 3391845)))) (node (node (node (lf 40133852209157) (lf 864776894657298439) (lf 6272568599774962565128) (lf 40133852209157)) (node (lf 1368103) (lf 8412526031313100505116) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 1080990366620844134) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 1103478674856214536) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 12214952042) (lf 936823496263729160) (lf 11879456905)) (node (lf 16040452263) (lf 963870387358842924) (lf 16040452263) (lf 16040452263)) (node (lf 16711950551) (lf 8486403099391829803072) (lf 16711950551) (lf 16711950551)) (node (lf 3178761) (lf 134700107366420) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 119856096297044) (lf 7674611227969055965204) (lf 84122774184073)) (node (lf 1581237) (lf 9150666019036560490540) (lf 1581237) (lf 1581237)) (node (lf 17248821457) (lf 109959619362888) (lf 17248821457) (lf 17248821457)) (node (lf 3506485) (lf 1103473179177041956) (lf 3506485) (lf 3506485))) (node (node (lf 1318945) (lf 774702707247513624) (lf 7674728330355460833316) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1116991672091082804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545429098538) (lf 125352782102612) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457387) (lf 1130534360165761072) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 138002668585030) (lf 1335429)) (node (lf 106113677861009) (lf 83569997725720) (lf 882802290967740464) (lf 106113677861009)) (node (lf 44535120453701) (lf 105565330948160) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058063) (lf 1026940568922259546) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 42334217805837) (lf 1026915282369413164) (lf 720650711867850760) (lf 42334217805837)) (node (lf 1351817) (lf 900805692481929244) (lf 1351817) (lf 1351817)) (node (lf 62127843434569) (lf 1035937872303685690) (lf 62127843434569) (lf 62127843434569)) (node (lf 2039929) (lf 1103464381473275916) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 7114014727) (lf 675616914617319436) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 864785693569187884) (lf 106114751766673) (lf 106114751766673)) (node (lf 1126021967331868826) (lf 963875881829974080) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162391) (lf 1130514567211335702) (lf 3162391) (lf 3162391))) (node (node (lf 50029859676187) (lf 1117010364661170262) (lf 8781370837496880168982) (lf 50029859676187)) (node (lf 1564735) (lf 8486367063997741006900) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 1117012562409111628) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 1103478676869480486) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 702645113813434392) (lf 1103512764549021776) (lf 2483101701)) (node (lf 12013838499) (lf 1026904284635758616) (lf 122052770775110) (lf 12013838499)) (node (lf 1663051) (lf 119858981978196) (lf 1663051) (lf 1663051)) (node (lf 1657386792259289136) (lf 9150666049822886068324) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 647199) (lf 98965375320116) (lf 8781397851398063046664) (lf 647199)) (node (lf 1417261) (lf 1035913683047972892) (lf 1417261) (lf 1417261)) (node (lf 1080978823360086160) (lf 131948912214074) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1153058959936815292) (lf 137998105100300) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 702645114753925252) (lf 109960491532360) (lf 792710507210866700) (lf 702645114753925252)) (node (lf 12148170899) (lf 1080958476085723180) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034775) (lf 9150666030031676768320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 137999044624410) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 126450951569419) (lf 999881587628425238) (lf 18143888236557)) (node (lf 175926223028256) (lf 98963160662068) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 126452293746764) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 1103478677137915946) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 1035911486239457304) (lf 8190984947447971807240) (lf 13221666949)) (node (lf 12148056227) (lf 1080947480969691160) (lf 12148056227) (lf 12148056227)) (node (lf 119860593516682) (lf 1035947773277290586) (lf 119860593516682) (lf 119860593516682)) (node (lf 679987) (lf 1103464381204840456) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 12214952012) (lf 7453367386077380771848) (lf 5435957261)) (node (lf 8707655931444491223180) (lf 7084360466799689891884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641470535) (lf 125351439925306) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 1130494775867523092) (lf 3227907) (lf 3227907))) (node (node (lf 963870386017198214) (lf 123154362794060) (lf 6125039689778361270292) (lf 963870386017198214)) (node (lf 12282290327) (lf 9150566939844758159404) (lf 12282290327) (lf 12282290327)) (node (lf 123160269373654) (lf 109959619182664) (lf 123160269373654) (lf 123160269373654)) (node (lf 3391789) (lf 1103489671583268896) (lf 3391789) (lf 3391789))) (node (node (lf 846763051944411276) (lf 7895909108658213191704) (lf 882793492593016864) (lf 846763051944411276)) (node (lf 14161584323) (lf 8486511179185817124916) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 1117012562409111636) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539301) (lf 1130511270421233712) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9740205143287027277830) (lf 85770967351324) (lf 7453160220494521352200) (lf 9740205143287027277830)) (node (lf 1324114368157466630) (lf 810733703289798684) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302214727) (lf 12214845546) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 1103489669972656136) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 12214845447) (lf 5682263784414951669772) (lf 14027202705)) (node (lf 35737416605713) (lf 1080963977670688812) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101141145) (lf 1008911876090331200) (lf 15101141145) (lf 15101141145)) (node (lf 3293449) (lf 1103466581167652886) (lf 3293449) (lf 3293449))) (node (node (lf 10805780631) (lf 125353386082388) (lf 882786897804951572) (lf 10805780631)) (node (lf 2040001) (lf 100067638345780) (lf 2040001) (lf 2040001)) (node (lf 6913040483) (lf 119852807913548) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 1103478676735262756) (lf 3440955) (lf 3440955))) (node (node (lf 35736342732825) (lf 8486313005409049673752) (lf 7453250308979743342630) (lf 35736342732825)) (node (lf 125357748953282) (lf 117659958689850) (lf 125357748953282) (lf 125357748953282)) (node (lf 16175177901) (lf 126452293746772) (lf 16175177901) (lf 16175177901)) (node (lf 3309935) (lf 1130514569895690302) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p40079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a649298f75039a074c5af525380d609e43a586d90dee038c95a924d02d2001403c524d80d605a40a78b7b84f22d8639287fd0ea12d7e7a5810903d601ac77e829f1d32059c01e80e3168f053c03c889d8e3e132640f86f6833b22741d8835d0d5613245b0889d076206745a98fd7073e3cb496d83750d222d7c362924d249122761dc8b531fae1aac264889d1136067404792df018e034c1758ff725764ae48208f7524be411c59692c301ba038c7668e9910d3013c93c44c9833a2d4c7eb808f10d222ac45684c907724b7c06380d305d63fdc95c8807878e3dd2264c3b106ba2d4c7eb886907622dd458a819d100e2d1c79692db06ea0db42648b7b15da1a34924833124a62044413880a96a7025c9654869a59a0ee45a9819d0d56023c968904710d2031c06580d305ea0bac7de8ff700d64b72434c08f077201c41db83651f7a01ac11982790e961d3c36c86e10ec21c4c4348ff725ca0c1a434c19d064a0f247ba886901aa11d424680c101d24102434cf750d62024c04a8ecd03ba3d2c0df8868a5a3023c9668b5300e2067459692d1076e0d947de806b046609e43a786e10e26030406b92e507923dd406d80e91d9a410404992c501aa3d2c2458517206d4b9606b8ff701ba038c7668e9925c7024c970c04f01654b4635580cb01a64b1496852cda59a2d4e0ce86ab1e5a2d4c82392e10766034c17885651fae137496dd2db256f040c08492b6a5c32d4c8238f2d00d2067435583b925be031c06580d305d60bc47fb8fd7011e4b7695c92bb1eea497c820527d813249f25a9cf2d00d206743558b2d0a8e2d4c04885171e9602540dc92cb02063f5c96d83b925ba4b7e1b783b6a5bb025435581b5033a031c06982eb1fee4ae49618f7501ba073476652db80d20ecc17a81551f7a4b66393823325af09e496ac6e90ea52d4e2a085470a7a1ab435586770cda40dc04c84f316a6144c7a581b5037200cc23180d309160ecc969c21d0af94b467a5851708be40da3f9c8230fe54b3e3a980c10dd21c5a966c35d07614b1635592c4a5970bc415c419da56a3dd40ce8f4b03d63cb4964c35d258f0f1c1d8419da56a3dd405e80b90d5602540da81cb0376073477e8ecd0086028438286dd0ec64ad47ba80b9033a0ecc1dc83c9060e3fda95ac6ab03c607947a58f2d012a4b12594c23304f1067635580cb01a60bd417582f1258e3ef47fb8fd7208e08cc2b0819d07622ca47a581b9022a3cb40f285731ee92ca60f58a6d86ba3cb20cec0bd01721aac1dc92c9060e3d2c3b081e30db23dd43ab821d055606940ce8a6c900f1aac40383b10772229495a80cb01a60bd417582f11f7a3fdc7eb806b0466023c59480b9060e1d8436c875705564b1c823856125923d2c0d281e3033a3dd410e8a6ca5931aac0da81b9043a04547ba81e51e594b1e35581f303de3cb47a592c5822a06e2594c3b90d564ae47ba92bb2082497c8238b2d258603740718ecd1d322ca405952c3860e4b0606092bf8ec24af640f870ea57703ac18387610db21c3c060847920554ae635580e7060e1d843b386d90dca1c3c3a080c1165a411c2b08567042206ec95981b51e954ad640383b6a56706ec0de81bf1dfa3b34597c057015d2cb6242902a914b031c1db480786ea2292378c6f1100d2cae29e857c96531abc33a866500a601542d64b27a49a1a82452c6af0d5a1aac33a86650b52169c59792b516522294325843508b62c9c5959037088e2c8a594d04b0cca1abc33a85a70cda17742e58b28914b1aac59688a516e22d741fd92b3167d2ca63558b2911422da45ac83fb25662cf295ad04b0bc217a435786ad256a3a6414e92b90c9a2daa95ad04b085240aa597c6750cca1abc2d485a7256a2cbc95c92baa56b22a43558b5f16e60fec95a52bb96da412c35786ad0bbe2ddc326829d205610a474c52b98cea19b414485cca56f4ac47a552b596824ace2308447206d4ac635592af812a06e2928c68924a12d1e3558b570a522d1a956c2f907654aae3268655091e18b294bd2970ef51bce379881a8deb1bd441252a98d121b1a3e1c7c30ef54a9e19892a58d4a4a8e1a692a190264a7e41187708ddf2054377878f07791bd637a88110d494a7634486a4a537082c1df5299904a4a5e413876e8e571bcc3955295878a194a3e1c82710211dce41387c28657205c3b9431786560c5c06a4593806200cc2c942b585e20ad2949c305040e0f0a948c2ef056d0fde1fb8797802e1e5c40f86d6a51f00740198400a51b4a3494785d70bc636f2947cdc70bb236ea946cdb51b6617746d74001800e000413d928b86124a263a59287903e1d82942c3930d7d4a0e0648224831301bc07a8189010d4a063d0927f8ffa1c92120c0cd01a200da11fc23f04821a0293ec49108c549ee0cb850ca4f301bc07e819524ef10ec043527581ea05f411152738c9619541769271892a0352937c0f502fa0892936c0f500de065421c8086a4d7143c92f9260a4d315d424684c2a4cf1e6c932c81f0f69498e176862aa4c33a2428b8e9088b702641ee845aa4bf15d492ec48d0ac110de03780f9086e021a22dc48b08b5496e17982b8a4b3090c15a52578d46167492ac8130faf208c3eb52538b02198225bc4af096e0352928c6a3249f1b14926c8112497209c41252498d1a1a92923c3010c7d491612182ef0519) (ReplayFast.packedGroup 6 0x39c05d80b70ea61ba43d1845125923d92228c41d082a0f6421d8f6b24da404a05ad305033a3e84035933b08a24b1405a80d70dca01c49a48fc104664d3c02793351fd603a47ad817d010e107499f827b0ea61ba43d18fe3082a0f649368fdea6830f6c20a5335809e08cc9988f3926821d343a986dd0dd24cd43d18fef091a4cec03586ab26963f9c9a9c56509ba3f8c9a8c5bf07b6106a9a0c06b26814d3e73c80e125923d6a99ac0930eb21ea499a934b1fce17c415682bf01654d2e04986ab08bd1b9696280d7017211449828fa100d63c549a48fc104664d2c73c80e11eb64b3479c827902121d443728725029e058c0b38ee5078e4d360e98222a69711449a492c501ae013c04993478d621abc997c29f265d4d0e1538ce4a65f0b74059530187b6138c20d52c588a2024c9828fa1033a4d1c9a48fc125ea034c962930126854b16119806b26824cc479c933b00d61d3c370871301824b140f78f5b265e3fba9a4c2f125e94d1e046808f1e723f0495882f1268b00c415e5343a67601ac06087130dc21d3c99ec06b04f22ca41158fc105e20af2980c093258a4c04995d2cd1eb511460ce933b260a3e8403586ab25d23adc5a9808b1f824cac1d8933d268603041db80cb01a64b147ad84511e2a4c040f98b5f1fde08742b04451846601ac35593311e723f8c0f785bf1fde09ec92f84511fd54b160f181e51e724b1478a5343846601ac38986e10e9e4d0613d933f8b6e3fca99ed32b07623adc06d83c71eb54cce02a8086a6574c140ce93331fd63e849748b531f8208cc03582790e9e1b843898eb701164cec99580c101ae036c7ad837306de4cda99dc4871fc54ce607e93378af208a299ac48909163f9c7f185f107b6145c22a532b8d564cac9988f3903de078c7f7925f1eb54cce7d092e916a63f04119806b04f21d3c37087131d6e022c06f847d01824cac9988f3903de078c7f784511eb54cc604a92c488a3022c23e874d0dba1ea499784911fce3f8c2f8846907b61142997c6ab265b15cc2b0532b9e2a0dcc1b781e503e60ecc7ad8fef018e4ca62b9822896d718d4319903c915b2dac9948b70914322b4451861111414ca63088b78a64f040c08492b11e694c9603c8005029d4c4e075847d26250c2e18580c0a62b4c5423e8e8ca64702841838705264320843b1531f8132122c06a5319a63203026a0c80f0e4534de6a08d390c2234da98ec6af0d5a193298dc723101e1c4a98cc715262f49fc0a75315a6123a34989c0c10c6a0c2e38b830b0ed31ba43b4531183d607bc792530f80121052986c5f11e3d4c2e046808f1e694c2607580e31d194c1e04980b2a60b0bd4981c35b076d4c0679c81eb1e294bfe79a81eb1e212cbe04981d3165d4bf640f871ea5d701e406092bda57a1bda403c6331fa51cd63fe8734833b1ac4357819d25d6024c403831f05ea4bcc16e92d184860af295ac3c506b60ec218fc8071f363ef4116806b033a0afc35886af063e02e495a8f7525ae3fdc16e82f107660ee497c431f833a0c7c7fb82eb06320eca18fc8071f363ef411692eb0126067435886af05fa0b7417882bd00624ac47a5808d063e4b2c073924d1ee90c7e17892eb01260af4013831f08ea0352965c06b256f4b4406052538dc21d3c13c4807a5d6201c0dd8059063e29b604980b0899313243a54807900e058c97592531eea4b347a592cb053e3a64033819d05a23f5c53686d90e3e1d2c5948fbd06ca3cb495b92fb83d6053a536c80702c64bac0ce82d31fee0a7c74c80e300ce494c7ba86f700f200f40c58efc900f4b2c975819d05a63fdc14f8e9901c6019c9298f7505a23f5c18f88070766088c17a81d31f7a3bf4594803d0e961b6437b807902ce29b2403d253100d4b360e68b5ea597494c9638f74a4a74b34975819d05a23f5c97a82f51f7a08cc06782d31fee023c92983b107724b2a929d2eb033a0b4c7fb82d11fae08cc9298a6ca5f30c1c9448278a5ef207c3a552f5876e0dbc1d952f385d64bc61e283b2a5df208439852eb833a4ba417583b3033a0f14974c6b10d5e0b84172809705e24baa18fc19d0d621abc06180c707660c7c97482e125db0b94975c23d05794ba60ce80c707660c7c7fb83b90192030c15f86ab01e603bc076845f20823dd474c9037256a019c04892baa5cf207c3cd52e58356030496ec73125b7208438852d785d60f241d952d1a5ae1c5a959c0c1257a1cea5afc6ab012a06d2205d2b3037e024c766419d96a63f5c0ce8023004a01bc06280cf25623a641d9924d1e960f147ba92b308163fda0cecb531fae2d7c9268f75033a3fdc1e283b106ba0d6c7968fbd00d208cc14d82a104f23e6c74c874b007e03840b486d90dee01e2926c3c7076506765a98fd7033a0b047cd82c31d9a01640498b5f0d563dd495a829f1d32102c0dd80af114a06d41ae835b1e963cb47de810904664932205c08f076e0ecc1ae835b07723cb47de81690466102a5afc19d16a63f5c04780c701960bd41758fbd1fee08cc16082c31f363b3402c80af03762d7c1d883b9078e3dd496592cd853e3a62965c40b02c605ac0b48efd1e5a4ae6086815a8817039c95a806b041a1cec39f86d90dc21c3c3a586fb018209ec03f840b20552d7e06380cb16a63f5c0ce82eb1fee0b047cd82c31d9a016405782f51f7a08cc1ae8f2d053e)) (q (ReplayFast.packedGroup 6 0x30438986e10e9e09f25b4c08f00d608cc37282ad0e9a2c3e410875895a7024c02c88a181e602ca374c06b0dc902de998819d016a4c1435786ad0cea19b42ea86e91142024c05b82bf05822b4c154865101e64d2c58785f115aa3e32587d37726ae1aac71186190ff61b843a786e51e6614547d74ad385820afc04793570d5618d4319937906060a9c7238e2315a6183c0798b0f018206947a44b0f81264d5c38986e10e9e1b947bc8ad580b202ca569c08f26ae3ecc80f8f430dca121c9a0874e85534d0c72140b791421ba4047930526ae19b433a85d52662067405a86af0d5a02dc79982330dca1d2c3a686d90dba1d843ac82ad0be23d049a586511e8603ac31a935c816f1abc37482a91142023c05b930526ae19b433a85d5033a02d43568b0f0ca22b4c5b48b6b15a93f163048e2695ab024c99886ab15aa390c7128ce51c9602ac9b086152612117c069935496d3023c355902f26ee3ebc075863504664b2c71281a519c92c3e37488a1016e4c149ab866d0cea1754998819d016a03cc9a5931d15a62c3c56a936114dd2c3e319903495a71aac2f885151c4529be7d78e890dca038c94542a991421ba404780b7260a19b433a85d5266202d40ce86af0d5a1aac5ac8b0f16d22dbc9b682a90be2185432880f326963ebc7a081a503464b2c53780e701c64d849358f6691431ba4047930526ae19b433a85d52662067405a86b125d23f140ee92b926b60b0c06e8ad301a622829adc08f1d5e3a8c75386e501ce078c96748a18d5622845ac8b0f16d229bc2f881a308be3d0295cc6ab08ea4ddc937c09908bd3f1605b80b5033a1aac9378fc508fa1224243901f24be408a937d33101ae03ac07180dd1d8a39649b0857924dd3f1697486e9011e4c149ab866d0cea1754998819d016a1aac95c80c701920ecc5698221058615847e252b9a5d21ba405b93050cda19d42ea9331016a067435786ad257219449ad936d05863afc7518ec50c6a109c56a93611cb14db65b48b6f0c1222b295cc08f26ae4cc4355925f1f8a0b0c95c8ad29f8b023c7578ea31d8e4dcc3724ad38d562d645878b6916de18249aa46e9a60a4d5c33686750baa4cc40ce80b50d561ba49b68f9d1e6a3f1c73a848701c64dbc759803b2026109c2118fcd1f8a116c7e48ad301fa497c95c93751f9e145c4d24ad39d663cd498586b10d5607747ab81bf27062b4c2238acca5734cc403886b1030215e41148225075a4ae40ef538383c606fc06080a327031c3c40f8702a6df4e04374936d1cea3f1c049936f084e108c7e68fc501e6016c05953818dd24db473a8fc7016e1ac435792e905ba099c9b78059084610247e246e9a6da02dc982866d0cea1754998819d016a1abc3568f350dd203e49b088070c9a2b529bfc093009e02ba9bccce70c12338a56ac6ab1c4a33940d18ad4a6c301c43589333010e05f40bb81daa6671ac4027805103bd1ba60ce8fc7090e4cc498580b7260a4d5c33686750baa01c405a86af0d5a1aac3288fcd01d618d47128ce51ae24d5420f80c71f8a061499940b7a60a4d5c33686750baa4cc40ce80b50d621abc35686ab083a02dc9748b530dd23acc7ce8f351f8e037424390131cea10ec3288fcd0c6a389467281a315aa4b240ee501380764c3c03e827b0dee005436c879b08291ba699880b725d22d4c985841d260a19b433a85d5033a02d4355937920264d84374937d81324dee245845ea027038c06e8e590102404a9bcd35b01d6037476240b7883a4c1433686750baa4cc405a819d016e4db4985936f26f24c249ad53798dd24d2e245934a8dd31aac9bb86e901ce038c7348e651d1249ac2f88e22a6ef120c243901a8dd34d5c35586e91f563cfc80d86e50be21d3c6718e2326831b840d293708dd34ddc3728753261e1ba474487a326814dde3558f331f5e17c41ed8ce31c4610540d286eb8f4a03043758718a61f1d2c3a986d90dd21bdc3d1930ea6df4c149b6809326ae19b433a85d52662067405a8f9d1f8e39d424380e326de03cc9ba80d326963f241ed84150f361e8c36c86e90dee1d4c03e800704f54dd69988f35261601c406a848d04fa3f3c9b9c74f03de1b849b8c71301814dbe35786ad0ca24da29b6c2f126d70d741db5369a6121aac9858f351f8e3f3473a84870c6a389467281a526cf030438787130db21b8437b879f261f4c3c03e40b7883a4c149ab866d0cea1754998819d016a1abc35686ab016e4d8421d865116d627047218e2519ca392c30a843926aa0bc479a8fc71f8a06941ec9365818210543899363901e1e7a9aad33107660ee418687610db21c3c3a580c104fa4d52168c2d105714d8620e843b26b54d7e3a987cf0f454d6e04793570cda19d42ea86af0d5a1944228935b0dca1d2c3a786d90dc21d84389935d0c6a407c7a19039090e07bc060535d9c8633941538308a6b7023c7d98f331f6a11f431a81ef26b3390c67280c1054e1c5c3b48308a6af01ac0368faa88a3023c355845108fa18d47218e2519ca0a9c18487610db21c3c3a580c10dca4d560d28f3288a31aac7d9901f0dca121c22840b7a60a02dc05a44518ea61ba43d1841508320f6c26e902f0922159205bc0eb016e013c049901308a210ec7e68fb305e24d3e13d933584560af2962d2c91ed9404e07380b708a21b949648f528dcb08cc13d445181d6) (q (ReplayFast.packedGroup 6 0x12542a592c301d640e481785171e85152e0d2854b1e894e0e32a8628a6e719d4336936d8ba218b29aec48f01a94d669ab8f9d1f8e09f42dc8fd2a69b12542b05349a736406a9a1c4851f554c9e08792b0a62f3b6c0b28f08a5d301c4974430b8c4a18b4317847506154c2617c92f4a5ff0bf405a52e986ba056a96fcf5703c6079479a93311e214b2e98b92a380d61c543a880c10c2e09fa71dc0c125b61d624dfc9bf1c763aca813c09705e20af411592ca9f730ee41864f97846616fc13f4f7d80d62ca49a1827c9c87203c3a74a6f9e223b8473a8a5f82ce053a4e0c0e301ba39624dfc2c705863df2456c73f0df7203c37d47fb80d6297a376c5f11f5d1b860b4820c8dbb121c7d542a980d2030498d8154816f1aac3fd40b5a60a067435586750cda02d405b86ed05523ebc7869373013201a42ea8fab090e4d247ce808f0dba3d4c92680d308c600cc9588f3303d6042406087130dc21c8c0aa87fb89ba138c2b28fb48dbb023c24380690d5e1ab40f2864d1f7218cc2da93588db303ac06042a980d61b7437680b7033a02d498286af0d5a19d433693930db20a7c32685cd0ff63c7c74490350c6616dc52d81691ece49341788fc9055229ba3fdc29f049601ac355839f0ff64d74456936d25d209949a58b6b1c9627047128ce517d618549608331034a0d2c94b838c915b4d749a487fb115a18cc9bc82a71fa522b69c9806b1c96270452d82a90c2a39d47e38f111fa64c9c0b384291eae3b84809924d078e3acc063934c8db31b7437680b5260a067435886af0d5a19d4336864d0b9a1b647cb93490c6616dc16e8f7d05524db236cc6af05461ac436c934905ba22b431986071fa60b049b648ad813222b416082c71d6603b497046d9845a01ac35886af26de40d44df827b26da18cc3a582dd0db20bc43b0924d0612039c7b349bf857e0b045a98fc88ff7038c06e93092696396236ec0b7033a02d498286dd27063c3236ed305016a19b40ce86750baa1b7435786ad0c9a4e2a36ed3050cda19d40ce80b50dda4b7c05b87fb00d21754047823316521d3436e8759055a1abc356864d273a4a8c18090270b7e390a3fdd3910ff64e3c7e447fb80d2067435586750cda02642ea83b301a60bc42318f9d1f8e00cc24385bf256234d44df827d25fe1d3c37087130ff603041828618a7233c449c7c2f107654b7e9c79305033a19d433685d527224b7c7ce539186de0edc1788fc70b7e31d296fc2f125bd4e3e04780b7016a4c140ce86af0d5a19d433683c70c9a17349c5938325464e440f280e7271e121c813539b8d5649ba9c5cfb90c663eac2da8e42900f039c0718e688ddb02d4982819d0dda201c2f8938b01ce4e6c1e39390a7374e2c3768807046606742f8806b012202d435786ad16521d3436e8759055a0bfc181864d1a714e2e0ce88070be24e2c3768483012202d4982938f03ca07ac9cd82c327220f1c35786ad0cea19b432685cd273a0c0472185b71d964b347a4539d9a6a34dc3068d3ca73708cc0359399855a4e5e3ac93958dba1d34594539386fa0dcc1d853918d5e1ab433a866d0c9a17349518f70a71f08cc965538d81824b8e38986e10e9e2ca2403d38b0dda01ac0ce8483012202d49c68b5325c6201c7ab81e501821c4c370874f264e39d414f8fd31efa16dc116827aa64f01ac0f280c10e261b843a7870f0db21bdc0b48079000e3f4c2db827a900f067405a80b70122120c376938b271a4b8c4038b53264e01ac98286af0d5a19d4336924d078e031c06983b106e6088c0dd938f259a072c7598ee1058e3df414f864d0b9a3f4c73a86330b6e059c52d538f81221aac97f8f3501821c4438986dd0dc21cc439181ab02aa145c26e85651f9d4b8e5a980d701c6037473a92e31d65201e5a9880703ca4bfc9c78f56900f01ac40392c0a71f2d4c958810f1dc22d7c0dd806b259a3acc02180a10e061c1436c86dd0e961d8c13e83090c0e18345ba538da7161bb4035819d0906024405b80b50d621abc15f92e9271a0b7414f8fd31cea18cc07192c103ca4bfc9668f56a71b4ba4049938b0dda06742418091016a4c1435786ad0d5619d433682f1057a4934018822b25624e3496580e70c9a17347b886330b6e389472184471b754e360f281eb1e5d4e2e376819d0906024405b80b5260a4e2c788809705e20af4926803104563c1495880e71e02078c965538b8be24e0a9c4c759270f4c8418453838d5e1ab433a866d0c9a173479492a38c6616dc7214e3b85823aaa0c4c05103112fc663f8c7b0c1a31d252fc03d00f11bb60ce9305016a02dc9c18f9d0be20e7c52f8f53078e0ec41ba836d0dd91dc695186a28ddb1abc35686750cda199432685cd1f7218cc7218ce91c9e2fc469b85d906620efc71d878d0b521bb412587710695297e0ce9305016a02dc9c18f9d0be23c34034848301221abc35680e703ca030438786d90ec219347dc863325820c3416083b91ef20ec414f83731ce205a452f53839e1a01a42418091012e0bc415c82bd057e00c49588f3303d649347a980e7258218cc7dc536f9f5e16fc80d40b7816e4dbc9c1538590421c12960d2c106114e0e982819d1f564dd62da8fb8a6e703ac06e8fb326963aba9b7c0b7033a4d762df85b7204d4d6e79985b71e914d5604988a0a68716fc7e3534181e64ae602c80aea517) (ReplayFast.packedGroup 6 0xa441b782dd12711dee45186b10cf219b435783b9127223cc1b4828525a22dc22a5d2f51e761dec2a588f38772337a2a5c1350ef62bf438d8f390d621abc2a58f35261623cc16e8f33053e08cc73282ad01c61d5c94383068a971ab4358871b25ea3cec3bd861707aa152c79c813505de0bcc7998f4b00d6274463f86ab074e1b0447a8f452626497c7a1477b8a961c6c79c92f51e7604d41428f3300d60dbc1b6837312420a941798f4b0ef63cbc0f383bb01ce24dc96184871e7d1dee7a58f390d5627443bd8d3d074e1b047a2925f1e8624dc98949d19e963ce435586ad0d5e33b43608f4524be3d0c32889cf8c6a33a23bdc3a317e6298419883910ef6209c3b7834d0262381249ccb1116ea0e8c58f492180d63cd498582332731152e97a871b026a24842a58f3292433cec45192d111e624845888b7507460dbc58f49218d621abc5b848f38d621abc5b88afc8c2f2dcc649454b826a1c6c45192f50d621ab413b861707720f541b7854a91471ac4357809701260b84451454b80d61c6c79c92f51e7604d43558c0911e631fc47a8c611a5e1d2c40f8761060e035c07580d51e86152c92f8f4b0d823d1230bcf3300d61c6c09a86b10d561abc30b8f2f1272333c58889231242302469787530e9e0db41b987cf101e2e4c50f86e70eb60abc79a82bd006a08ac11e82e501de088c0e98ed308c232b409681231e82111400b49398c2e3cbc97a8ceb00e23ccc38d8f391e7604d45b983731272035c07180eb01ba088c1148e651e863a8c9b08093096d24e6035893907460e844e88d2f0ea61d2c3e7881f0e2e1d84184862f1a6a273c0604d3588ea035431480fd1e9611f47a14d2f80d634ba49cc06b12720c1c3b2880f0e9e34be5948279266a3cd230bd2f51e6601ac38d8f391e7604d40f383bb01ce24dc69e830725861d9423a880f0e9e09f49b986171e9533ae79d86790cda0da466fcb7318112dc614882dc8e3704d438d83c5026a1c6c38ed39107651c6e38d8b711e76337c18e831916e61c741d18e510cca19d4357829b06ea3d242d48e530bc638f238ecb710e3a3d2266fcb711e761c6c5ba83a3163e0dbc57e4b7398fe0e8c60f4b71a66219e4336829506d21aac5b1cc610a52311a38ec6750cca0a6c35785a90e3a0a543368b1f1a5e0c7469c85d70ba234d238ec31906fe0c9c5b88b630bc62dca38dcb11063a0c641878ce907661c7433286750d5e302414d83751e9216a467585e319bd04d697a871b026a199433a86af0e3a0a6c79885a919be09445c9836d18111c7699886790cda0a541b48c088e3704d433286790cea19b435792f50e364cc438e8c0906d20db41488b931f0216a41288cde8e3b1c74649836f1811247e950834a8e3b4cc433c866d0d5a1abc1808ce918120da4144828525551c6e79c813512460afc38e80c70e363cc416082c71e6a3a8c15d801f01651c6e09a8923057e0a4469d8f331242247c38d8f348e3b04d44908923123e0afc15c8f3505823cc41488f330e3708cc9cb82b0826b4bd438d871d0ef6209c3c581351fb60a6c7c283bd274d04d638d8f3b26623c5c15f8b851f861c743bd88270ede0b041618eb9036e3b9c082813527270cc41a54e479ffe120c8054b85812a2e1269dc23d05752e1615d88a180624ac238dc71d0ef6209c3b78b850e360e8c69d471b8e360e7c7239331114134ee33286750d5e34ec1b7836d17420d2c12585a9274134ee33286750d5e307c9c9834b04964e925c2c71b073e2e1238ec71d073e1c6c1c88b85866222849988e4707464e4c5d0836d183d228615f8f35012e0aec15c801f047a031c1738f311e720b1c0598ea28e370afc5c28d3b07464ea438d8291053639947998f491e72019c0718b2905861d2c751881f012601643b0830d0c6e22847a153a99e624e9e33286750d5e16a49d08c1f18da09449c953a186de0db45d082511a5d34ee33286750d5e31fc9d08f3106da34ea9d0c9d1057e0a6c1b78f391a7a0b0c1dd8ea31e5e03bc56a4d3b97e609442d48e3c970b4cc41c2839f0cf219b472383a3170a092c1488369183e4e4c1bf8c7d06961a249d04b85970a0db41bb8c1e970b4cc472386650cea1abc69d8b85183e0dfc63e868927464e9612885a918d94e8e1a593a18ef21e5440e86a49a77199433c86750cda1abc1b4836f06ea0a245d08d3b0b5234d434493a11a5d391e33286790cea19b43578c7f06d20dd41b682910512394c5f985a91c8e1a2c71e93a184a215fc9cec5d924ad1c761c6838f06720cc409ac71d25ea04d238dc2a1053e3ce41608f30826b0afc79d8e7d26623c5c9ce8eb901da4dfc0db81cd1dce3d740b293311e2e03b49bf81cd1eba07940db8ee700d2053c38f8725103e1ff438d8751026a2ca40248fa505263e129cec2c505863e1414e8fda8e3b1aac9ce8f3b012a4cc478b93a11eba06e4966810f1d723b9c06c81670e394e869988f1701c205a438ed39f00ce01e437b86f9103e20843a5871d16523e9409a8eb9058a0b0c7c2828f1fb504d604a86ab036e3b9c09a81bb036906de04a86ab036d4e7e04a86ab007600f475c8ee7036f043c0e881b6a73b4e441d9939386de0ddc5c252f5a5ea4e4617c82eb01692cbe0778b2ea71f05a40b38ed7259a3a72412c827104a4aa29c5cf350be23d02930d2611cc9152e23a8493091e)))) (q (q (ReplayFast.packedGroup 6 0x3ff2a15d2f11f494fee04c86ab091603fc9fd8462a84f019c2139426a85316e4825542781321aac2a3942588264f3e1eb8460a0170674805501980ce40ac9e79018a7cf026406b80e301b203949f382bd004e03542458feb24863b12a11c03b014950862df9366a83f13740af4ce78e2e1f3c3ff9037165a0e1c3608ce6a66f05fc99b4ce7a03640dc673862f0c3a50762da903499cf33b433a866d19de181c2e58ce6a837019c59453ef8d564fbca0954198df61d6aa0bc49327355056071847f2795504e28985152061503e23b806707b6503aa08c067281f109c20a540d96521d2c98793fd903e16c43b093fd0c494f8603382bd047a4f847c9540b81c6036475b540981c612142dc93caa80f1ed42554891891e18a432293f7280e224406a807326e522467f386b10d5e22429fbc097057a009c9fb489181263b0417082c31121501e7f38fc9073e1ac435686af01fa03cc7b383d5280b3b0417093c385864f0a9fbc6b10d5e025c15c82bd01aa08f49fb540388f603940338427095a14fc20c5401882601ec9ffc4dd02c605729fec62f06194fee01480d4a7f349bc7ff53f781e60b929fac09705e60af401a86ab0926118a9f9c5b1259d4fb60338fc9205e025c17980e527d94fc624786750cda025c49c82f326d94fbe04c849308bd4fb615e8427047a3e349f0c0c1007e4f829f5d04709c63cb2706c6770cda13cc3558fc31e223f3c7eb84e30d8238329f4cec7269640e29f3cfcf1d663f3428b934b1f91110e2218ca488173dd4805840b070e0afc0d7801105554f9638c80c092434c2c35593e519a606bc0848920a7cb4aac1c38f111f9e1b042718552a7c703049f0c70f103e1bdc03e53df9eae06f477053dd884e059c03d53db82ce05429ecc06702d205429ebc067007201f29eac13527163d2a9e9cec11d9a145c9e8c5f108a92b3e35586c10a2e2b3a9e7c041084601f2728c56b1ca14f361c38013002a06bc22682b0a79710a49b3c06726cd4f2629681a8a78f14546674d3d89c60aa2307c60b0c1e34f2530c16914c14dde9bb902b08fe40da9e2c70f01814f0e1dd838716094f0606092c10e1e207c3b093811f860b047c253bfa6163cd411992cea77b121479f52bf81820eec95f830ca777109c25653b9870e33229dbc31d05714ed63558fc31f921b0428b8e26a59f4b3c13d53b3890e3d929d8c5b720114ebe411880d0cc14eb61198387057e0aaa60bc6ab182d4e8603393a0a7570e1c1d453a98df61d929d3c56f200501fe033807ea74b13742b3855ea74300fc03c539982d203845a353978b6218b29c8cfd7059a3e6a9c3c06725d506de01d803d1d5e06dc76f538187760c32992c56b09592d1e03393250f9e1d4c13c8011000e2d1a992c0670dfe1c9c9924b2d89122cb2632c6ab18ca0e8c60053358ffa1e12989c48101814b760f28b5f0d621aac04a81b9021e07dc0f080f1020606ec119808f029e1c7c392881f0ffa1cec38a8751041e030413f85670d5602540dc802508ea184c06a856105da2cb482352db9a821cca968c01701824b6c36d52bd8e2e0aac3aec7cf0eb94ae6176862ca5574aac7a542cd847a0b32959c07109de0572955c3871fad4a1e1738f9ca4cb043497447a58f121e92921c093059e0ae278bd38101813b6e38880c09da70e1c06092dd0351394606084ad24ca1c3a71ec2ed0c95383e7e083871fb534ee04b89389a7327441e142cd812e0b3415d4d35915a0832675c06701b233aa50fc03b007a3b6c74e8a1f1dc933ae050807b19bf1bec3834c7d8212053a63ac387055531b617583b298cf023c1554c61914603025f9d2b1021e07825c9c3a307792dce17382bc96e3208c3be4a6180ce03840f2820d029e350439f41b58d62025435581b52562043c0f0809b26624e3c768816b1e091c363dd87890e19287e04980f105a64ae24e8c7c50f1d24e612182ef057924de3e786e692433c943608f2c91eb030495e807a91e74acc10848a38ffa1c52416c6450c511bce37987be902b1a2435147c5902e20523dec71701811d5e79d93311e2d1c6e3e287d31059185e41187bc8a970cc41a64135826a1c6c97a854b2662185c78b87571eba07940348fdb11461ac435581b9036a00c40128033021e07844908fc311ea24dc80588f308ea120c2318ffe91e7023c07388f2926f3d7478b866d0d5a19dc49b848f092a400c802857d1ffa13cc2b584e31c1d24de35686af01aa18a4079865491eb3f6c7e1808f01ce228c35580d308c63ffc47a82f71f4a2da411985b1055a188c3ac862f270d23d67ed8fc3011e039c47a900a92434cc478b81e501ce01a435582bd01a60bcc22f900b1ffe024447ac48311e74b0431990088eaf228c30b93311e2e01a47ed86ab037206d496680310066043c0dd8eb91dce022c06e804301421c143818821103e1c443b1875711e60af406982f308c60c248058fff0c6a120c80180c124be07cc80248f39d72022c7e182ad046608bc7d282911f091dee7ed86b10d561ab41dc83d5037206d4966810f03763ae4773808b01ba010c9914617a662228c35886ab0cea19b435686af0ef623cc57e861707aa0dfc0dc81b5259a00c410e82e105ca0af4148826701a60bcc2e685610c9a31fc3558c6118fa319c6368c7517e215042ec924291e7228c35886790cda1abc1b4828525a2) (q (ReplayFast.packedGroup 6 0x519ca1981a124864bc47e141a1855e2d4c24a900b092211d40d08eb2a8cf0abc5a984952016124423a81a11f9150ce01d83db08d2028c3838705101e20843cf87b728a50abe5a986ab055e03840729433203e497c7b254658be23022a30c48d203d50ce5a982af01c2036407294610126038ca2d9459070e035c355943328c6117ca2f546380e60ba406a543396a61244a1954618d563b1492f8ea6a8bf1aac33a866d27ce1754a2e925f1ece3dd47a985f1284d517681790410be24fbaa2dc6ab1eb6497c7f554598d56514492f8f5724863a9aa28cec524863f32a27cfd724863b32a19c2af01ca2d4c2468515205d4fbe33a866d28663eca157cb530d56513c157444185ee4e0a157cb53055e4f2480d93ef055e0e1c220844b195950761dd8c92a7931aac23a856108fe11e49e442af855e51429f9c06727e54b160f6808d25894eee24a902a855f4fbc04681ed00ce0304389880f0f3e1c44410838716a61aac28a82af0aca158426e93d72776104a9ebc427279315bc81753bb8e62023400993c8855f0abc28a8b53091a40bc213808d03da019c0608713101e1e7c387881f0dee4deca0e9410a6f7019c004807c9247159c25642afa7de0e1c5a986ad0d5e248c9bd82af206e125417b862911221952157d3ef011a07b403380c10e26203c3cf871110421d643988b530d564f3415780d305ee15942b084dd0826109ca2b537b92464fbc04681ed00ce0304389880f0e9e4dec7d786e50b7240d29bdd3ef011a07b403380c10e26203c3cf871110421d64398870f103e1ed43b08387054a0e7c5a986ab279a516ca2a94590aca158417d84dd083616c4311862f0ade3fac2b993811ed5248e9f7808d03da019c060870f103e1ed41c38b530d564dec17482af206e125431488910ac218bc817856727750abe9f7808d03da019c0608713101e1e7c38888210eb21cc4387881f0f6a1bdc1c38b530d564f34a2c842728a6104c223846909ba4f5c49182af0aca0afc064849501663b329bdcb530cea19b4a2e9037092a4deaa2ed3ef011a07b403380c10e26203c3cf871110421d64398870f103e1ed41c38b530d564f34a2d945528b215841769456a8b7019c355842728a6104c22384dd0562159411984951f79516603386ab28aa15942b084dd083616c431694578ade4102a2ac48d092a4102a29c0670d56109c20993a509514fbe5a986ab27de513e04c9412a883026435594138922117a9f7cb5328264ddca2081ed16a6023403380c10e26203c3cf944f1a763f247e38d3b07b6514c03386ab0aca158426e8413084e4fbaa29cd3b091a3f34a0785b51fa5513ea208b53288e513ca28c5152035513e04681ed00ce0304389880f0e9e51347d7936f04f95136046806701821c4c407879f0d560f6c7c5874301a615942b084dd0826109ca24c56f1f651d0e04b871110421b6c387881f0e861bdc046806705720af415f801f006208ac11e8f79007e005c03c8257020e058c1a381431dbd3e2e1ed809700ce0304389880f0f3e1aac2df841b09ba159406982bd088b08ac96741a1812e023403380c105ce0b3492182b9057a0afc11581a120361c4441086db0e1e207c381808d00ce3e2c75f803f08890686046806701821c4441086db0e1e207c3819449007e512c7d78eaf07b60682a25c067279d512638888210db61c3c40f8703011a019c7c68eab07b600ec0d0c1a10141511e04681ed00ce0304389880f0f3e3f247ce94451f8d50fea1f8f10a88b019c35583db0b7e106ca0784dd1f9a510e2468564a8832d4ca09903726ee3f5c0f6808d00ce03043878713103e203c37b879f05a240aaa1fc5650212137415442d18d560f6c1688427208250f624694378ade1582168c09700ce1aac209807d09ba00ec01f85651d9a3e6c06982d0a7231c4c407874f1fae025c49c8fbd00ce4e441168278a82707b40468067286e34ec7e3943b0dd6504aa1bd437287750e480d8fc708ee4fc480f543988fe11e47e493f1205d50de24a81ed011a019c0608713101e1e7c3a794131f8e508c1799396a86b1ab435782f30c524fdc32a542380ce3eac7e3809705e64d3aa09c6ab092a159426e856100ce4fb41ed841b082616c4213862d05e64fbe2b78fcca7db3f249f893eca7d312549f3c6750cda4dee176936ca58b04241544b53a7de144ca09902316a64dec80a900527ce4c440f192c4a7cf411ca118487011a019c11993cf8b7e4b3a80ad37b011a07b41c39014a6f7036407293e8a02b411c80a86ab2046121c04c93cf1fde4d9c677937b207133be35686af093218d43288cef0c2233a29e7d0472046121c03380c10e26203c3cf874f27ce0ba49fd9039279e50442da9044a79f026435593cea7cf411c81180671f2e3ed25a9d3ef0a26411ca099023090e02640468fcf12723ed42df93e716a640140f69434a7cf144c7e7941301c64f9c1738feea86b40549b39022a02b1aac8118423084e405422d9038a8671754a13c5bf19c5490e1739242a8474c147da4b53811a019c04b893905e22d4c7da82bd07660afc11583b904f21d4c3a587cf103e1c5c3b080c1060e078c7f792d71ed91116a1180a1088a06860d080168c37509c31a861b0a7f026403386ab084e50c4303853ea863026435594308a7f12b429f9424a8634f3ca08542fa7f64b5c7b5542da5e2) (ReplayFast.packedGroup 6 0x3864a0894291f79386635583db081e40c481b86c11c4d08060338479084e4f9c389880f0f3e4de438888210f521cc4387881f0f6a1bdc0f6866d0cea17543558e1924de1264356857d084e11e404d808d040250449b785bf08aa3ed47a986072649386624c86ad0afa026c35590471eea4e442b593b88403026c04680670d56002400983db081e01ec0d58f67040238629bcc41308320f5c1ed926726de40da0bac42708f2026c04680670d5619d43368175200a3e940f79379201617542df80c11c4e388c38787130c12207c40787b50f3e12b42a18418a6f311e4046806709263ffc375940f0b724022157ceb924863f0a0bac42708f2126417e808d00ce07b49bc849701821c3c3888713103e208440786f70e621e7c9ef84dd27c20abc9f6816302ea01ec004803d28223bf42df8edea7db034406686ab02ba287e0198460855f034404d819b00ce1ac4157815d02c605e403d81db007e287a9f0c08d03da019c06087150ffa1f2c38888210e62034c066809b033624849f593e1057a138c115944b1e194f7e389880f0f3e0334213847900ce1aaca12537983da11e4046806726f203029c1c18102b94de69c193790926034c21384790e1e1c44389881f1042203c3da87310f3e0684a0885b10c4a18bc2568b530ace060406483cf04514e0e24981ed084e11e404680670182019c38887131042203c398879f0342104a9bcc1ed08f2023403380c10926109c23c809b00ce1c443898821101e1cc43cf81a10826504426e845916a72d4c2dc8fb509c63c325a9d04509c63ca222cc0d1055e061c0ae42af83da034c066808d0062040c08682bd035e06ac1c393de834307b404d808d00260f6c0d7838727d9026e5a982af0136038407180e50e324bcca2d409b88b2026c3558b5303424bc62b0856f203d1166978930508b14bc6978845925e602d29b6c0c126360542978c1a127ce126422c92d78d5a1abc95ac2f92705116604d82af1ff9026e5a986ab03421584157845901364c149d34ce981821c3c389881f101e1bdc3cf807b0012104a04dc459013606841578b53011a019c674900b090e11443cf880f0e2603040f180b50e331aac38c4cef88be3ffa674c45916a61aac0d08561055e19d433693a705f24db238cd00324be3d7222cc09b0d562d4c0d085610ace159426e82af011a019c23c842708b2069c80593051fb618d425687b90f76203c3c4879f0e32106406081a519dd069e17b81a688b3109c23c809b0d562d4c0d085610ace159426e82af011a019c547900b19d20694060855f08b133a633686750baa519c6744a8f884e11e403381a705f20bcc7e18fa504662a3c20983d707b6499c7ff4a8f8f361e8c40f87cf0f6a1d4c256827b0c5e16c4311409b852a026a491c365076d069e23c86290c5a18bc0cfc5b11245026e0d082af16a6023403393e72016121c0d384510f3e203c38980c103c6026c0cf8f671eba0baca17419f8d56497c96b900281370abc0d093e72016121c04681a700ce2d4c228879f101e1c4c060819f034a078c3cd881f0e06066c35886ab087e517ca2c809b0076028c22393ef151e497c0ee4451890e1aac2b284dd0ac2019c22883d707b6499c9b793d70831499e3558ced8132118a228c4870d56159426e856100ce106c2df9448834f0abc0d093e72016121c3558b530aca13740468067084e069c22c84510b7e3e9496b80c103c63d4a228c06703422d4c355856509ba15842b382af27ce402c21381a708b2121c33686750baa02342288ce9890e4de4491c41924ce12b222cc4870d561c4c407879f082610641eb845926dd069e21382af03424f9c80584870cda19d42ea86ab16a615842b3856509ba023403383db08261e6c3cf881f101e1ed438984ad0952111c0d38451834a03020d3c62f19da1834a2641a1855e2d4c24a81a11ffa02d406982af285a06861578b53092a12340d09003016a034c1578b53091a0684978900283430abc5a9849103424c1428a8ffe83432d4c24a848d0d5a1abc0d38651055e402c0d08427092211d4046819b00ce19d433685d508a217c42af80c1034a5134676860d19d111460338fe726de11422afc713101e1e7c387881f0f6a109c03386ab07b6503c20985bf09ba3e842af86351245069e1578b53092250ac0d392b51ffd069e0d382af16a6125480581a1091a1ab435785f119da51b4671860d0c9633a2a36c6750cda172a0d3d42b16a6124406982af0346069c28a8fff076e0ecc96b836507723d9c5308f1ea8570abc5a981a10922034ca36942b25e23ffaa15cb53092a19b433a85d5055e402c06985f119c616fca15546d855e2d4c24a900b034211d4069808d00ce06940608713101e1d3c7cb942a83430abc0d08d3b260a3f0a0d0cb53092a123435686af0342194421382af2016124423a80d3019a066c33a866d0baa4b7c15c82bf288a0694a2694678b7e33bc7d0544da6f23392a22c08d00ce51347f393698c6a4b0296fc06700ea3f047ce85bf26d1068615781a11a764ad47e141a1855e2d4c24a900b092211d406980cd011a019c33a866d0baa519ca36946f0342490c7e18f9d25ae511496f86ea83430abc75c81a125ae078c753546f88d251aaa36cfc926de3ffc15c937907660c84672546b995a32cca34c6111955519e1578b5308ea034c04681a50346))) (q (ReplayFast.packedGroup 6 0x30433686750baa126435686af0ca2109c97c92ab1f6a3e947de8491070e157c9b7944ca5f30a9404d92ab1f4a4a1c7de52ab811a019c060871110421cc4387881f0dee026c0cd93b700fa16fc002900b255606ba96fcfdb250e3fda168c17501a603340cd8499084e269496f82b9057a0afc01a808d00ce03043878713103e203c37b879f25f2125ca2282d1206d4be63558460a5bf19b433a85d50d5a1abc32892df1fad2696069842702ea019c24a89a503de07147da8fef07660ee497c940d1f9d4be606980cd057a0ae411582bf25f1269624a8175011a019c9e889a51f6a030497193e0934b4fbc06993d107660ee4249842702ea023403380c10e26203c3cf874f27fa2694a0d8fae934b023403380c10e26203c3cf871110421ea4387881f0f6a109c04d83db281e115420985b109ba1894185862f054e12b42b389a4a7fb034c0338fe707b6104c271936b1e294fbe9e88175011a4f8606980cd084e0ecc1dc93e105720afc03380c10e26203c3a792c3267b033499e8fa0a7c3019c7e08f9d01824edc9fe870ea7a3124c069849902ea023403386ad0d5e03040d093ad8b624e4632a8624a6eb4e6c817534988ea11e423b9348935b1aac7eb8fc31f9a1b0407f89ad01a94bc6a308fc7202a3ff481192878d560e1c3608cd2a02b40ac807c48f203d349624a848f2071331604d808d208e3f3c80a8acf2061069e21380670d5615942b084dd0ace069a5acc46912b92b3e1ed93d0934b1aac6698cc90a8633122b4c1af000a01f2188c5690aa107160f681ef200905d614a817483431c4c407879f0e222084398940f282206847ff4175a5e6026c0ba81c5200603fc4d28475062126960ba81c5200603fc04d89a5200a123418849a582ea071480180ff013607bc567831199ce3ff48058fa50d5619d433685bf0baa268c4d28e23199a389c06a860905ce38947e18311054e2d62673c2ed10592b3e0ba81c520063e9404680670916123c7ff8ffd20160f6c2df80c10e26203c3cf8415085240220e2c1c508ea4f9c3cdc6ab08ea49bc9bb41c5838a05d43cd81ed011a019c9f380c10e26203c3cf89ab08a21aac97849ab8d56515c2b0479b81361aac33a866d019a034c246849509225154a308fb3205e17542df8e23199a389c2f883a30c12511c6928e2506420ae20e2c17501361aac3cd93e7038a3ed47d98fbd0d8203fc66989ab135a03541c39286838b07b404680670f364f9c0e280c0881740e47e780ff201d0c8e0df8ace838b05d404d86ab0cea19b42ea93b9038a16fc4d18e23199a389c1c386c10c123f3c1918e24838b1c4441087590e6207b404d808d20824e4407f8387046606b40d782ab0816041c15f8efd038a2cbc766479b82ea1e6c9c1809b0d5619d433685d519ce3ed47de934f8d824dd47134ce783da023403380c10e26203c3a780d3019a026c3558ce70b7e333471383870d824d3c7e74ce783da023403380c10e2220843d487590e62026c82390412722122c6738e19870e4f340d68539089d1e6e0f68175011a019c249848f205e3ecc80f83db01821c4c407879f04021054214903c840316e481e41759c3208047d2817501361aac9d685650ac24f9c26e856720163ff435586750cda109c22985bf0baa1e6c7138e23103e18243da84aca75b026c046849509223ff48058fff0b7e0f6ca0793ad26f71e749bcc8210f5108061008e1988ea11e423e93e7205508060ba82011c31403e04b82e701a93866355856509ba4f9c04681ed00ce0304389880f0f3e114c96284ef1e39114e033842726f108060f681750136023403384950922030438787110e26207c410880f0f6a1ea43cf82011f563ebc7de83db27c2514a100c08d03da019c060871110421ea43ac870f103e1c0c24880d3019a026c80784272776406c1008453089e17c40048e18a01f02340f6806701821c4441087a90eb21c3c40f86f70cda125433a85d50922034404d900f203608049bd844ea01f02340f6806701821c4c407879f0e222084398870f103e1bdc04d86ab201e0e1c0d78ccd0206004c00281090b7e104c03d93ff1e59403e04681ed00ce0304a10939082eb05d47fe900f02ea026c9f393b8a7db03ec06a53b98d5619d43369023205617543608e2719a638ac4d58607070e38b47e3832385ce0c8a9dbc06701821c3c40f86f700fa001c9674323812e0ae419180d4a01f05d48078ffca75b4f442278fc308d2490c75c500f82ea026c033900f2705154e3608552a707034c066809b0d5619d43369023205617543608cd31c56389c1c386071f8e4edc716500f83da11d406980cd011a124c80d8fab01821c3c388881f10421c0c39887590f5208042278009279a38667e3924305723afc15f80a484030324066808d08ca11a48078ebf2486016c7e393ad016505d604d808d00ce1aac33a866d08f2109c0ba93e70baa08048028fa5201607bc2df80c11c4e388c38787130c12207c40787b50f3e12b42a19378840305d49f3842708f2026c046819b00ce1aac0f680c10e221c4c38a8821101e1ff4398879f0f964de426e820101f6386404c8463005200cc06a82e72706248270cc713101e1e7c38888210f5219b433a85d508f2026c0468e1928224ee49b785bf089e4f869e8846927bf3e749218eaea7731c4c407879f08f2026c33686750baa) (q (ReplayFast.packedGroup 6 0x3e947cb900a8e8719b433a85d5013602343558ccf19a6246c0d781ad199a004408381bb0c220aac77e9019057e0b0c02f8ecd08a303cc05742d18cda33bc33a85d5033e409c2b4809b011a019c35582d11f4a3f0c80580970b7e388c9678e270456182415d82bf25810b4604d8175033e33bc712866d0cea1754813808d00ce0304389880f0f3e1aac1688fbd1f3a1d0c228934f1f691d0e069848b0e860f6c7d742d1833e33bc813808d00ce0304389880f0e9e15a44d38f79012e0b4431792c1057e0aec115827885a319b433a85d501361aac4d585bf05a24aaa4d5c19f011a15a44d590472812412a7bccf7d1fad269e04d8175033e33bc712866d0cea1754813808d00ce030438888210f520334069848d09163de44d382bc9ef33f5c66285bf2769389633686750baa1aac35686af1f66194482085bf05a23892677c19f204e408c6778fc51ffa023403380c10e2220843ac87310ad2026c3558387123606bc0d6801103760aac15f82c305823de4033938c9f8b067c813808d00ce33bc0608713101e1d3c5948fb299df067c8139023201e05d467794351f8533be677819f204e408c807856902ea026c04680670cf219b4060870f103e1d84a1a92f9083a3f14317830d27020ee46328f5706d24ad607e93369f8b067c8078fc4a04f07b40f187190389408e81190270ad2026c04680670d56030438888210e621d6495a8fa5070e246c0d781ad002206ec15582bf05860b047bcceaf26823de295ac713101e1d3ca0d5027833e02340338fb3200608cc0f68201259d408e67793f11f8607b497c84291fa53f1631480c7097d33be0cf8fb31f9a400c04b82f3057a07b44d3c22b134d15a60ba8569016a4c242b4c1750ad23f8a56ac5cd1c4d15a60ba8fdb03da0234033856901821c4c407879f0e2220843d4819f1fd6026c3558ad51a763f0496f943d19892b567fb8feb256a1234228456982ea3f6c0f6808d00ce030438888210e623f8c0ba8fdb03da067c7f5809b011a4fc47e08e0f272e06bc0d684230206041c08481bb1fbe3b9478a817b00be04fa0cfd349033d06861c38c00833f05d40d080b5033d0c7e1d1830c833f0c7c0cf85691ffa34ec24c81750d5a1abc0d08651033e026c355902b1f8e18d41c38cd08ad30c7c24c81750d5a1abc0d08651033e026c2b449a7811a019c95b49a58d5618d43608e2c8ad319d4336902b0baa4f4218fc175033e3f8a0d0c19f0932068417c83b706b605d496b808d00ce12547d5902303de409c06092e31f8d06860cf849902ea026c0468067034234ec22084950926071480d8ffd1f8e030438888210e621d643d493cd08ce113a0d0c19f034207b47fe41a1833e068418f8175011a019c2b48fa5286a3f0c11993f30c5a188c06580c70c5e4b0415f82c305823ae456a8f848ad312640ba86ad0d5e19542b447e3a75e1f8a2b4c08d00ce067c0d080c10e222084398831f0136188c2b48387035e00449f98faa8ad3067c0d0831f0c520bcc97c84311fa50c7e0468067019a034c24a81c51f560304389880f0e9e0c7c2d886250c5e4b0415f82b916523f1a18fcfab00ce1b94a1141a182ea3f8a0cfc49902ea026c35586750cda1ab435781a10ca2067c982831f0baa4f449558fa10b7e0b467e28e22833f12640ba86ad0d5e068432882d1084e026c03386ab134a34ec99e856903da071480585650ac218d49e884dd0ace067a2b4c1a1134a34ec04d817509321ab43578651267a0b4404680670d56030438888210f5215a48058fc30c6a2b3c4d38cee8ad306844d28d3b011a019c060871110421cc4387881f0f6a1bdc04d817509321ab43578651267a0b4421393e1070e15a29f0c6ab1fae18d471684ad0d82159c2b08fce934b12640ba86ad0d5e068432882d10136023403386750cda17544d280c103da402c9e88fda934b19b433a85d509321ab43578651084e1aac3878713103e203c37b879f0e9e114c26e8565256a26949e8c6352555269603389a51f794ad633686750baa1aac7ed8fa11fee3fbc547c6c10b7e389a0d0c2d1093205d435686af256a05d424c82d108821aac0d081ed038a15942b084dd0ace2a3a220c6ad0d5e11020d0c427011a019c0d080c10e1e1c44389881f1042203c37b87310e9e15a41c38b291f494e5e046806702ea0304389880f0f3e1c4441087310e1e207c37b82a501361aac7078919035e040c00980050212104c03d93ff1e2906861688427011a019c06092f927ea0bcc9cb81a0a5f3023403380c10e26203c3a7870f103e1bdc7ce89a580fa001c13c42d1893205d404d86ab0d5a1abc1688d3b134a4c14328933d25f207b40e2900b1f86124431a8fff0be238a297cc09b02ea0b4469d89a5260a126435686af0ca24cf4213808d00ce030438787110e26207c410880f0dee1ed4398879f25f215a41c3900b0c6a12b429884aa8ad3026c04680670ad14cf63558e0f1fee333c66993118c12334297cc4990d5a1abc32886ab1f863f047eb86351c5a38a436086111f9e503c2488fc8934b0b440698495134a07144919310934b0b44069930327a1157e0dd80b085a3109c24c8175013619d433686ad0d5e269432885d505a207b480592ab0c6a157c7ed52ab8d5638b471486111c49157e0338fa1267a16fc98742d182ea269405a8175134a0b44152808d00ce) (ReplayFast.packedGroup 6 0x1ed43cf94031e8a40c404a845e9c4b026c07080d901ca3dac76292cd1e85339e04d8495055e124c23a80cd0402023c48c82ed00ce1aac060870f0e26207c40786f70e46388c6738f431a4a4cc40dc8f230206043c27193db1de5388e04d80670d563cfc99881b91e3a043c7768d63807a34f60b3807899cf026c03386ab08163d04818933103723c7c081810f09c64f6c77749ada66206e478f8891820634f2100c91905da026c35886ab1122080469d8fcd1e6a4d2404a8b5f0372043c4d69463199b03c407d81e0935b026c79a93311e221aac04a81b9021e3b840b3803d026a019c24984950dda3f3c3cd89ab889a268e21384e300f6104c49cd2e70ded24662478ce68e87026c3558f3b1f86110e04a844284034f9c44882ed0136033424984950e861e6c37682af0401224606c80e528a10806048847505da026c03380c10e26203c3cf840b1e863494100933126023c8a3cdc09b0d563cfc2218fc68e87026c3558f3308863e72376c09b0d563d047e48443a68a06e2205c09b026a111c0cf42af83e207d479293311e89067e048842700ce05d406085b10e1e189440f862f280d05d603380910dd6503a04dc17501c2038c04d819f1eb602d417c924c833f4bcc04dc17501ca038c070809b033e0abc205945b25be3fba205c295055e026c0ba80e301b203940cf844308163ae4805934b1ffe17c42a9cfa520161aac33a866d0baa3ff42df8e2288171aac04d82af070e067c6698ccf0cea19b42ea8ccd0c223ef4a14902a855f026c0ba80e301ca067c07086ab055e502ca2d8fdb1fee3f040498fef12721b047d0840b267e389a205c17501c60abc0cf940b01263f0449c8742855f026c0ba80e301b203940cf844301c219d4336944f28b20abc20580731a760ba47e793fb135a4bc47e985cb0b6a4ed2205c17501b24f7c07080e528b2067ca27809b0aa64ee435586750cda16fc2ea89a31c4e1b042054553813605d407180d901ca067c22186ab0cea19b42ea93830b7e389c2a986c1085241122a9c6ab1c46389c6b1860909624aaa221c6ab1fd6400c8209451070e4a1c66790390be240bc2489374833f067c2478ce702ea038c355809b01ca154c7ed83871802067c2478ce702ea039407185531fb60e1c04d86ab01ae502c049891901aa0bdc7d080e11eb602e404680670cf219b41b48b2906de05fc7168752833f05d407280d901c6035c04d86ab1fd6400c762945105da0e1c049891901aa0a5480786ab0cea19b47d982010ba233320bac175033e02d4984819e85a30eec646419f85a21e6c37682d1033e26ac17b941708863ff423f8ffe8887505c04d86ab070e22442218cce935738947fe8e25033e26ac376817501361ac435586ad070e3de492f83d5191a0eec7b24f799ef21aac04d86ed070e067c4d582d118020e1c04d86ab1f6a02fc046806716520dbc1b98753191a1f3c1dd87371eda06b407e81bb04453de616884751c4a4e6c1688481203538b63e782230e6e06ec0d64e25833e26ac37682d108ea1aac23f93f905a2121423f817501360e1c71294412791389615286b10d561abc818934b05c23b1c632c2c31619067e0cf901f05a2067c23f8485205e510481c49ab82ea26ac7f14c1798ca305a4d5c2d102ea11fc2428fe728823fba376c6ed135538363559437208d26ae3cd82d0934f4cec7fb46ed85a205d42b48fc7090a50e4a208fce8ad311d4a1a45539fd63f04228c2f327ed0b460ba82d1016a4c24168c569033e05d404d808d00ce409c1688d3b01821c4441087310eb21bb42a989ab1ffa4bc4813808d0d560e1c667891b035e06b44d38011020e06ec15582bf05860b049cd8451198b17c480d49ab8aa61bb40cf9027011a019c060871110421ea404d86ab1356400c8058acf26fa3ffa4d5c5530dda067c813808d00ce15a40ba82d11a760304389880f0f3e1c4441087a90eb21cc404d86ab070e333c669891b035e06b40098011020e06ec15582bf05860b044d389ab08a24a1c3088cc5083633be26e856488a33bf47668f9b00ba11424d5c6ab01360e1c48d8cd3011a0324246848b198a4f4c36080af1dfa01747cd49a78d56334c66786ad0d5e194498890408aa70b4469d85531f8d24863198e2c8aa7269c1688d3b033e3f347e186ed1fae409c046806702ea030438a87fd0f961c4441087a90e6201cc04d819b0d621aac35689ab18ca305c1ea925f124233140bf941f0aa526ae69d808d0d560d7ca1f8e0c934f0b4469d819f1f9a3f0c3768fd7204e023403380c10e2a1ff43e5871110421ea404d848d091633147e486c107b6113c29885508ddb067c813808d00ce15a416880c10e2220843ac873105ee1bb44d39003091e18b42d88ffd279640224d3c2f700e6067c0ba809b011a1aac1c3891b035e06b4008810703760aac15f82c30582269c24794170c5a035444885b101e63b2ca0a8ebe934f3bcc7628f910882017406480ae8ddb0bdc69d8fcd091e18b42d88fc727963f4a18fc6ed1f790b46168831f1ff91d0e33a866d0b990c7e1688fab05a2067c813808d00ce33bc060870f103e1d842b4817501361aac35686af251640ac18f8e2b0c0e1934716431f8d561844306831f199d0b460cf9027011a019c67780c10e26203c3a7871110421d64398870f103e1bdc2b48175013638941688743070e))))) (q (q (q (ReplayFast.packedGroup 6 0x102e35686af27210c4671280671dc23c447e6803d27b90c2e7128fb31e463bcc0cfc1670ff505d604d8495055e123c71284750192034c06680671e723d047a18f451e7e02440cf8175084e0f6c060846508d216c438787131e7a3a8c312881f101e016c059862f0f6a1e7c15f84ad264a104c18585671e5e138c1dc8f01030e08a20d3c09b026a019c35581a706223cec3ab900b012a06e49cf8033021e3b9c0b3840b011e17c47ff84631ffa11d424584911c4a400c802842703e623d2205c3110e860b9c7e14311834e1aac18884531a760ba4205926f1de9114e188809b0d56114c4e4809908c63cfc01981b89393114c0d38311013604d43558e2d012a4cc40dc840b0206043c17389a3198a4cc47e48f1103e2117a4d1c0671e5a3f5c7de81f125b229ba22fc6ab012a06e408781032662026c09a80670122120c2f88ee11e22059c0a787250ffa1c5406080e101b23d5c9668eb288a7069c188809b00ce1aac229856509ba117c04c8463006a00cc1eb92b11e963ccc9ad848708361e8c3e7875316e6026c03386e51e69117e18886ab08a6159426e8561034e026c09a86790cda117c998840b06d20b9c2b784f909ea15cc71281b51346282c21393d70be23f324d1c1b52662026c09a80671e5a3f5c7de92dd1ee9117e9bb809b00ce3d2c7998f411dea16fc1ed82cd08363cc43d1822d0f9e1d4c13d44538cda069c33a85d50622026c03386ab055e114c04c846300660f5c1ee92b11e7a3d2c7a2935b0846121c360841513921e7c407871301820364712934b1d45114e33681a70cea1754188809b026a19e433b937708a6268c998840b06d213cc173845f011e271c2f8936f20623c7c3608ccc938f1aac04a81b902064cc404d82af1e5a4fac15480e101b226b24d1c66d0cea175404d8f431e963ccc7a28ef501fe1b042df809705ce271c06a4453834e4ddc04d82af062204d403386ab0cf219b40728f25012a4cc40dc840b06d2040c08782e708be268c04780c10e26203c3cf872308a629bc271930c9e4b03949bb809b1e963ccc7a085bf02e9102e35886ab08153bd604d93d486230a54188479b811e0aa2188c09b0622339c06980cd026a1aac3cd90151e7e06e401882bd1f8e17c480d93fb203d339e06980cd013604d4355848d28aa12447a1902f037217c401882bd1f991e6e33681a70cea175418880d3013619dc3cd93fb20823d0c7d990390b7e4cc43608f2309e633362718e128f37026c15781a701a6033409a86ab0cf219b43cd933103720da40188103021e0af437680e101b2117c4d685f11ece4b34760445f8cda19d42ea8fcf0a7e117a3cdc47501a6033404d81351e963ccc7a0938b0122490c15e8ea304560364a25431181360c443cd82af19991e6e06980cd013604d49dd8491198a1e6a666c0e508ea034c0668ccc8ddb11d404d813500ce1bb404780c10e26203c3918a6f0be23c7c52f8eee94df019c67346ed88ea034c066806700ea1bb404880c1263629ba716c09b1e7d2d6621380e508ea034c066806702ea1bb478f8eef011e00f40b388f48623069c1888295063f034c06686ab037200c415e810f02064cc404d81350cf219b41b48b5909220c7c711c1f11e5a3c7c448c5f11e210c7e0728475013604d403388910a7e023c0608713101e1c8c18f80670b7e339e7968a5f1df9224633686750baa039423a80d3019a019c0ba90371f5e1bb478f8eef0466023c4484b59819a1aac0dc80330932118424b49ad9eea4b3476649a381360abc33686750baa019c8238fcf1f6a3c9477a808f0b7e08cc448c167259631e229fcfd70b7e3e7222fcfd70d8231e2188c0e508ea026c09a80671e96117c69d930b271612441578f4501821b0438787130e2a207c40787fd0f6a1e7c3e5853f0621117e04d8f4b084e039423a81351e6616fc22f938b0922080222fc09b00ce490c8098ea28403026c7a58f330b7e19b433a85d501ca126423a8067055e125c7a286c113920304389880f0f3e50c20d3c09b0d621aac17689191c4a069c79d9003012a2d7c0dc8025021e080404d87571e761aac04a81b9021e3b9c0b3939f00ce11d424984951ffe40147fe83db1345069e48c82ed01361ac4355889108be22440d3809b16b20bb431489ad27cd2d663558095012602647518b591e8126b6194946291232464712809b0d56033423a8493092a0abc67389ad1e8634948179331037202444488f2299cf026c24a82af08ea033448c8e2505da3336033879b011e0304387881f0dee388a4d6c29513592d4e27193da935b026c24a82af092611d406689191c4a0bb43558b530dda3d04818808f13592d4e04d8495055e11d4666933107b6024421389191c4a019c0ba80c10e26203c3cf8b530825333604d8495055e11d448c8e251e6605d44d5c5b91e91069e48c8e2505da026c35886ab034e3cec801809516be06e4012810f0402026c3ab8f3b0d5602540dc810f1dce059c9cf813500ce11d424984951ffe40144d58ffc834f246471282ed01361ac43558ce7034e117e7a1840b812a2d7c0dc8025021e080666680d4834f24647128ce701361ac435581a704023cfc04a8b5f0372518c0878ccc840324647128ce727cd069e17689191c4a339c314862f0c5a16c4100808f0136019c355847927ce069c15780c108161c3c389881f101e) (ReplayFast.packedGroup 6 0x26a05bd2f30137026c35580b71e7602540dc803302ea11847ff4175813602dc3ab8f3b0d5602540dc810f1dce059c0d38453273e04d404881751f4a34ec7e185f1201606d49c381f303ca40147ae849524be11020dac47f1ff905d6048809b016e1d5c79d86ab012a06e40878ee702ce2d7c0dd81a708a64e7c3fd86f910421c140ba81f303ca40147ae8719259a3ae423480a282eb069c05b809b0eae3cec35580950372043c773816708a61fec37b881f0e3e1c3c048810300ce03040a88475090213742b29004816f069c04d86ab016e02640ba80731a76505c0da9413055d06d63558099013606d41858f3e836b1aac04c81b7036a0c2e50f81b8840318d425541b58136019c3558f391e024c2c7a580e3090e030438787130e2e207c40787cf0f6a1e7c3ff81b524ce0f5c1ee8f3d0846104c26e84e30aca3d120dbc09b00ce4cc479c930b1e96038c24380c10e1e1c4c38b881f101e1f3c37b87b50f3e1ffc0da926700660f5c1ee8f3d0082108ca0041b581363d2c2438f3901c61ab4357848b09223d0c3288f450c3626920bac6ab016e026c0ba82af09221594277874282eb069c35580b70132026c0ba8fe31e7e3eac071933111e905d60d380b702ea1aac04c86790cda19dc0da933103720da40198463063e122c2488f23208240e427986c109c631620dac1750136019c7a58f391e664d6c24380e3036a499c1ee8f3d08464edc987800d04f506d604d848b092208047a141758136019c24993f524ce00cc1ee92b11e7a3ce479f8f331e6a010421180e300fa1bdc40f874b13561b9205bc09b026a05d40da8d3b1dea4cc471180b7203605d40da8d3b1dea1aac04a81b9021e069c229933100ce02440db9377018106de04d81351a761bb4033870f103e1bdc0db85f11ac63b820dbc70f103e1bdc0338d631df906d605b8e2d266206d40f88f1c836b069c05b8e2d0d5602540dc810f08a64cc44e48175034e02dc71680952662114c35581b90062040c087830b036a06dc240848308ee383482041b7970a024435580950372043c08184532662019c060870f0e26207c40786f70e4629bc188840b036e3c3469e8ede8817024403380c10e26203c3a7870f103e1d8415f809b026a0c24303827c8623019c78a8a5f1dc906d635580950372043c081933108be268a05bc175034e026c09a80b71a763bd49988453033e388c77a86ab012a06e4087933126ee019c20581b51f923c7c777808f007a059c060870f103e1bdc03d842727ae339c2b041b58d5602540dc81032662026c09a806701221bb40608713101e1c8c18885650ac213742b981b502a10c46033809101821c3c40f873b0dee026c09a93310dda1aac04a81b9021e2d7c0dd848d19ce0c44a1985f1271e26b41dd820c88173bd435580950372043c081933126ee026c09a8067081602440608713101e1c8c37687250be24fac9ed8efc8e4b019c7708b531f9d1bb64488f2c8817019c7e48f1f1dde40c4047816709c64db20cfcfe71f8217c47fb40b782ea069c04d819f266202dc1578743063e339a05bc1a702ea067c35580950372043c08180310cf219b4998836908a64ddc18580b70aca15842b984f50ade13e40da8a0b084e4f5c8208fb301223e2c22f40b782ea069c0cf80952662114c35581b90062040c087830b26ee019c37680c10e26203c39180b702ea069c0cf93310dda114c9bb840a8ddb19dc33684f30cea175404890371e3e40c49b784e31331102e03389c70b7e4a2a185c0d3057a1bb20cfc66d0cea17549bb809b0d561ab43578f4b1e723d0479985bf033e079c1578f2f24be19447a1944d0c6a0e9c725419f8b7e024404d8f3901c64f2c7a44175834e026c3558175033e0c2c039844105ee3cfc04a8b5f03720354087840a8617067c0ba8e2d26621d0c0d38175033e38b404a933116be114c35581b9004a043c5ac82f30206019c608856509ba2dcc7ce8f0d1dbe3ebc047816702a21c7c392881f0ffa1bdc38a830b0181331625a8654861719e43368369034e026c09a86b10d561ab423b844b0616305c92f83d49823069c0ba819f1c5a02549988b5f08a61aac0dc8025021e2d64179806716e63e740db8f0d1dbe3ed4047816726864baa5b9c1a7033e38b404a933108a61aac47ac1b9021e23d25acc6ad0d5e18a406a840b0ca923d678e88f51dd9102e3588b58833f05d40d386b10d56102c04a8b5f03720094087819f08820bdc06a8b5981fa03cc0f0419f82ea102c9988743034e114c35580950372043c9b982f3033e27267d78f1f1dde23d60b38b468e87026c35581f103ce0abc9968f0488a70384071932b2815067e23f80910d5602540dc810f02064cc403380c10e1e1c4c40f880f0dee1c8c3a7819f283602de7868edf016e4f6a0cfc6ab012a06e408793311dc23c440cf8f9c881705d40d3809b0d563ce47a080910816110417b862d0b623d24a0a81e7055e497c797440b834e026c79c86b10d5619e433686ad081615942b084ef0ade13d42b983691e860f54797842707763042205c09b1e6602441578f4528123d220bac1a70136019c35580cd08ea123c24a8e25055e05d499881b9021e102c80d8f1d1dda024401e816725d5102e0d380d3019a1aac0ba81b900620af4087933101361254157848f081616c45ac903d1f9a40bc7f5808f2829)) (q (ReplayFast.packedGroup 6 0x159435686b107aa026c73a8fc11eae0eec0738157151a29a20abc04f00de024c33c86750cda19dc60b836902b2055c21b83e5053e114a546c1ed011a068c10887410ffa1c54a1d80c0943f01ac0f6808d0d621abc17081dd14360e1c1198a1f13462a3475382c301ba2c44155844b1c752a361c389a314df0eec534cc9314bf111c6434a1f870e026c73c8f5b1d6e06fc53482c5053e3e0250dc1ed011a1aac7e08eb31eae06fc06e83bb1417084454d8a970e82112c63049998e2a03020dbc06b0d5a1ac40ba83d503da0234168853f13320e1c50589ad0a2e3db41dd80e71926112c060871110421cc43ac81b705820a7c7c949ad809e1ab435883d50cca1aac33c86750cda1abc60b8c8d06d20eec0c18437053e16b47b08f4f135a3dc2505c04f0cca1aac33c86750cda1abc7f78517182e0da40c18437053e3f7c2d68f811fe626b62cc8cca933307b40468fc11eae3f3c073848101821c4c407874f26b114fe35886af05c2077429f83871332268c28b8f6d27863b1a4d1c6ab191a2c341dd82c31d4d26663558f5b1d6e3fbc0df8517151914fe3558fc11d663d5c7e781bf0776145c54b42d181361aac73a8e791cd249841c382d0840b05d435886af0a7e268c7ce8387040a2664059c0b3053e0b724cccfa11f3a3ecc35886af05c23abc23482c3161108164d18f9d070e05d47d0853f00de1ac435586ad07aa08147a980ed009e0eec646851713323ed24d1c1750a7e1aac4d189ad1393125499646d988ee1b62059c04f012603d405949c78ba2188a4d6c9ad009e024c07a9346935b1ac435586af05c226b41c389ab138e3fac81c82c30a2e2c324d5c6b10d5e0b843558eb71d8e145c4d58b0c938f1aac2348b09194a0b0c28b8fee935b1ac435782e10d563f047598fcf1f9a145c2348b3713570a7c4df49a382ea14fc03786b10d561ab41ea820501da013c4488999892a15842b288f589f213d4043489180d607b40468311070e08cc3c2871110421d6415587a9857e1c923c2c7431fd63dac81c80e726251d0e23b80c101d603a47ad4725809e03b498343118d5a15f43558fc11eae3f3c7e6830b8776145c2b58d20840b1ab4358817507aa1aac33c866d03ba081424a856509de0da418842058d621abc17086ab0d5a15f439283870616145c5468ca519923234586809f040a3a9a392c6ad0afa3f047598f571f9e3f3423483bb0ad633fa29fc1ed011a026c7388e8d1cea39e403580eb08ee0e1c11980c10e221c5441087fd0e621d643c282ab057e0b0c1608e591cda024c02c853f165e03bc72e80af020e06ec0d4453f83da026c73483bb2755114e12480368647026c3588e9924c23a4473492871cea490c0ee83231cb1102e28b928708a50c4635881dd06220e1c0d043119f9a3d5c7598469037e2a02185cec71eda40e40df8469151106d6356857d01361aac9308e911d1a39a42b58cc883431aac604840b180105d60ba809b062105d60da808d03da06849bb935702ea025c17382bd004e0ae415f9243059a14fc185871f81fe154e24680d48a7f0684150866d0cea175404d86ab1ce23a647429261151e3a420d0c09b062202340d0891902ea025c17382b9057e490c16682a526ae50ec185c2a101363a2404d8e8d1cda3964022846901be3c5c05241758cea19b40ba81a127aa07b47ff8fa51f86402c2f885d51ffa154c2df81a519c506860d08f3b27d20aba0d0d3e9038905d604d81a70cda068433a85d506164f5433c817506d20e1c29f903726de301a29fc30b03424f541c386790cda05d41b482a10136519474c430b83424f5433c866d02ea0da47e486ab0cea19b47e385d50a7e145462f41a18cf219b40ba836903423d0478086ab0cda19dc9f48f3f09e63d142718511189d06860ba81a106151c5e1c388d083434fa415081a08817111c5fd41a18cf219b41b4809b0d5639f493081a0861719e433683691f923c44355866d0cee4fa47e384f31f9e138c28b8c4e82eb0c2c0ba840b27a91bb68028f5d0d561ab42be90030ad6386a229d0470d5a114a30dc31301a9118e18a80d488a715f4229904088170a8420544538d560e1c9438cc90ad63dd2205c09b0cea19b47388e7d1d123a641c385f10baa509c7424175a7ce026c18884950136102c0ba82a11d21102e04d82a11d1105d60ba830b2616102c410874d0542114a22fc5d10c49114e9ab809b165239c2205c51708ea24643d482090816400c7fe83db089e11a42328eb91ff2013c936440b88ea102a104c7a90eb21cc428b809b1c3239f20bac91904123d0c79780e902ea4f9a104d3e712320c2c9858475092a05d4229845904123db40748d2488b340bc0748f6684130e1c18f93570d5a15f435585170816334c66488210a861e740c28a1b04123d947b583db094e104a229d00301d23d72205c7a90eb21cc428b8e18863f026c73480e91d190c2e04d82a11ce905d69ab849508ea246498580c1061605d2188c2a11cc90c2e23a935701821c4c407874f019a0bb41858d2f1e6506de0db82aa861711d49ab80c10e26203c3a7871110421cc424a809b036a0e1c0db82a104f239c20dbc011046606bc7d785171f6906d604d81a7854239f20bac7150ffa1f2c38888210e6211d47e18fc91e6a3f347e78f570a2e15ac2a784dd08b102de24a8440813702dc04d80b52612) (q (ReplayFast.packedGroup 6 0x1ac96141578d5a1ac40ba83d5016607b4046809b0d56055c7448faf1fce40dc7b3806b0776039c0c18097036e40c40cf82ab0ac2102c3a087fd0e2a1d9c060860f27010aae23a855e833f3f9c7b380e7011a1ac43558ec103ba067c0df80d3153a2a6c2b086150ace23ca0dbc09b1d1201bc7b3903703da023435886ab165a1b040608d2b192e1c3c0d1881f153a1cec99981dd04220834076856b02c649dc81741839fce3d9c1dd809b1d1201bc81b86ad0d620f5435782fb1f9208141c38093009e03b46498c9704120354304848d0ca232520abc6ad0d6205d41ea80b303da023404d86ab02ae06dc0c182ab06163d4c7348f75009e03b429f85408ad3166471a453f80d64ecc04b80d3091a0ae47b582bf08bf03ac9b4430b812e07b4046809b0d560eec073845f1f7a39c436e830b0ac2102c3a087fd0e2a4d5c060430b9f7a19d433686ad0d5e12343288fb30baa0c2a22fc0e70776025c0f6808d0d5601ac22f848301821c3c40f873b0a7e157c20585608abf01ac04b80d305720afc961453f83da0234073806b09060304389880f0f3e0eec04d86ab0a7e159426e93511d0914fe04b809b01a6123415c82bf2629117e03580e70776025c0f6808d01361aac74c83110ac2102c3a087fd0e2a030423f902a8817159c076804f0abe0842188c06b012e034ca2a82b9057e4aea155c1ed011a1ac435581dd033e034c2b085650ace13741558f531eea4ecc753806b01ba0304389880f0f3e4d447b242ab83da02341dd80e706223abc0df887705550c460f6808d00d60aac0df8ecd090603043898ebf101e0f6c2df879f08350aae3558a0a83071ab4358817507aa02cc35582ab08160eec1888fbd0dba3ed428b89330305102e35686ab0d5e3dd47b685170d8219344908f7086231ab435883d50d560eec18885151a4e34ac304931d1a510c46073806b03da02348238b2d01821c4c407874f053e09e41168f9a8557026c3558e991cd2498474883bb0d8234aa0dbc6ad0d620f540f6808d01361aac73c8fa11eb6269c7fb806b03063fbc0db804f01da0aac2a042d180d609ea155c06b1eb6025c069848d057a3fac7f1822b01d24f3a0dbc06b03da02343558eb701b60304389880f0f3e067c0699352833f025c35886af25da0ae20c1c1ed011a1aac33c866d0a2e1b0460b8d2b06d2060c527820b040e154406088a30f95055e35686b102ea0f5405981ed011a19d433686af05f6067c0ab81b700de0aac04980ed01aa123432893570baa0c441c382d10db21c4441087310eb2102c0088515035d102e15885f11eea0eec64a863720950c467eb8f571f9a0eec185c6351a6d0aae0ba80b30d5a1ac41ea819f03ba0aac1c386af05c214544d142d1a8ba407a155c6ab1f3a3d5c759806b077606fc50d8527152d06de04d8e991cea39a42f883872839055e0ba80b30d5a1ac41ea819f02ae0b4429f8387061606dc155430b8a7e0b44448840b1f69067e355819f1c1e4f1a059c1750d621abc059809705e60ae415e8027047a0b9418580ef01aa123c33a866d0d5a1abc32a845e861702cc179809705720afc0ba81ed011a0c2c7d78fe71ece01ac1dd80e70ad24b0a185c17501661abc358809705e60ae415e823d05ca08ac01382bf03da023404d85690616125406a80ed11ea39e2185c6ad0d620f540f6808d0d560c4447a80ed01aa123c2be93570f0a3ecc7a9830b1f691e1604681ed0f0a1c4c407874f0d5a1abc9d6827a91eb026c7388e69100e01ac1dd92c28623026c35586ad1cf23d6c7f780ed0a2e0354247857d1fd615ac6908cc907463872155cfb50a2e26b20abc6ad0d6205d41ea8f9d036e0c42059c17503da023404d86b10d5e055c7448faf1f9201ac119838711ea02cc1554703891e03d403780870e0608a22a4c0eb08f60302155cfc91fce1ac435586af05c23b0416180dd161a0aac58a875910421c4406085492062497c8178479203523d67e4838701363a247f386b10d561ab41ea8f6707760814076804f041212542a0c5610a821592381c6750cda12d44e3454180de23d2104c6ab191a325c04d8e8900de40c42a38541191623d464742059f923f9c35886af2809055e0ba86ab040a055c92f8703123626ac43486ab24be07b4046809b1ce23a440358481272a08224d5c38702ea07b404686b10d561abc1708a1f13560b0c06e8b0d111e2c4428b844b1f6a030411992bc943f026c355926118ca396248dc38701fa1aac92f809b0d621abc73c8fef0a2e246c14f82dd1f022c3416292e11d6d1c0e07e86ab24be07b404d86b10d5e39d47e08f9d1f9e01ac24085170e06024c5474703813639d40c980fd011a3acc06e80c10e1e1c4440f88210e061cc450f85790449287e06e808d037606ac14f8005137e02820abc1750d621aac35683d502ae3e747d08f5308a70e1c52f41578d5a1ac40ba83d5040a123c04686ab00d606dc2b085650ace137450f80f308a60e1c1198b5316b2055c5378b73151a29a417f82ab24a61d6a5b9c47f1ec92a36119838700d607b404680c1258a1c443898f051042203c39887590f3e2a347b24b5981361aac7348a5f8776324c52f8c8c96a705d410281b70d5a1ac41ea848f0d5615842b38a1f01e6024c04d86af1cf22a3e027932e951b4f341558413057e10749b0937e88a71aac24785610ace) (ReplayFast.packedGroup 6 0x1ab4358815707aa02cc69d809b0d5e05d47448fe71ece3f2410283bb070e013c0768c97192608240c190370c12193464a4183809e34ec35886af092a11040c1829305b9060e07c930682eb02cc0ab86ad0d620f5414c8d3b01361aac73a8e7908a639a20abc0b30136060c059809b02ea055c05982971a76026c3558e991cea17c41c393c682af02cc04d818301660ba40ab84950c5a16c4314862f123234ec98586ab03da07048178459203640d40368479084a03043878713103e203c3da879f095a4e9420c41c183da02cc1748157092a18b42d889191a764c2c14b809b063e3a347428e9508ee01b41ed81b5884a4d920abc0b30136055c0c1c2971cf9055e059809b02ae05d614b8e8882af02cc0ab82970645055e0598d3b12320a5c04d8e75070e06d2059c6ab0d5a1abc0ba80b31e763d0479c80910382055c92f8f4308ee03ac0c18f4b0ca218d47a58f3300d6026c73286750cda0a7c79885cd1e9208b42db8e4b259e0e9ca2641838d5627220abc1c101663d0404881751e763d140ab8f4b0d82060c7a58f390136399433286750d5a1abc0c9829f036e3cc43268f490b523cf431985991c81060e7a586c11e823ce409a86ad0d5e19447a189a50c6a111c6e441579e76055c15d8f331e72123c7a293bd055e026c73286650cea1abc0c9829f036e3cc47a485a91e7a16640c181c501ba3a8c0278702838b08b403592cf258216c416081c50c59060e79c848f0d621abc31781830c520c1418182f305ba2c7215dcf331e723d149de8f3b055e026c732806b07720a7c798840b10d23a8a0abcf45277a3cec1578f3300d63ce404d8e651e8603ac2a4870f103e1ed40ab81931e9218dc18541c585e63cd20abcf3b055e3ce40358f450a921c3c40f876101d60ee40ab830c838302cc799806b1e8202440ba8f3b1e7204d479781e70776039c0e093d51e96025c24180c10e1e207c3b092c327020afc30384450575070679d8f33038211fc79f41c181ce079c04881c10c5e055c0c18f428383039c0f3806b257d069604b925a830701ac24786290c460bcc2d893be82af18dc7a440b382ea1aac35686af011a02cc7ff8fa51fb6055c0fb81832016391c0e0925f0e32194407581c520163e9433a866d0baa3ff49e885bf034a51320e2c09b1cfa0a7c7c2822d00d64ec496741c18382060e35589c91f4a02340e290050902145c04d8e7d0cca19d43578193053e060c0db8ff90b5a4fc47c28fdb0d621aac3578fc305ba0b045ab8599201106de02a843683073f6c04d8e7d053e3e14116806b0d5a1abc80180eb259e16c40c182f32721060e7ed80eb1f0a3f0c16081832581055e05981751ffe055c28a81b68383401428b81b7a0163f6c33a866d0d5a1abc32685cd201218cc95541579f4a055c0e081b685f70bcc31641c189321aac9d3925c836f12547ed8f5d01ce078c7d2806b011a400c23b87430e1e207c3da818320061aac2b08567095a3ff42129008830718dc80441579eba078c04690050902055c2478451013639f42478fdb01ce01ac0608713101e1d3c7e18183053e4f020c1c06b0c5e188c2d886e482af3d740f1808d1fb6039c03590050902030438a87fd0f961c4c407874f0e1e207c3e385170c0a1ab435590030afa1bb42b58cc91c3a153c34886c51052208c3be880d02ae0e2c19b827882af17cc1c486610382119c262853a816702340ba809b0d5607b40598157036e497c0c18e891f5e3f9c81b902f00d611f4075863501821c3c40f87610f6a0bec0c9830b81ea01bc11182292666159c18542fb9f723f9a0c1c1750166055c35581b724be1ab4357865103060c4417d853f0a8203d40c993288a831aac92f809b0cf219b474686350a8203bc307836918160e8c641460f82fe4ca22a0c09b1d1a39642348caf0746372229fc6750cda17345b58d36834306841d18c3a862307b40468ff71f7a4104035847701d60304387881f0f6a03ac04d8e9901ea01bc0c982230452412c99985670c6e0c2e043841d0959060e35686af0d56497c32881ed011a19d4336818305f617345b5836f190631dc3088bf085f71ab435786ab24be19440fb86750cda516c2e68ff30c62145495542ab813639d474683870be2273a0c1c3b90d56497c04d8e991fee3ef482080f5053e11dc0758f9b0556060c76682bf05824dfc7eb821d062215820dbc0b302ea06dc81b90310d8240dc7f38faf0cea19b435686af0a7d06de17d8157016605d42a081b706163ed433a866d0d5a1abc32685cd208a18cc2db8d37289a0e8c725430b8cea19b435686af0615157e04d8e7524c24a1c748454183da023404d86790cda3a647de904700de03d40358b2d0a2e305c0c9829f06d23e6c93a822d045206ec13c85670ea61f3c39b87cd0356153c08184dd02b90bee05981750cea19b435686af05f63ebc7f3903720621b0429fc64d0b9a40d431985b71c950bee3568175016619d433686af05f614fc7da830b8c9a1734185453f85f606dc33a866d0d5a1abc1b7864d0b9a0c2c82286330b6e31da205c2c701ba4b0a185c6ab0a2e1b049558e2b0c0e389a17dc09b0cca1aac33a866d0d5a1abc74c9047053e145c1b7864d0b9a16a48258c5f18c6175c62e42ab9f3603741638182836f3fdc7f785170d823fdc7d086ab0cea19b499f8ad4833f0b0458641839f7a)))) (q (q (ReplayFast.packedGroup 6 0x1f6607793068fa70ee41d747d18df601e23e7c89d00f11f36a0c807c87c30f841ef86808f9707bc3a247c785f20ed23dfc7470eb51ece02e87b28f4f037402282c70f4d1eee07e84bc8abf05a42af40b180ae02c23d9c35302851ec69af84148f4f022c991479f80d64b3a3ccc06b25151e5604894148f2701b498747898da64a523c3c08f18e91e1623d93248f070244567477d80da3e5a3bdc48126011de60458cea834307940d0476d83ca4f623afc1e527311d6623c94108eaf026c930407d80ce01f203cc06700f101ee033807a835302340d4427980d609e2052c08b01490ab604782ac835702340d541af811a06ba20bc06d082d105603684148143022c050441380da104a20dc06d083510660368418835b02340d6427d80d609f20aac06902a90546034815082a701a40a9414f80d2053a227c091089d028e04580a28563023c1584455812211523a9c8170fb11d3e41187b28e97208c3af45af901e16ba3a4c80f0fd51d1e40787468e8b207c9e245ab903e16aa3a1c81f0ff11d063ca87928e631e543c1472f8f2a1de2396c7950e591c8e3e987be8e3320243fb471590121f92389c8090f4d1c4640487da8cc3209c330470f904e1fc2385c8270fc11c163c488008e071e243f746ed8f121f42373c7890f751b963e787fe8dc71f3c3f646df8f9e1d2236ec7fd0f951b6e3fe87408677208419d45ad904216b236cc8210f311b5e41087448cc3202c330433b8eda0cea00bc6e7002d183e37180168b5f1b7c00b45ad8db6005a2d5c6d7002d0aee0708067057516a61c381ed0751169e0358b288abf042403492fa83170d4c02e818b0279152604b9290856b025c15a454181fa49a229fc6850b510d56343835488bb026422e446181321182146c07305190af604b82bc856f025c15b42b9812e0ae229dc09724b1147e355851e8a431aac29045238d56148a28ec6ab0a39057e038815e82c301c40b0408780de021a057c093015d0576038815c8a4b1a142d344598d0a16ba229c6850b55114634285ac836702540d9444d8d561492059c43f0165112e0bc926488930154936444580e64912220c09b1d2110de04d8e888817026c74243a781363a021c4c09b1cf10c8e04d8e60863f026c732431181363a52058c1d301610c2e17c935c82b701c40ad42bb9a6a01e20adc17f02b50abe08682ab80e2056a13fc0e30ff505f6038817d02b509ee13d81bf037a444213dd12f0386459a113c0e707760c1a104d3210eb108160f6806b18f9070602780ed14d902c604980ef016106e62b98224834f15cc11341578ac2158c2668522826b1f3c3c340b78f121ec2059d2f30085029e40f872e808702dc05993310136010c7448fe71e3e0a6414f80691f5e3e3411682790ea61f3c38580a7259a2d7c76081bb0183022c06e82c7008a0282053c0b3016e010c04d8e8905323ebc14f8f8d045a3ffc9988f1f00d209e43a5881f0ec219e433683691fce066c09a86b10d5a0f547b380e707762fe418382a7057e2e147e44043833604d499880950d62199435586790cda1abc04881a700de0a6414f836902ae030496680f503262d7c0dc82e50376072c00e8b8506aa021c02180a7137e07041dc877b01221aac0f882052586112c57c42058cea199435785a901d603747628ecb1d5606dc57d85991d75070611484fd0705029e35786b105ca055c33c866d06d202443558fa11dca3adc7c08fc100920b14116827915f21d4c22387cf0e16029a021c1571e1a3c547948f091d423b444df822d01ba010c05087070e0a203c41087470e9e1d8c12c827b0bae0c22060d33102ae066c06087571f4a3d747ed90091f0a079407392b1045a02440cd81350206043c773804903824b3c13d8449038907062dc8ffc81831ab435883d5266219e433683690122066c09a8c170896113499881570382025435581b90206043c0608f531e9e3b5c116804904f2071600b89370ea5030635580950372043c5af81bb03e24cc40ab81c501ce0eec06092c30e1e0afc40f8b850e7608340b2931705823b820e2c1571f423b947c0822d16f606820e0d3311e0a3c5478481e701ce0eec96182bf05822e1478841a7813639f40d3809116be072c0dd92cd2662026c3558e791cc2270472c8e5d00d207c402181c101421c1441087110db20304746848124be3a420e0c09b057e0b0c5c28e74834f4cc404d8e79100e398473481f107764c9c72e810502ca026c9988e6100d202443558b5f0376083439f8741101e1ff4391871502a2030426e84750902159474841a1820a05940a740b7852a02da0cfc033080d05d604a871e816f02cc998809b0cf219b41b480b7034e066c09a83cf0542305c04d81751d1102de04d81a701660a8405b4175888e0684609415780d201ac78640b7833604d404a809b1ce23a2473481e7016e3a642f88e7505ce228415e40b7812201ac04d82ed12323a3418f847701821c4c407874f016e09fc1158233057a39d205bc09b1d2a16e474240b3813602cc05b82991cc902de059809b02ea02cc14c81c5070e07040ab80b31a76081405b8291013639e435886ab0d5e39b416e819e816f026c930926b016d081604d8e791d121aac35686af1d32157c92f8651055507160598d3b01360a6473a41c1852a02ca0c1c035080d055e0ab80b3013605d614c8e7c82af) (q (ReplayFast.packedGroup 6 0xe541124ee581a2031425e4ee186f6050a76fc52f13053b5e1de8ed38e8220ba435d29f069920fe435883e928f250429789469da314bc4284ecd80e63b2e2c485d08f271e4c16847e5845a0b42076c4a90fca1ee2027c04f01da021a491c2f512453b1e06480c70c591d6e1ee8cec855b011411782c50b5e1d6c15645198a324aba762c517035d3b060f5810902a9194e02f84068c9f193c35a865296d307c40aa47f183d604240de81650fe11c1604885f104661e7c1688b690eaa0c0c38286189d7f32fc75dc535195d3ae624983e308b936766ce852b0a5236226cecddd14ef14d46ce49fd833610fc290470f8e1e1dba422c84513fa27840988abc93fb04a40998a3e908b27f453b812b179520fe41f885102662112435ceb910d604c443f4eb9825604a445d4eb780e2057401580d49d67204c3eb859a9d5f16042c28dae9d571a2c3504ea78da64a12751c3f11d4316042cd4e99899a13ca74ac3ef0bce166a0cec19d05f2189248cc6bd03ba24640ed4e918b121492627c53f0a4a01846274c658b0231942fa4e8d8c0e16142fa480587f60ff401b419f803a067a3a9c7531009305e60b87de9ce3024c04b860104de0b8a736c26505b526964d2807c9cc326d4297899092c3128c31c48c78132025429048838a6e14e44aa487b910614d443d48c38a6a2582457c5fd0d7d212694f854a87270dfc738884911a2223418c8e6d0726024c04b82e105b6180447d824b06ee22bc35288130fae4a7c9c988c71cc2230a457c657115e23b49c985e30b3a3a2638887749ceb099c16d4e6d8726024c04b83211cd123de049809503bd212642488d090e30e5404980951ce92126736837706fa21c442482a711ed2126015801b027a024c04b88af109204a4883809f11bd3a1616282c122793a06409929f272539f689882c323e139e62c0859c9ccb025c7328e79037e070c8b04e799cca024c04b9107037a44a273ac21d03b925864b0852f12a921b615385f6908f21b473a88470266214a73ac12b025222fa436c84110da04c44414e719cda222c29b89909cdb0e54049802b003602541be83770286077a734c5ff05c11e0638c87809ccb024c04b80952246470c0e39154951f11fc5474e618b02178c2ce4e5d8056061c1554e2b9c56458c0e1912a9cb3026404a8e47899a148a71dc093012a085c0ee4e2d812602540ee4e2b837a06fc885465b913a053a123c6570cb61392122c245048e1a02713c08f0f7938969aa839b14d9115623f83db08364dec22a4e238ae6158a2d5c06b045a16aa241c48307b616fc20d4e1d8b7e106270dc1f526e1386634786c49c1f014c0434d718bce178c6b84d6b8bba17842ec8d6a904b20944084e0d8b02495a4b1d2550d45167e2c0859e9293252449e83f112c525261f983ed1291367e23484652219358e29a8d9e9a7b18ec3788818943f287c2094d3781fa03bc8894d3588f2109c53784189a5f00ec23480a29a5701740a141a983d604240d44cdf99be0282694d3070c02101a692c06926d93486030803699d708bc1628c6699cf0324063862884130c1c1048c6699a708bc16082ac999b121c2da8414992f18d41864c8f822a0582645c2f1075d0b5616a80f1260d0cae195878e85b30b640e9835498fb15fc2ce47d58e161f520a3c4cd0a3d05060a3801d028131d630486c498cb166c3a987f498c31b2c35f44098bfa19521ffc3ff0042102262fc05b189f0f742004c178e5e0d2a165c08b011e0b2a608c26f06a92fc634d84f2970b1b3c35f4b7b8cf614fc292806107be10025b9c77f0656152a5b5c6090bf12d7e2c6858b006d2d6610d857c930b27441df421b84360352165c301059525964b2853513092d5e198839096a7024404785fa965b1f143fa4b298f8a1a9258ec48d097603522fdc5810bf52be617883b695ab01ac3d1936325aa4dc400682d08fc71f8c2e14acf81e62a6e02d8a6c952f2a6c0f58a9695372a6c8c781f323952a6e0f881ed03ea464a54bc1ef03da46b2547c3db08522a3620a8a6f927201f22a9c0fd0aa529a603484e30ef64a040aa4a5f8082038c217807c949f0eec3de81350751287e49c807a82fb04540be455b8ab6133428e423f8d0208fc01b858b04e9286e1dd81e70575282e0ae837302c1273e26685550a391f6e160822f0fb5272637b807c938f016c98349c18ade12342b149bf807e01f24d6ce430b4d26ae3d28412934f023c76949a589920b42102c20516c209e24d1c197045124de02d83d387c210021e6c3d3079a1afa261c48d0876130a499c4c904f1203640682d092431bdc48dc47b0e89246602b930691eb00ec216847100f6337c05148f38e021b9c256417980ba04341a98179027905fe0bf82229147006453648a19c8609e2448d2d50b4d192632486470d7d21de2bf859e90d303c402c82d3260d209e1c381ed0351208e1cd85ff05c51efe11782ad0f7e0962410c3d908250c2e038830a903f0b4400a8414902f12543fb480f85f249c2406d35f0831202e456820e90130cc41c5480188e2028a3ffc0c707650b5e16c82d70d7d1ff627181548ff71d14a0347f9806209d23fbc2f90c551fc60a892db0355057e277815e8fdf08fc13a47ed80fa1fae26485a68fcb1bec03e47e18d0e1a0c1c142df8b721ec437442db85be1af416d47dba7120ab23dac7b50951) (ReplayFast.packedGroup 6 0x1bc498883920cd24c67ba89af0ba614f420e8025003206440a18353126216e41bd85091ea6114c4e1895780e6252634b85d0926326bc42f806f21ca174c29e81f700261ad42be8839883a034406284bf0bfa1aa2009c5d30cda26bc42f8f791f0a01bc35f85770cee1d5c27180128eaf01c4037907b083e420233bc4251e69004e2e9853d00263d4c4d7885f1f0a19b47bc86bf0aee19dc01281910032050c1a984510d5201bc87246a9883a2522009c9af10be3e142e9866d1eea3de435f86cf0da61aa44d0899d12621a2435288190de2004a33bc06f1e1241aa009c99b0bd220e42e9848503d2217c0328f6712ae064425188550c72081c009466d8a7a0344038806f0052009433b866d0d560c8c93392b109e6138c3ab89949f0b01bc01280190d0e396c7c0c19102853df6038806f20f610848424f799ef201bc2108f7c9ef301bc7bc906e9efb419c7bcc1911ddd3dd642f89af00e601bc85a90b3084242f27b5c1691017202c03c485f90be10bc7b5918510be0104217842d1ed6174c20e8071004a00640c891bb247607cc7728ee10ace47a4070816900f21bf436d820f037604fa7b8c2c701493b862bc8ee490bf3dac4d7885f10c348b4218923090bf107477289af1ed645e40c88071235e009400c857923be05a47b8885d1dc2218a42ec5e10bd2179c42f886110ba3a462fe8e909ee326bc7b592309edb206435346ed8a9e1bb43944f6b8852109c21185d3090a026c4d7841d01a20314038806522fe48d480b91b5032212f425f81f309c615e48f2816910623d3c90f8eef0c913d9e4ab841d01a2031403784bf1336128c8354f6580e201bc0f481f320e53d8630b84da9ebb08b413c4f5b839a29b27abc60d0b813d4e038867b0cde13ca3e0c7c10e5e0d3a7a7c0e30e8a349437b800500f13d2e0128019072e0e6c09e4f4984661e7a2d0c251069e3a242d04f4581a2031442c84be9e8303147a04f43818a10747a0c0d1097d3cfe0f88b469e7b209440a4f2d83664242766c0c5003238949aa89b18bfe1afa0ebc0c50032075a473c3af21ad02ce03780b307111fc601480190d0a10122e9c9b1083a01bc01480190ba61fc42b790ed21f2108420090e28fe3174c3f888e7083a3b3420f806f1e764392059c0d100de00a493380b3086d3c7677786be9d9b174c3f888e712ff01bc87b49499292254c1f7897e91cf1074037842508423cec87047f18ba610740378029003243ac3f8842b08024372123c2470b811fc603790ef0ba726c447385d30fe2108c217842d1d9a15bc91f4ecd80e2009400c9239236e06442b98143027e479c1a981bb01c205a40f289b323f11fc6473819111ce26c42e98ecd0ade15cc78e87f101c2107403880250032050c09f835303763cec79e8427235e3cb48fa4f3d81c201c48d891f71e5b07944d94f1d883a00a400c840123be109c8f04ecd883a00a400c8ecd1e3a109c20092330af2478a78ec029003210049174ecd8fe201c4012801901c23b348dc819103ca050c09f8353037626cc8fd4ecd883a10a479d92369367202c9d047f1883a00a400c840100e226cc213922f235e15cc3f849b3936648cc8d8857302d247824d9c56f0af246cc0b491e293633cb4473cf1d11ce460478489af883a3cea473c5d31e3a460c06891850ade239c4d985e10bce26c44d78ecd0ac53c7620e80d1018a3c742138429230e46242b784bc9e7700a400c84009e3b01bc836806f1e7601bc78a8f1c846f08dc11a8660802716fc9b893630836004c1544f3b8ade3c7678e906a8ba7107406880c500de159c25085d31e7612f483549c3936e270a79dc5671e593ce677290ea9e6b10848704f33a1f610848734f318b1214fa4dbc5e10bce26da797d3790e993cb620e88e71e59174e473841d1e5a128420e80d1018a174c21484bd230d3ca694f834e8ba7128420e80d1018a3ca22e7c5d30cde173a794c4bd2301268e06289a29e2b107477241d783ae02ba451c0c5114512862508f0d883a239c2814f019e0247140e1912c9e03071c0de91248fe305a48ef44a18942058c20e856d91ce1432253c5811d661a9a250c4a10fe2129c2b68f0d09ba10c403891bb230a065c01e810523d21f3c3b64ecd8d2e3b32768c6890d8515b60c88ed0894312843f8806f21da20d424e84a701a215b40b18191032e41a484f8f0109ba158a780c06f00e241f40f281051a4915b63f8806f00e241f424e84a7083a239c062850b09ba15b484f822504520f1c86b81f1258a42440e681cb20b641a4045810505511fc624e84a1083a239c0688f011e52137428681630fe2158242cc029003217f420147f1884a109c03788e7083a3cb48378f171e021fc478a819710b13cb60c8850c8fe3079428781050fe2054484c87210a364de446490f49e5310742814f25a6f6113a791c3a3255126ee068802908b923261ed844e914f229c464825113753c7e94f834a9e3b01bc837842520d1239e473852f06ea2382473c37511cd2a3600a800715193c5e038806f210a109483e4f1580de428c212909e9e2317f4292485990b23c36250884c9e133c24213842d22f13c260379069083e419a782c6f725ce104a780c06f1e0248fc21890ec9e03109c21290f89dfb180435f4ef5a7520c22779c6290ba53bbe0128019027e0e640a14eed85a22d840aa4ee78452))) (q (ReplayFast.packedGroup 6 0x1c400c8e251e764472219c16b01c200f42b381c7101509fe0e2807100de026c19180af1cbe09fc24f873f0f9e413c038806f013607142bc856f21063d9483980db210a01bc04d807100e641d405785b9090a1e6213fc41d1e8a3df20e2c41d015e026c79d80710eae108c21391b0813702bc13f8423084e10a44d79235083a3b840e2841d0ada004c13f8167015e10a4211803d135e041420e85670ade4794070809b0a2509fe00980af135e09fc0b284328ba719a433184f28867107403785d309323b8439e8421213909fe4d780af04fe10740378ee50ba509fe4d781c5015e01bc13f886309ee174c42a856f09c6438c21090f884ff071420e869f0a1207144d78013020a02bc4288433083e11e429484dd0ace01bc42b855521c607cc376827e886707144d7885d0d4e206438988510e0e10ca418c51f19d91cf603790f71dc2428a37ac6f50d851c163a6827887a30f444d146418ade143c2ae41c5935e26ec057873d0c821c140e2819702c6004c082806f00ca20c423f8835213a43340f280e7263120d603784212146108403790d301ce07940828065263120c603790df084243d23e8c1e501ce3492382c0d100de00a4048870524ce10da382c7d10f9e107406880c500de12f441a8705106e0fb473f47d1811601bc82c842120c11f3e046808b011e033c0378025004e1cfc8289055056e0e6c0d9473f818a006471246418e7a1902323cc670eba389a0e2c73d015e004c320806f1e86191479980730b9e191c1c0806f020a01cc032831d05360de422c873f217a439485685bf07b2012c116883d038a1f9239fc06f084226dc45390a48e7b26bc39e80af0852108c0cb91e48e7b1cf405784290846004c20e80d1018a12f4070803d02c6041401480190ace15bc04d84010a27079408287d11a821cfc10781c72281026e070809b0a261f3c3e8c27f246d144e3f885128e7b02bc21484270846107479d92348e0f0fb442645139e8a03440628019097a12fc7128b8484ff07cc2718150844b144c0d540af883a004c05782251dc209fa16ac22d05aa228438342d5858e028213fc19705aa01cc39e816710621f441e389a30ae609fc2189205244248e407181f3168d09fe0b3807300ca482491d9223247e039413f81f312411f4639e80730fa2482491d922b01ca3cfa3e8c07308624814910922901c63cfa39ec071236e10c48dd450590a214d442644a586020f0a16ac505094a0b52282c3cf083a3b8428286a990c210b4217923a8a0b033c062802900322164196860108050b5616a83cf00de102c06780c500e2009c0cb89a3044615e42bd86bf07360adc14d86a9086246dc8fc91430a0a4862354c071237647f490d91450a0b059c162884283ab075435f44a5883a1fc4812849d885e403216ac41d018a006453682d5260e0e6c24e86850fe21aa4806449d879e01bc20586bf0af6268a112c0af044a107479d91df085e47a2112c225093a02bc218873d0026038401e84a50a0912762b3849c8a0b01c48dd42258e7a0894057801300e246dc0f2810502d6038401e841d00f23dac37b856725fa1db426e85050702140a39ec225002600940dd81bd0e7a06cc8e6473d802606ec0578431038e228c8a244a583ca3daa250c1e501c23daa112c22503ca01c40f491b90ade3c52112c41d01a2031425e80af002605ac070803d044a1f4439f42258ace02bc009816b01c2009410781bb044a06cc780449f8aee1afa112c1bb114502be037840b0026107406280191d061cf4112909f015e127c87584a101b6416c71287048943159c037807120fa05944ca449f8ace01bc038907d03ca04140b281511a821cfc062801901d225fa057c06f00e241f4009873d044a427c0f2810502ca05446a0873f083a3b9487580e9093a083c0dd81c7015e416a24ec56b094102be074806f00e241f40f2810502ca0544393876924fe019424e90c5015e129424f883b13311276074806f00e241f40f2810502ca05446a0873f004a023c692849d1072083a057c0c5003202bc15f806f059e433c0738308844b01bc038907d020a10744ce8f39134601bc038907d078e435c0f883cf219e089407589c305524b140459091039a416a4e1c06f08ee26ec874499d8af22672112c19700de01c483e80c5004a06e4111822521da0f3c1e38579219e435c87580eb08f64b14796473d8e7a26724cac06f00e241f40f28065132a083c39f8d410341267620e802900321004320499580de00940dd8839837a3cb239ec8390ace01bc038907d1d06102c009841d01a200a400c8579213e05940f285771e86100476690dd20b6012c0e380db041e1cf422e938521d211b4051497f841e06ec0e38a6d20b520e626e8f0c8027107406880c5002612f441c493195aa106c42fc00f002a1e7a41cc9af10be190603785d30c8243722e9c67721ca107c87b401390be26bc03780130ba6437484f85790c8343ac21590ee8ba701bc2e9909d0af219dc87245d380de10842e985792145174e210841f12fd004e7ba885f135e174c0378f8500264374834864121dd1c162bb88390d7d075e7a581d68c8301bc21590eb0aee064420581e9083a3c74067806f004e3d0432385ff0c8226ec86782b721e243a486284890b6e1c1241cc6b501a2031476684be8027174c29e81f7135e217c00986b50afa) (q (ReplayFast.packedGroup 6 0x188a2c8c59120451c6e38d84e68c4b1a5c31248258d1220922cfcf6d0b3909a660b859e84bf097c1348036a1331a64144906b8b1e17426f1c52f0a6236326d1cda31bc5360e2978d829edb1c447b65067865212e43274da38a6a368a830c9990dba153a82cc19b03b51fe602e87f8a09716042fb434d86560d326c1c5311b05180e30186bea08f076c0ee904580ae050a820d24f0d4940f61358452a07318247f34273827609cc1aa47d98fb240de02d81dea06b20142924ded8522174231dc3010c7537ae1fe84529b5b36b46f64da98a6a36a25e4c52f0a622ed25dccbc90a6a2ee26d5cdab0a5e14c46c54dab9bd614d46d5503189221172817c6890c121bd2815c5311b0d409e30483011fcd408e14185d0a03f1a642e8501b8bfa3cc280cc5fd08b11f660ed87d903bd405630486389b2b007c01a84009b0336546c04d539a8614c46a9501384da116262dc5290a5e316a807c6890d1631e2805c58d04c211424a3c013128d40262c286070bed40162e885cb050e18a27ffc53117812f667ff8bd8a0074c1c0f04fff8a62149c5db4e2d818608a47164ffd83b6077c07782289fef0f7422e4ed18c123b427e0cfc108b93fce10c83d49fdf1a6414485890b993fae2fe8c609daf3b5c3624fe79a7a20527f1c60d0bba18e27efc3e30a493c7e3448f1e9fb70f742304f1f902a495c409865d1e3d3f5e15584f29fa70a5c2e74bd9977214ac5ec4fcf8b1a098429f4fcd8d121a2c6df4fc98d2e1a027e3ce890b3d3f1629c85331b553f0e24584930c9d3f062fe8d6a9f7b30fc2938c409f7314ac5524fb5985214ac61f46ef8dde1a8a7d9cd0f1f5f14ac67d4dd99bb214ac6c24fab9bc214ac6c64dd79bae14ac6c14fa592c63a826eac52b1b1536066ea852b0a4e36026eacd7f0a6237527d0cbc70a562ed26cbc5290a6a365a7cec5290a6a366a7cdc5291f35368629485351b411b0e308868f0d853e6e29a8bb69b2b14a429a852f1b2936b629a8dac940b04ac5024f978cc6199c2e54a75976a14e453a4ab38a6a2aca7c9c535155d3e4637187a294e714d429b8a729f1b14d45bf4bbb8a6a2eea7c5c53517892a162978a849efb1c2c4084f798afe1a2c9ce4f7586521952744ce89069d38f671e86549ee34ae432a4f6b8b123d9e34c8f289e331a9440987d7253e167c26c834e88c70ca42314ba59e322e92751c5e71d453d9629c8d82955714d45554f5785fa193a7a5cf310b9e0a3c3274f4584a20d3a7a1c5850c2217d27a0c4b50c953cee0fb8c969e73124c06a4abb95523ce4552853115753ce629985391b012aa629a852f0a6e2aa279acac50a72362a799ccfb0a722a4a796c31d05b93ca614485d09e3b0c747844f198c222e7a78bc48b0926194278ac48b08b93c3634b85ca9c33184470c4f0984ce0b72772c54b18093b8666d86a49653178c2f38bae8eff1dfc3448b289297004c4a54ecd806600840a14ec58d061b3435f4eb3899e00da742cd390d4939f614485ce9ce34a5c40447c3874620543e188088fbb1c8c3ee4e378a964a8440a4d6b87c60f74292484d8d1621347464a698bba20ae6b58a691055389e2ee8eaa9c4b4a643624e1d8c1a1774928491f923e1a9a70dc5e30c7537e624986289ae7204c3534d698b1235a26b8c7f3100618e26b5c68f0c1a1b0a69acd351c0135a634a85ca9a6b18346fc4ce98c1218446fd49eb826604c44f54cdd8c1218445f54cdb9e52204a66ac4d10d0133161cf8f3c98c31a0c6304c978d9e15f2633c6071bfd209641286a4964f10342e04aa78c12178c2bb4a6d8c124942534c7c51029287e3068e18938716e42bb49b784ce11624d8c8130d4125060098940855b33543088cda81db0394076408b81160ab24d3c1ed134d02be2ec80ae935f1a3c7ab499d9d0a39f216cc39b05b126560758c9692ff01ac70d492181ca34d247ac1f314d11d5e3468756808b01147b84677885219da453c1ef1d89201e2438e1c900317646b8478581be20023c1c2eb27d91dee3678cc48ef3037c47a466d81d21e12220c0e7270110de23f878287a301b43bd432380761de218fc57b07a1068603481a08167009c06782bd004a4ac4985807100de0c8c18f8109081600a435580d119da10dc23f80b30cda11042b284dd03d6010c92688070551228e1cb8e709143060494148638b7e1e4a430c08d011e2d5a42ec49505e6035242cc2fd07a9215e45a8535117921566748003001e287a426cb2d0d49210e33e85d0907b038c3c9483b82d600f450d483987b2105a41ac2c1044d202e24987f185e6189a3c9ca8d0f251cfe294873e8f9f178c2ee8cdc8eaf1314274473f8a6e14d4553473d8d261a343488e4c8e2717942ef85e91c6d1c1e2eb85e50bc635ca376cd6d1ad635a22b6c03b0ad9146608e85188c4b1a041f086238b2200da2bbc689164e1b0a2a4c2430a9115b606c8cdf00f1144e248851b0ac110ce08a92e884ff0e6c36789b0838b188c0698624815f1a2c2bf8eb30d45026e2df82d08027004c038806f013602bc20e80d1018a071413f84bd210109fe04d8f16838b01c421384291e2a46f2009c09b015e004c20e81c504fe108c21484330a2615dc038806f06461afc7a291b48a2701c43f88f18886710a42b7857900e210cc24f81e9237d127e038919c886710a42bc8071233a108c20e8433018a) (ReplayFast.packedGroup 6 0x3dc432542158d0a17f410a839904d614fc1bb83790cea19f45c282731c5a251c8c347bb87463b5a358c0950132148a356c29106d1189604a809902ae231a2c5c3150c42193a276c6710ce6047a10ac5fd0d0a08541cd8267063a116429f82e50cea19f43378936855b3ebc67e85351a1d0a16294853512b9098622c853f0b16100211fc9710a5626a210ac5fd0d0a2dec10a900b20263a4422c85250cea19f4337858b0c4a098415686cf0c9a1954259862d235a032c067828506d208fc1b981590a110ab62fe821520263a4431286b10d0a116429286750d5a471435b82ad09da482406391448d634c1c9aa8de2855b17f410a8e910c4a1a145bd900b20261164292858b06e6098633a86ad0cde19f412582610d9e193432a8605096618b406580cf047e2e8415646ad872a1b445c291c48c4b17f410a829b08b109869078d8117422e948fc82410ac50856947821500be3e0210ac261042a1b3c2fe86550af2098410a86cf0bfa1954870928f0c4917262e486808c870e5410e81e08c4b0764957856f1f850ab66d08d63253a41044098b7d074642945fe4261a51e190c8fd8215064e0ca44e386250d620ab418a85fd16f61a1414d82950a7e19f433783d30036006435682610436073c2ab851e8d5b0bf489281f707660da40a48da11ac64a7440d881d0e561d041e18a2523be3ebc896816c8c870dcc15646258d9e17f434286bf0cea313c63642ad85360ab21a2c3a3140d0ab619489c7062a0c9c10a928f0bfa1a1429f86750cfa19bc1e9801b0032017c1c1821703b24abc130c0d50966155c64b4215a51e17f434282151ed609845f991c50d6e18940648ec70c9e43843dd834503c207741258121255e3f0c29e8dad1b56354c34482ad1dc217845ef46258bfa08547b58261238a1adc3428bf3138e0d141b984ec8b4b0a1431644ed845248221a2c5fd1ed6471435b86ad0d0a2fcc29f867d0cde0f4c02a805f054607841b982852289098610a8f6b0652271c14d831506520c9c94785fd16f61a1429f86750cfa19bc1e9801b0032017c1b982610c8618b475c91f70a3a47f2130c0d523fa44ac8f19218842b4a3c2fe8b7b0d0a44a45f983b1042a09b42d28261241e10046278345005e010c27686251e9e3f0c6c044ed8bfa44a410a85a5189e2dec3428bf30762010c9478261068a1a0434e8d8109da3f0a5efcbc917bd085634285fd17e63cc429f86750cfa19bc2c683d3238a016c02a805f0d6e0a8c0f08383051a085406982f723e92fce1ca86d122f2195410c80f317e544a614d91288ab7156c06a51298652271c19383150bfa2dec3428f310a7e19d433e866f07a6017c8948eb90c8647dc28e8d80a2530e0c6c092190d6e44a26a9cd530a5e14d46a25219a3ee192c28e848b0979483e00988d884c71634131853ea41307840ee810f1a55451689587bb228947f68959124a3f7017c0a151f99cb22e8401b51f7a2aa192c24a862ca3eb12f43274e138b1a44e2267c4cf07c91cf639e8e12a3cf0e640f081dd026e479a712c3a31c4a4e4a8f8c53517a90b2615382c8828f15540a34faf8a523eba387c70f0bed3c5e78b804299932c2c29a8b088a4f149c664852b194d149e2938531194920261608808a3cf025401b51e38d6e078289cc5fd0a7d378e763864e933b26749079139058e47b26d6cde31b5946fe04c91be9f8717f45bd851d1f863f028f0c3a315dd477e5cd852917392df694f8bf927262df28e6c52f0a6233ea88ec1b122390ae617382b897e72fcc35f51cb85ce0ada8e2d1791d8e19323c2c0470f09470e08a82aa97e72fcc0ee51bf87ba00da230c4610b160f742284105820a05428d9c2f9076d46c69338042a35f19ec29151ad85f218b28c9c3a3077d2e8626a81b1174a40c429142ad855a2e825d2c51d0a3e11740d8824097431a9c37a881317424a7c9c98ba49e2f3c5c93751798caa45e4326518f854e39c28c4cd1b0746330266ac69b19a9461e29f867d0b1616341aa9183826e00da8b3c33d067e00da1a0c34122cd46061ac8680a2f3123c25e5167868600da8aac48d09794516316864ea287421427190eea2831b3c5c2864d227b4ab402150418d1241027a7c563092a123432746f58d121bd266bc06b1e9d31b66368042855b15dc79e83a3227a14c41564c91983e184460e4ba5992618446484ba1974a2e82156c2ad19ad44f6a348caca263330c9c98bd497ff0e8c5ff4a25944a288a897c3a3071544b60988d0e90ab01b442a41118222044c340512b819208a2894c19703c1449695781d89ce34e4c1d18e70a2473a0440a4a1f8746287a88ec4d50a3d384e3458e12a1f31f5c7504a258a52289287bc02b1bc13a562c08e949c2f1a243468e16a1eb1a2464150e78bb2178c5f550e181e6271a5d8cbf50bca2ec2869c5810be943362ed8e48a15b403c350485994da40e41cf8858a14b14a429a8c2ca13b12d43274f1f84a23c7a48fc2510b3f247c32e859e9f571a642e64fa19bba14ac6c44bcf87e642725dfcbbf0a6a2f3a769cf9b1f41378600d814311ed2c9e3038b269bb72ddc1288bf49b8f14d46e34d9b9b3614d46ed4da19b423eaa6efcda11bc11b1676986c49bab03242b24d639ac614a46ea4d639ac6377a79dc53d1e7542761f88d4ea047310429a8c2e9edb14bc2988c28982f1a5c34086238b1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d8c587937119d60374854829b21a10f462d88093012a0f443ce92ef11ce20b482883870212229a473c3d10f4249fc2718097012a3b04844482d8b620f449b1848503e201b406680cb01120254473937101ba037c8459095052a20b42e748ed8b62026404a90d9211a23b483c88e721b523b604c90d90126415c017801b11da13f4202856f0cee435447dc46d127d23b604c80cd005e46c404a815691cf042447a488d8b62081406680cb0186026404b89d711fa1a64492828908160dcc80f893b0cfa0e8c1b490d9218242c475b847f07b61ba426e92a088170dbc1c94205840a223447386b1135202548488097218a102c49288ed070e435a473c0cb0ce219ec2e8930311cd23b606589250766068c438888a91cf02548488097218a435c1c38924911b0dfc1bd8375111a16c404a9091012e4314065801b005a42d411986e90e9a2c3c47690a704ea0afc47348ed812e431411980952122024c82d80cb058a239e3c388e6911b0dd404b90c501260a5414890cf05b6429c160888c840b032c061802f0056006c01692d321da4374476837f07020dec1ba82ab051a41f485a85b721e2081447d909f045226d420148fb8056006c0b2814320d1081604b90c5046600ac155907d012a424410287c721ad23b647d837511d923ee2eb837511f54376049905b013243a486e846d06ea237a876c09320b6026487490ed21ba11b44b850ed805e006c20349b5805e006c25a84070879102e4eb840b019a026404a89b502ae0254848809921da48ac2a189a9133e133422652d7a1e216dc85a52d3938a0dd44784c618bfe3182967c1b30a454b362f38962a5971aac66752c5872e099416e47538bca1d4a362c3a30d8a464a961c3f31d414afe74990e7207549b6341868717ea49b47034f298cce198c79452bd8d661ae432a50e7884e40925f1d0e717c617745f252bb8a3615721a5c0e501c63fa211ac22d046a0d2a95cc65d06950c1e0758306a55b0ffc80b52ab8a7228d2954c3dd080d4a869af841a8eb71a1435d83dd0eb6101c28d9036a5331a141ff529787fe39fa94ac6b30d72123493952919aaa178c6ad528b8d0a1a0c9434ac58bba295253ecac5026229f2943cdf51c0e175c6fe5285855600c414652838a62361293ac68524ea49de2ee85e31bdd49d634292719be617646fd526d8262298a935c669019a1ac42ae52698d320da21c8c331054e0e42137c60104de3cc2933c69f0a19499613392618c0214fa4a3c495128d49762fe864a964f177c59341d58d0a075430089c6a4b707ac0f19072a4b3038c31b830c8f4f0eec3d35229a4524e8238dc6ab0d7d1b1e348871b0d8d495e8d883dd008549563448fa492c7258c751523b892a48ea022c5390089494e08781130a3d289604b82f31449493e35d81daa49b16e442f4863890e218a379c2c508da1bca922c0d900f9490e17982bca47f0fbc2cd41bfa21e45940df9158913f26f4454825111952226444889f058a399291dc2f90c5148d610886db0ecd05460848150a46704240d5522f872a0772915d0ed0a2e43a2914d3a9060d488e1ed847f0829487e2458ff6967f10fc28e4209845e0b041044b3580aa10e40434ad5822a057244ac0510285224e07a822890d716dc3f287550e0617b242fcad510be10523cbc13110d51bce9148b410f2e2cfc2f185dd16762cf42c486f308a6092c579837324551bce9148b410f2e2cfc2f486f316451e5e9148b41245e48a45a09223166a1a3490f8ae3112a224c20e923313de48d458b92491026204440e86170ee61d04915922116721b3c25a923b05fa0f0c0fb857d0a7a2ccc262813109ce139426d92a502960f64026859907f20ccc3cb523ba4422ce425a923524522d0458b864f0c0a2d0c82083a3161148de0718ef500f948ae9148b4124462cd44f7921f15c61a349158ee0a46b0dbc579523386e62bca379cb3307ce488c59a921f15c61bcc4f7852f09fe2ce2379c4c50262136c3799248a46301840c18274a447488c9148b41245f2c8c2f38b3b0bc22cf47b58af2a44713d4911522d80c209d2915c131166548a61ba8af2a4472ce4910c52f1665487e1b68af2a43719ec28f852307c640c23a9c4a307de18e43a9859aa433119c31e50d38c123e9486984650c7147f60fa8f4f81d611ec96147118b021c4438c8f4f0b3935c66b885f4a3f301848df420181d608028fbc06727c547d6075830909561b9c3b551e388fe0f6c20947fd83e61ff28efc43b01f215bc8aa5129a2521e328e2c2750545461e071807ca2f31a349535145873e354a3d8c487045a1ec2896c39f104944a65b890a2a24b1a7c28350e18a6221e2851c3310719402e40d8e269387257c2978992915b16fc4e1420d81c20834456807a9f87257c4a9c52f0a62254a7d7c16702ca428a4e4c3310cc116ae01f85ab13913e0626e85069ee301bc271816920d13d3e825824b054a0b724bcc5ff0da20c84326495f92be14d44bc4d5380e601c434c901f0cfa0da2082c165020909ce1cc82729a1f1b4c9694c6d8c0226da022c0dd0089098e300826285ab036416a4c4f80d24c62527c1e7149d26ce07089b28f6316fc3d8809a820b07940824bf380a2021a5efc5251f9e20125d2cc470a6a30d25bec05f0801289607e935c940f2614351495d82524a924a3c2ed27d90d361a69192926f) (ReplayFast.packedGroup 6 0x8a41ca8de106d60e4a011c023012600bc015801b005a04fc8f38142827b0c7413a40dd8d56033431240db863a1932044c08906f602241b688fc81b3024c04b8265052a0b6a04ec6730cfa172a044c09d011204f40c5813d013a022446580750126025c0a28157063a036406e82db073626f444580db138a176c4a689b51f89036e44589250772032c34c8289036a0ecc356837302f2036c4324157827a027404488cb1152055c34c82891d96273444f89d7231e24920abc09d011222a404e8089138a27341dc80cd01960dc20a2c3b9027a02740448075019a032c061809713aa0514454832d0602055c4e289cd0c4e181c0d1921282af006c016869905123b2c8e24145813a02244ea83b9027a05144de85d7138a0a2480f867b0d6208fa0a2c60104ce03747988144827b027404488fc81b3024c04b8e68811300ac1ba838102ae0dfc06580c300360ebc0d4813d0446211c04c80930112025487f915b22ae45648a980d90076079c214847f23ed06a601583810126006c04a81a882af0e04049802b003602540ab81a98352050c0ec41a986fe06a20dfc331069906a6017801b018608a404c8095267215cc27e8521080206a41428942835310a4354415786fe030c1118847003600ac09e8099012602540ab81bf04f610a40d4884b09fa214c297885a83530dfc21481a9124e13f4497852f126906a60658093005a07fc88080d900760dd454785b10b720a348af4157803600ac09e837f10ea032c015837505560ebc0ab83870351055e04b8e6522c2055c8a541a9812638ac8b1914d02af05a442040db8186025c04a81bb03fe04a4111915322c20e1c8b1409d82ae0dd404e80db01ba06a406680cb139a271445481c306e32494153862d124a24ec065809713ae0ecc30883a32429070e1b7815681b706a40ab80cd0196025c06d8371064e0c644e689c5124a189c4ea88a9054e181c865921d052e16e490040db81b602740ab83750352051418e88a9138a273404b828f053a068c0e143d18b7243c206dc09d02ae0dd40d48145063a22a44e685fd138a14fc33d86b1135225c422380db03470a9c49240db8132025c863829701b505161ba89c5139a033406580c3012600ac00d8097012a189c19689d51146180493282670c0e232c49282e30736486c4458145132226a409981a322b906a60ab8f6b0139055e04e81a902ae0e4c2c492650196030c196829b2035070e86285b9215d055e0d482a102ad06fe78081be8353070c47e809d03520f440abc8f101960334316802d051a055c96b43d1819a032c6b483d10bfa18a20abc5b902ad0f462c486950ba20a4479841a991fa0f444688903074606a414f8093012e26720d4c0c30056006c1bd80dd113206640d48087112a1af427e88f715510f461c988d6840b0a642e841a98186006c1c0829f010e10e422c40dd8126025c73a409d813a03740d488fc8387032c1c983ae836b19cc42141a98186024c015801b012e02540cc808706fe0a8414f837b09fa10ec21c82db112622540ec8847036a06a446f41b5812602540ec809922d645ec2cc8889222106a60498d9f035106b68818599221906a6049809722da45dc88986f322f903761ba89bd035227542eb89c50d320a2406e41a9813a275c4e6818b035224941d1836d124a0a7c0498097035a0c7416d41ad812e22a444f82a723d906a61dc80cb0765062e1b7893a81b7026404b92170b7247fa04ec0db013a062c1ba89c48317036c0c585db0bae0dd44a689d5136a39820c5c3751379036e04e820501b6055e065802d051a025c04a90af210e0edc38b90b081b716e4478409d8196027406d8699076d037606680cb1de5036e0c580dd01b6052404e82050196055c33d84f3076e0dd404c80951352267c27190f30a2a425a0abc5d1013a032c0ab418b813a032c04c80950a4619c433d85d102af0a241db40db8b62081404c8093005e006c0ab818b209e41fc06e850f01b60f6c23f842108da3c9420a40dd840a0334017801b0ac2159406e84f50ade101433b894c8317027427780cd013200ac04a81610aca0d948d7901e82af055c04e80cb26d5055e2d88205013200bc00d809520e2420c83f8517090a0f6c0ab844f0f564d8c20a841d0842101483d4157813241fc049904f005e006c23680db880e41ea04ec5b1040a01b404c8093011200bc00d8097012a22341ba8e5d11da055c54b80db20e2413c83b908320fe145c24283db0316420404e844f08da41ec21a8402813b145c1c387af0f5a02dc3ae873527ca229c0d6809d00221e1a0c5c06d01be06d20abc3751cba23b4066802f2362026404a818b0352055c04b8099218e024c82a802f003613f4202856f0386430a0d4c099012600bc00d8095070e414484981a909fa10142b7908f038719dc47d41a9812a026406681568317033401791b1013202540ab802f003613f4202856f0cee241a06ec0cd0ac213dc2b240db86ea397447681f10b6201b404c8093011200ac04b809501ba43cc82f9097219211fc1c383d10f3a4d8c58792ef26e233ac0d480db215606ec0e190a1031641b21e8c09921e60f6c23f802f0036105420e84210806438a06ec1f10b620264017801b012e025424284e307a2424c863838701ba106c20c83d9083a101486f40dd8132025c863809320ba121403680890f3a)) (q (ReplayFast.packedGroup 6 0x43fc04681ed0f311eae243910e822f0d7c08b45c7890e06b4826842726ce16d488b4117a21e3a6c74e8119022e00c414685c72232045487f892f053241343d588cb03de4454248848d2222444c42d88408f5700c44769113091612348889115222e145c3d58935857a441a465ce9b1d3a171c14c904d2232121c2d8808d119524be74d8e9d0232045c018828d0b8e4464012802b01aa24bc82681ad01f2444a497c02b004a035406b8e9b1d3a046408b8031051a171c88c84870b62045487f808d125e232e4659366925f00ac01280d503c6440469b93ed1081210e3fe814f02aa445426e85630ae6210c8804927a22634dc07c9101209a05a4214807e90b7443c146828f0b623f4c881904d10b6445a2e4c1552502478a2e3c5c70b91249614a910482b707d40ad835d2215231e0f488c691af138c2df88d6922b16c43ac910e921b11f49b8490785da4d72481c08f05824b0247ed2d50dd123ee218911691db039407488ec859b0b3488348f181ce038c476d10100a64132435c43101ca11ec8fb484382d220b614c904c8f3f0a54884453ba09a442c1dd80e10522440c91482bf058214ec88345eb8c660c3216fc0e523ed0a760b1814f03ca065c8804297a21a0f6441641ad852e210c88440538532443c88291170b721124886842107b20b7c88a8485082a1e8c96a86e9220e014c14f82a122061e7c884405388924464476910d222e44142db819500a6440c0d6886b0fca1074215875522261c0c2bc92670bd5014e88b805324f2444c14e910e91db445c319884a90d7440c0d6886a8f3f0bcc04b80f500de2894889879f01a9239e1c381ae802307c403488e726e20aa4721801091cf002c0068eec87af18d407582f505e2441488383d722061ba4944854491bf0ba4882823311af0b445b08ec091a343f41b2c36522151326264807c8fa7058c0b482ab21f9087e16087d32451058626e84e302c105f60f981ef03d243f487f910102fa087c826411b85ea3a7474d8031023623443408cd50d2e0a32468c03105ea171c1ad828c919710a488b48c788f63942461c291220522fe14f91028023004416840f780de03dc06a48b7884e15bc88948a9837606ca44cc1e70e89224e264827c911b123c2b7856287c30f84690488b86be43f216fc06f01ea112488691df221e444c1ec8479083e445c011829d092a035417982f7220e0b7c882488989de2b52441c185256521ee21291168f3f08b423c80eb092a124c88a9111012221ec88081e910ea1e7a43dc4790c3a21ec3d192d504f121ee1ed841510eb16e488b421f8c3a4424075803f00fa1bdc97b821f1eba441210fc61d221203ac01f807d0e021b9c37b92e708ea087c2d88841223212542499115222202448f184dd09c643f40c0928515aa0d9487f910b03da47da10fc47501d6503c8888493223218d410f84ac90cb00fc429485b807e2a3a0b0c16121f9214e072807c9047208c20a429d889244341ec91190a8618c4884829d1059212e1509108908f03ac31b84ac9087150c88b461d884e107c8268449221915161608308843f109c2438759281e106430e91110a8a087c88a482d8b6a44340d68421199a208e7c885ec8f5716d41ed85f1086e11543d584e326c643f46668421085244348268185036d1d0e0478f4887af0f5c289c0eb084e218a1dac3b5276d0f5e14f904c876b000c00689a4843f124404c80730c6a03ac23c83d7082a4d8c3dc84ad0ace40c4289803321fe07b40f181eb2216440487e82f506ca03541da821f05550f5e1eb90308c3b003c31a80eb08f201b49f287fb0dce208a2a1c5b5084a18d407584790a8610549b1861c8a8718d4075842508f2150c30ec7b91059150e00a80090c6a03ac2a18309057e16d421286fb1c8601f4168904d220a0a4c88182c10a92441a2a1c5b5084a18d407584790eca1d843b593630e861b9c66684190c3a12b41eb83db0a864444818911490834424075842710c644141489109084e18d423c80eb220600fc03e87010dce20b610088238a6212b23d7c4871d7244620adc7af2202056c08a90ff03da4b1c88547af83c643fc0c391c28f3b026c88747878b7e0f64243841a8e2f2dcc851470d844e0eec0f392348de715cc27946e19a260e8c65c46ad98360e8c6024145828a3072354caf123c22c0a13dc27b142919de78382c51d3d189e07086e08c4b08fc52345618ac21894535813114cd1896094812b15c915864f889d9026627b20a9c16902a511b607387da888f0f646664403a09240942df8fb687270184203438180b60dc634292a883071a1400f8182869b0d342db85b920510d367dd85b51f510d1638684aa850b278c55f813114f109ee1a28a08847f27ac5028a7e83530e8c60140fd8ade03f40cb8ee6834703e45f9418b8a6a30920a2c3a3180d04e600989410a6a24f2044c5370a723612011c0890046062c1cc813911ed022604c8095028a04840ab8e47047e06a40449179034614d44ba423f922a14d448641a9917e14d445b4145828a06a4461897b0a6225520d4c023042e062a0a2c093012a06a2011c1450045070e135901a8047024c04a8023035307640c541a3921a45e44ac418b910621ea0bcc093012e208a09ec01b005a04f20a2c14502af0a144bb852b12a905160618145012a02640dc8520828b231c2b9802b0186) (q (ReplayFast.packedGroup 6 0x157428d911101221d1437b8927222d06be08c911501ee43fc887809b21fa040c69288550122108c888910d0a36116a0d3c0250056035c47680d5091a444a08cd10f0206026c87e87fd0e521e9408c910503e6138c14a81a72212104c478800f0551069e14c91170852413208cc1af2212443c18591190b7e04641a181a68233443c04d90fd02060b9c88381190ff90c2e0d79109013643f40f9910f09c6040c1768551055208ce018808f1269080e2df8930835f23c40d3c09b21fa07cc88784e3022f21d449840f781ee045c185809b033613b488781a708fe44443d785d0834f02341859105013643f40f580f7221223c408b85b10f3103de1019119013643f40f5808d221e040c012802b05da15440d380d501ee03ec07f904d2202444c0b48479189d069e1019119013643f40f5808d221e01a423a8493092a123c9f29111222a444c3d283db09c621ec2094117a212045c1859105221e026c87e8025005606bc88481a7221623c41019119013643f40f5808d221e040c012802b0552138c88a8ec7101d069e08b88f1061644140188233034e24d2119d10f013643f4012802b035f11d423c80d5222603e469b904d0ebe440208bc8f1040644641859105013643f40f5910f02060be4179910b220e0e1c08b81a7035e121423c850f222a444c2b7934c840708cc88488f1040508ce1d780d3221e0c2c88285bf013643f40f5810305ce0bac883910b0466237c1c388d709ba1df410191150e9a23b497791130c8206ba101d10f090e026c87e81eb011a0c2c1019104875f443c243830b220a16fc04d90fd03d602343cc8343a21e026c87e8103004a00ac06b88ed01aa444c246848b222a23d4888430ba21e026c87e8103004a00ac18580d711da23c4889910905d2518c483871f0916446488a9111222e16d447a430b83360c2c1a1809b21fa07ac046910f075e446414c9117209a16d49e543af811a026c87e81eb00d2066c1858343133249fc88781030ffa445424a88428687443c04d8025005600c423a8487090a446488a82f7051a03541a1811f09aa13446ea430b8616445a0d3d10f013643f404681eb02060aa42719115189e058c03487bd026a3b6c9778827070e16a40dd8a4f0772069c880430b8336443c04d90fd004a00ac18582f70aa20ebc23a847901aa444c69b892701f2440437b904d25fa157a1d7c09b03360c2c17b85510b62026c87e81eb011a443c14c93cb20990c2e276809d0b9619ec08f42b185324412149c3c7075d08268c3817f800e09e208ccb610dd1045e4d687328137443c04d811922320bdc882811705e6441c119887505a1045e04d811922320bdc882806b022a43fc17c910b05e6441c1c382ed221223c408b80d3011a040c019874d1c864bbc3d69370823308243a6809b02fe4424174910505ce0462104c11521fe026c0bf910905d6442c1739107070e0ba48828233022e034c0818033161e4bbc15881af0be21d9a0bfd10f06164414104904d00ce045487f809b05ea442c177910711e2045c063808d0206121c3de89a70ed206ec14983b9077605fc880429391e217ac88b4209822a43fc04d830b220a0bd488582ef220e0e1c885805322020eec47882090526440a185c7ab11e2045c08a90ff011a443c101c5bf0f31046688382330f39045e04d80d3018e045487f8025005602e40f781e303da4454880910b101e014c3c182f5223241348849105221e218c289841d116e4554889409ba21e046488c802b004a026c06a80d7022e441408a90ff011a16fc24382032202078c3cc420381ae014c69b81fd8c3a218c82641198136080c8858033235a16c4887811908ba444208cc02b004a026c06a80d7022e441408a90ff08fe04640f1910100a634dc30e87932099046604687988137443c0fe9113022e441408c8515220e11d4035811521fe0234081809b223212542499115222207bc28b83db13324f9439a80b7035614e4227409b846611d408a90ff003a026c2df87550e861e940f786c1222a0f6c248911083fb046428a910708ea0324101910b022e441408a90ff00560c2c246910f223244542df81ef0e850466101910b022e045408c88ed0aa2444c246848b089a07f482680e301c2442488083c9256907f687f88ed2226122c888848d222a145c88c805303b2173c0299101220a443c2df8acd03fa066452646c188ea032420a8759083a41340c280868a2b00c415e4203822a43fc081803104061b0439a8515092a124c36e91148f5b06bc23f87678a1e33b488845158d821cd408a90ff03da040c01980310ece145488882bd24fa441c28788e68a2b045487f81ed0d821cd40818031057a441c1c38515035d1d9e08a90ff006604643608735020600c488a88310dbb4444453838712691b061018551022a43fc0f68117220a01ac04689990d8211e488746c18406045487f81ed011a045c882806b0aa22664015802508ea035436091150ece1d4401891131a6e1c7c880910907760c34317862b0b621ba449a46c1890a443a2a8c0250056035c47680d5091e444a101c11521fe07b40818025005600c488c88cb01ae23b406a9113091a122c887911522221b0428b82030f5a10dc49a420391da444c24691150916444428b80bb0e6a1b740d585510376159c10188a12201232e88c87ab221e045c88285bf022a) (ReplayFast.packedGroup 6 0x1d9488886fb243e297c88640b980e60574889931f2222443c0ae911300e6056c88a848d017203520adc15d222601cc88b811900a6413401180d5091e44642da815b0f290576039811900a6413488b802308620354110910f0a8644640b0849509260a3488a911102ba222c27185c923c600143d2870103f9088688b910f0b6211d4029904d0862046431b88f10a86446424a8493222a4444a0787a326c61e943b487b90e02211c336807f0ace44040b18229077249620adc15b03e643f208cc119221107f621388528233046488b41a78fa6440208ec8f310a5046649281190b72443a08cc053209a0464887842900e6441408e829b220605f63f2803f09910466492817d2232008c029904d034e035408c910f090e06ba0d3c053209a11d40d3910f035f10a43c941a780a60474826417d8046014c826809b05da444c06a88ed0926443c888940f0f464b54547803f22060a3c88286e90599014e425817d222603e488b802300a64404037910f034e06bc88c848f01aa0bdc17982f9220a441c88586e91c861d9441a88be835f443c0be9113222e18cc14f8297033206da0d3c0f9222e008c03785b90b6a441488c82f726b905f61589117034e43f40be910f035b11e421285b9108e1ee49b18e43103d069e478911700a644040f2910f08f21094926417d80a64404008856b110644520bac1e92201058617e91190926444424a911510f60f6c048822b00da23b423a801104ee08ec1219103220e0b040ba89030f7a4dc432386370eba4d8c6698413082a17cc0b084e109be138c3f190fd070a0d920bac0d302fa05760f981f511a105560c3815d055613ac2789180823b0384880819711da444c0709101267223c488480e1079e440208cd04d01c24404478910911da444c06b80d305da0ba41739119220a441c2db86e90eaa1e94887811907b244342bc811b886a12f208cc4291999026e07f890680574404826802b013503de5a39104813702e404d82ed0e3d02e60119116805701cc015409ba2024134884875f220a02e4826809b02d214ea05cd101209a1d7c882930301370bdc015c75f22090046019910f01ee43fc0088475090a11fc0aa9114802303dc87f809b21fa040c012802b0232445408e801101724464119849501aa046c8898d3702ea03e48809109209a05a43e8411b8022046488a81a7023a046c882910f013643f40d6910103ca045a0d6c0b92232046488a811b220a443c012802b00a6251c30e904d221206b43d187a525aa1c0410441ada21e187405c91190232445408e849501ee43fc01991e302ab0c2c88840b98022046488a802501ee43fc05c910902ea444c887811b220a16fc0d3811d013643f449881e52202014c0fe40b9a21e046c88285bf0232445400881a7023a026c87e8025005624c40f2910100a6154c82685132225004608e811b220a443c04d90fd035a02e40d791190b7e004488582eb05e2442488383d70dd2444c3aa87a509061e1c888845b221902e608e811b220a443c04d90fd020602e4478910905da0b9c0aa9119220e1c9c2df88fc835f047404d90fd02060be4179910b220e07c43cd41ad823a046488a80f721fe026c87e81030a36444404881ad035e446417c910b03e20aa20d7c1ad01ee43fc08c91150a364444287811d02364414887809b21fa16fc0088455221617c41789106835b047408c9115013643f408180b911e2442417682e702aa4464883872126f206b208ec11b220a046488a910f09ba047447688f1034e444c88480d30ade0bb4173855d2232441c2df86e91e5e06b208ed10f013643f426e811b220a046488a80f721fe040c012802b023a07940f891012216014c2b9844d209a0ebc88c91110b7e0f6c0d785532226144c3ac91090f424fb41e4927f053a44aa0d7c0d31c45047688784dd0236441408e823310ea046c3cc9104823b046488a80f721fe034c08e80912222146c2b2411d8236441404d90fd00d24dc4721811d22320bcc2d39106823b443c2df827c8237046488a811b05de441c17b9119011e0ba488488f1013643f403482f5221607c49f280b7035a4dc46a080d3020604748808cef0eda20b20d6c0f721fe443c287851b086e444208ec11b05de441c04782e9221223c404d90fd00d20bd488581f127ca02dc17b911901a6046488a80f721fe443c08e84dd0ae60ebc2ae91110a1e10da08ec053209a046c174910911e2026c87e82f5221607c41779107011e0bdc88c80c70232445407b90ff221e040c6928163037221040d8925f2225046e08c911501ee43fc08e809b21fa040c012802b034e0e1c0d691190466125406a82a903ca07c4880910b0236158c11083b2835b06bc0d6904d221e0a544204387835e046488a81a701ee43fc887809b21fa13741c3814d091644640d6904d02d244042b983af222202442e3448b813643f41c3814d023244540d3910f00d2040c1198495133249fc42141ad835a443a1c3c09b21fa137408c9115034e03dc87f8103070e313c0f281f12202442c2b983af2222113488c910f035e046488a81a70062445c1ad854310b64422226c4951c450ebe24892ba870f046488a80f721fe00cc048911106871244185c51b19d906be08c9115034e03dc87f910f013643f403480250056444c2a9848d220203540f280f9209a05a40d784dd0ade)))) (q (q (ReplayFast.packedGroup 6 0x3de07b812b026229ea07bcac302522f4206bc09900e60bdc79c402b805644fc89982c1227502fe1cb833f026e304205ec60108a102e607392c0816f3d5c1de408f8c02099c798407b88f607d43a2407981ce4dc203bc1c70f4d014e1ca83d4801311ec06f84690a2e06ac39c8735016e1c242278009014500ae0159211058a47ca015c2c7058647ba008c2ed0c8a0cb2007d35500423c52006c0e91235002e37688010e0e35e2002c005221e045c87e80b900a611e42438485222634dc88c802b2229001603b9105001a045c87e80b9018e014c826800502d244041ad8292800b045c87e8005017e001403d86ff0ed21bdc973811721fa07cc88a800d00ee4414005800f221202e469b807906c60d9c88780112206023c69d9106811f02e406b85450c5e18d46739118802302e469b80c50186014c82680111d3a3a6c0ad910d085a0f6420984dd1082113488c40798172001408b90fd03d643fc0068077220a002c007910901ae031c029904d002201e4883821f118501e60d9821919150016005811721fa02e406b8053209a019c9758005189d002e08b90fd0172035c029904d017a000c005865b00f101de0068053209a045c87e807702d244041e3808e80ef003408b90fd0172035c029904d01ee0ee403b86fd078e1b6c88081e50c4e14cc10940778172035c029904d00f201ec001807681ef0034047c7ff017101ee05c811721fa07948808d3701ae014c826807f0c3a443a03bc0772212045c87e80b901ae014c82680670e8a4dc49758cd70dee390c003807f05a210348874077822e43f405c80d700a6413407d910103ca2d1a007c11721fa02e407d910103ca03fc88980d700a6413403387450dee23ec03f400d822e43f405c80d700a6413488581f1001a442407d910102d203dc3cf800d8172035c029904d00ce045c87e910b03e200349b88e431a821d1439d86f7001e44145a3820902c201dc0c3400f80f6045c87e910b03e2014c82680670172035c00687450dee003c886808f007200fc881823b0172031c0628053209a004414685b1237e44448878795222d023e03d811721fa442c0f88053209a019c05c80d7001a1d1437b801125d61f4c88081af1a6d003e029904d00820402006c07b01720314008808f0122000c00691072222003c881823d23f2443408086f725ee09e41489104820302e406b8053209a004407e80791a6e069a007c2fd00a6092c15180b9221601ec08091011a6e014c826808f220e003c00180d7088a445c218807d0dee4b9c48a410180a6413404690ff0006045c87e801102d222a450d407b822e43f488581f10172035c0628053209a004408d910502ba023c048800b220e4444121807b221a47e488181011a6e44040b481748203024488880b9011a43fc0058003022e43f40298499052a04040d786f725fa2da426e910f0ffa44542b983ae835f014c82681878172035c47d807c82eb053c44e93a080f705740058003022e43f40f880b901ae014c8268175221203fc07d9113220210b40b4865b00f505d60ae808d21fe023c883800b022e43f405c8053209a00440ba8d3722020eec4548a6082eb02e406b81750dfe1da488b8637061205fe15f854882eb014c07e904c82bb045c87e81f10172035c029904d00ce1d149b886f70e7635040b0815d01fa44320b0c11721fa07c405c8053209a00448898d3701fe4404884855f077643fc454862682bb045c87e81f100a6413405c80d7018a030c0088e9d1d360d5c1b0815b220600fc47d91f682b708ec1f0411b822e43f488581f10172035c029904d168e045c87e910b03e202e406b8053209a05a48808d3701f64424887842702b6000c0068933230d045e0ae89250172057407d910101fe444c08d84dd09de443c88a847903d2045a0aed10f02ea1bdc0b091050236137443a84ef02ba44520bad10902c2441408d84dd02ea13bc88a417580a6413405c8485022e07a48808d370c3a07f4104800913561d5208bc0b901ae045a0b0c011030e0d7c155415d890a4b9c05c80d700a6413403384190836109c0078d3702ea1d1208dc011141502e605c910e823347dc37b800d25ee09e207ec041085a214a05fc1e5220102e600880b9017e03f408d84dd141502e6029904d023223c405c910510ea06bc88b411b81fa01c40ae847f090a444408d911482bb046405c910511e2045a08dc15d22261234029904d263e046c20e88b70979046e08c80b9220a014c82688f110c6446488b82f30b72441c374875525ee1e9437b84170012461a07ec15d2226046405c910500a6413447890fd023616c40b09119222e008c21481af0f2a12148889115005615d407e817f2216203c1e389a282ff09f43a892f724fe1bdc5b48005230d03f60ae91130aea13741d780fd032e077c0dc4161823202e488290fd02ba444c47884870406137427189c12229046e08c80b9220a23c408d91190b7e121c4b28798823743f40ae9113023202e48828053209a445c24785b912ca1e54a049111222a00ac2ba8161220e1ba497b86f714be046c8864161944a00a4818415d823202e48828053209a23c4213847910ea1e4a0adc06726e247dc721817e8173046417e8053209a02e417b911902b6444c420910e82b702e4177910705ee446408c88f100a6413488b86330522440c3ed85450be2) (q (ReplayFast.packedGroup 6 0x1c408c81d50452466c41e919905364654116831f2492203218fcd390dd90756001800702321c1c37685ab0e76004c27a89971306492434688110ee61d5c41e8e8482331bb4009820703f20ed2003c0030dda16ac39d870700e201bc83e81190416257c27a89971306492434684c510221dcc2738485000d04662d5873b0e0e04e4062807100de05c4839872d0452207427a9249132d001e038806f20fa000c00986ed040e07e442f400380e201bc001907d0b724212001c73b0dda0754105895f03f2081c2d5813900e200940b58003023200fc003914f0f66468a003c4f5000d046639d895f0b56004c03e86f90dae04642d5813900e2009400c85d90b72453c0a183470f66468c116825a823313d403891bb000f121420888ad1341000e08c8003000e019495b41198026046403e41d58b561bb434586a5103a1d0440d872b027e06ec09c8013018a01c4032801902da05c401e81d5233608a499c85730ace46dc8dc80e508f6214c37b86f90e024e1437384ad094a028488f808d084a46420eac5ab0dda1a2c352881b0e5605b40b8803d103a1d0409f81bb0e7604e400980b3018a01c40378029003216e424f822926720c7c2b391bd087a039423c88530df21c049c286e7080e12b40ea84a5014244822d5c7130e7504fe39d813f09ea257c299873b027e13d4870895e827f04fc390887e827f04e409f853710a104fe39d80c50272088c4a9895f09fa1bb4383807300e207fc29b8983131a25cc09f9197233616e48ce413f8dda492440d872b0e0e260c34588370272009400c813f018a088c009807300de052c470836d117620fc77086dd20c6457c8b2840f0b551cee009873b06da236239dc0130e7a04e41c180711282143428485290d3625142aa8e988e0f1c1c39d894b0e7b0dd4907473b8e0e1c4e4a9895f09fa1c4a383c707002601cc2e786050e76255c7a9853d0dea253c27a89c28e7701cc2e78605134241041cf8d5311c91c1e00987070e76253a383c6ed0e0e0e7c6a989010746233a383c0730b9e181492488130c2e1a7c82089010272219c03985cf09ba0344067806f06da233431482f1132604c421e84c50e0d1cee03985cf0c0a004c820914511b11ce62338c648e531ca44c447338d16181c1eb47298a6a25a2393c39b0c023b12390c53510f104e609c8fc28e3f21bc29c88da827313fc09c4713931a14d44b6470b8a6a03b2384c6070c711bb6376892c8e0f0f9c26d46ed8a6a24a2375c05f206d1ba664c85e719511b761038e8501c605ca365c6070bd717ac31c46c19a760b72245c68d09151ade2ff877a8d5b1aac34084d389aa134a336c2170235134e26980368cb714e46c4465188fa18d42564641a3d647a42df91dc8c4f12ec32846258926117208fc4d5023d187604b885c811b02343e545f3811a4b922f8c0e31dea297a2f5c4650be917267138b2d20110d5e1ab8f348b8f03dc4f38133140116a629c8d8c86af14dc559427196da2ddc2eb8b6481830d5c06042638c0209c413188048aeb19cc33e85cc8ad7092c9c945638bb615fc91f45518d6e1af418e864d07361adc35e82670aa226da2afc3a30a49157689483be8aa3098c2048acf05f514961df89d1102909c61388524847f08fc3128ac702522f522a1c8490f1914ee67985e71a4509c65af827108b1146e13190348a2f3ee455c4515958e14d455a412b8a2a29f4095812917a5145652289e90266280a289ccbf0bba32ea278cb29176113be8b48faf233913b62978e3289d71dfc25e44e185320da2022c22d008a09e20dec1bd2325137e1d1882489a337dc29b8ad089931ab463944bd8746428a122c67d0ce619e433f82451a76490c2e6448b8d123162185c68f0615120e105841882a707940a9445f872a3fca112c0e300fd080623e820083df07bc112442d806210b222dc47f1191045e218886481ff1a5c08b401181fe004222ad2752515113e01d9244889b1a5c83544278d3e109a0c7c43b031d111e23e845e886f187c22e442d803a2e82213c6890e7910960778f5a82a307ac0a8441b896217f430f8f4a8833464c4e8929c882f1a144574405873631821edc5891d96172c17b83c887af34f435143c9892a18a21d7c12120b10e1e569920886cf05340a592d086cb1a1477e43638e46402a1b0c5ff1d4d0d5e1ab8e490c22393a1abc6090c1a3912060ce4d1caa181c72940458e9a4e1402280c08617161430885c285f7490c16d42f18a0e12d428442e98bfe099c80d82fb1e390b9e1b9836d02810b4607d8228859b017c947814285632c9429a8b2285531bc43ba429d95ee0dd45aa429784a21f5c94f92b90b390a4e740929c834701b40d14285862e1b44029427d8bca178c6be42779b6614d46f9420f83ca083a123c12902622a4a06dc6cb01b5090e34987730e16091a11dc05f1d9a1012119cba707e62ea2115c13b026e188a110c285044204ac09989fe844329040948bcc843f182482541fd83fa11e4782421383ba015c0ed420394de478a0d9c2a72011044e0898eb2835f17dc3c0838a8017002c38981af0bce178471a41af8e2638fc2ca87132199068e22384870dd5063e0c781a2834f17fc48c418796be114a0bacbdf1f9e2d7c402901282c31b442ff83210ca905761cb916706a9056e2c48dea82370e6c0ed41178b1e172a080c5351b31) (ReplayFast.packedGroup 6 0x47e204dc00301350c7e0018b5e862f000c94a428b8006186a0bac00302e909e6001855a84bf000c8f3425b8006459a121c003068108de001825e846b000c402421b8006086a114c003163907f6001855283af000c40741d580060c5a0e5c00324e5035600180d4829b000c25b4037800600da0a5caa10a72350a062c537018904fe05d8d5a827314d46a7412f9aaa046629a8d4681b70cc47d284d90ee103462ff80da819f326429a8c9a818b14d454f40bb8a6a3532059cd5d179e35b2048c5311a9101ce1f98cf080df000c09d9182804b1b3c7a0401985163eaa00ac585164d000e00180190272009400a837702850056001806f072a005418c80c50032400c001806f043a3f0a038c5e3123d01be001836f0e3d01961ec87b0804f15546d0401580060dbc4708003019e14bc29b895f10de1b4c10e83b700a5004e09892a6801305a40b28e5a800f181c31d4003800604e428240038e763f0c27a8707001216ac00a8813253e001c0018165063e024446040098006001c0b285ab002600248bc89108027009c29a8012804f16ac26287070e763f0c27a80151026185c001800702ca136c1f38169027201bc012801902863dc4836856f0879004e1b688da801323841b688ba800f1c1c2d5873b1f8613d400a881b0e56204c94f800711c20db445d8009025a05cc01f834e8013002437687070b561cec7e184f5002a20743a08007000602cc470836d11760efc409929f046a09e497b86f70eaa1b9c3a893350e9a0f0c41b89830296053434688110ee6206438a85670272004c0378065230e16b4265840f0b0e427c27293af26720cc487583ab01d611ec42389af0959001e00180b3029616ac34687070dda1cec7e184f5002a20743a0881b0e56204c30b88110012004c03284c500e6059c098812f0176001c09f823704f21d3403881190b5a103c06880cf00de009c1c282bd218904661b6883280e309e43a6833b00e201bc9d785bb0b6616f408c413f8e0e1cec7e184f50dda16ac4c280148233450c12140d18b0e4eba05dc6ed002616ac00487070e763f0c27a80151022204c30b881b0e5620743a080b300e604c42d586ed1162106446640738d1a01cc0b940b38e0e16ac39d8fc309ea0054409929f12e60c7c46081310123152c48b4073898a08dc26d827907860104014d2f70dee461a00ac6a524921a2c4cb4009800616ac34f813900261bb4062807300de00244af82290416475484d816722be00a48ec801523a601041ec8f8103f9005609c80c5045201cc037909b23aa16ac34f8013004a47ec8ee85070f660d1c26e91cf007e045c49081fd0df2176400a86d704b500a609c80c5045201cc037909b23aa257c2d5873b0e0e004c21a91dd23a601041ec80290df21b6476f85d90a620fe2014c139018a08a4039873b086a474c8ee806f21363d4400980b301a2113c52f912723a2075c32484c08013000c2d5873b0e0e04e403984f500124ce42b784b5005205a48ea83b523b500a6039806f216a42f485d84e3132e17744cd4009800602ec39d84f50ace16ac38380130dda01cc037800903ee05940fc8169216a00a429e84e3192e265c4b9899b06c60752014c06f00e6000c0048169027200940b290650032050c77790b91f0a1bb410380bb0ace02cc0688029217615c435f809108ba42da048c07300de42d4009809109521edc9bc845b0a520db447041098bba1cca048c0c500e601bc014801908ca11a48598d2920a5002600180bb027e04e40098073004a00241da842502ce04248ec915f01ca1ecc8e7803f10a61bdc97389bb23ae478c0a6809123ed04262b381bb01a201cc0148573241a45cc0e581d3239244dc0f581090076113c07686f708d2029c08c920a884b01cc037909b0ae642ea1dac00301761cec27a85670b561c1c00981f309c6265c4b9868b0d4a204c30b81d50262230418fc36d11c90756294854f0f924d8c4108413098e136a004c1bb01a201cc0378029240a42d48ea81670ae645c490381cb03a607cc8e391350212113c00486f72406029c08ccced0a1e06aa05dc07300de02ec08c847908f642d490381690ae6475208cc07300de42e49028169090a47642b9920c817704e403993390ade02ec0b491d5090a476a05dc07300de42ec24290b480071bb403980710006469408c820b12be02ec2428479235215bc8d340bb80e601c4037800320ea004c3768119040e04e4012873b0416257c0b591490f66468401f807d0e021b9c2d580bb03aa469c25685dd235507560398071096a46ac2ee8728823316ac37680bb0d161a9440e874110361cac039807100de000c83a91a5027e06ec09c8013018a019400c919702da08a499c8573007a159c8d391a910a6039423c86f70df21c049c286e7095a1294050911b011a10948c640bb80e601c4037800320ea469438381390026031405d81d5232e206c11493390e56159c8d3816d130611e401e870a81771c1c039807100de000c83a8139004a00640b591490286001e1b688ee80071bb42d5873b0e0e000c08c80070416257c27a89971306492434684c510221dcc3ab848509cd001e08c80bb000e000c00981d510361cac0b6803d112601f20eac7070b561cec09c80c500e2009400c9249132e23bc27a836d130608a40a188c50262451a08cc007000616ac09c8013018a))) (q (ReplayFast.packedGroup 6 0xd242ec8965096226046e68a4100f232ea258c5d90c3614d451c445f825217641b78d150a6a340a21bc5370a6a2ab2044c089157d046621b845f0bc235542f0811888bf04a421b8def0a6a36ba21bc5e7025217646ab83b58a6a35221d9c3b31b460ecc09485d906690ece6c181290bb20d021a4cbbd0a6a2f321a0c52f25050cd66d285351bc90cce00e9306865f04c45f4421384264c1c91741d58da2181430f86212082075406a839f08bd09f625884b901a9086e25980d483ff01bc0f04019876a006401b412986de0a242e7827d043604b409481ff05121134197853b0a5233c42f38d12865f187c22e89ce84fb39f4096821b025207fc144844d0c0a09f482083a30dd214d437085e7193509f621b89cf1b41091e1b9926684370dcc93381ff825a1a641448f291ece39f42768591036a19d4310812d004603541fc808309720a8c21e819f068104a609481f986e605c634f8508825304a41b68171034f29cc53a4171825a0dbc13e836d025212d42c5816d076605c20b6cf8b17a904a6094812d06de09f409984ff02da069c34481f91a262c645118251048e3b820fcc53715322a540fc89da834f347429b8a9c82db04a4096836f04fa0a2427684ff096a162c367802307c214f40b6912d02e105b668e8a2b1a3e07e46994129825a0dbc13e84b50b160ecc09440b78e8202da0a4c6231bed04ce18e86b6825304a4344812d051209f427f929d10361cac0b881490266069c0b68ab6826704cc30d816d159104ce52489df026616aa0a4c12d04fa13fc144812902e24a7440d872b0d1210740a481a702da2af443e888100f22a2a0d3d2ab13b9052694e88110ee6204c30b8689025a0a242d8862f098a14dc0d381f90f2e04c444385ed110a0cbc19a83331dc2136c3f49269009a16b40a483d909d1069e29b84c5253a204c34489e513c216042d593af06923c620b8c28909da13fc25a858b0d9e008c1f0821b0a7a1bd43028575004a419c9348ad5034d04a6096828909da09f427f84b50b16008c09484f101060352094c41d0c5e04a46e98537159504a6924881b0e561a3426885bd148e2b1c0ff81291d0a05cc0b88ee08b7b27ac2d544f1825a09f401184b50b160a24276821b0d3213fc84c91b106da1b6427886b70ef64af415186bd0fde016490444f180460a241fc84ed8c3e173a0b6c12912ba07fc0b6832f0b7909f61b9912484ef14bc717412d8d3e04b413b85e709da13e42f184f504fa28cc6ad86890d3e186c1b684f089db0db413b85e30dda09dc2f1837309da1c1e6f485311b1113b613b85e30e0e1a2427647078bc6186c2978a508cbf14d4946417184aa094491b412d86de05c413b85e30bce04b46b084ff0bc6292c1b68bd71c2e373c30dc1310b571a9477092a51026166432f8f60825b16ac096827706da178c2cbcbd1099714d45e0412d825a09da03cc079083104b62f1812d145234640fcc4c502621a3492488130c2e186a096c5e30e0e04b465f84191c1104b62f187071316261c5218e09197e01e60fc9249103a1d04408924b10264a7c34692a727263c8c5c98597025a048c127854d00f2132c2d74707a492204c30b929f10221a342f184c50b2e186c0988a208c371c1c77045ab82e213fc13b85e70b55165e9c98597139105c613b85d90bc605c430d8e2e8a170bb406a41718d3e05c41b9850a8e0f166426d417186e60dbc0b846ed9ffe2f820b8c2770bc60db43768a431bd2373c5e88d192492204c40e8cbf253e1d049c9929b04960e7c0b846ed8dda14bc5f046ed8a5e384466c8a510d1a004a13bc27706da2f946f9837314aa3904344801319c11b7627a800a84ef1a7c0d882770bd213e436e827d14621a241b68bab2522004c64e46dd84ee13d40d846d98cf6407a273c53715550cae9c9832b172509de27382770bba38e41b785dd1a5a1ab43e744e789ce09da30ec535146d139e1b784e71a26139c30e86ad197118766fb84e78c3a0dbc27385b38a6a3402273c36d05121a6431186ad253a20743a0881b0e5620443b988130c2e1a242f4891d171e331c0988797098a16cc9498ee109b60cbc1cf83a5009a0da40a484e702de15348fb46ad874616ca311c5351b6d18761b7861c88af155c28e8d0f08ae3c5230ec5e90362187467a84ff144d187630e8a590b660e8c50e461d8bd206c434f84ff04fa16cc1d18c9c8363360c6d1411f8362047a30dc69f0a624a320b8d24910361cac34690990512008c1058e8505fa0a8c03a808102e2090c2dec14924d116ee1d190408b674a7440e8741208218cc1de44cf9bf2133a2d5c5e31a9a14d4948411382263f222c3cd590a6a352a2adc43f139d154e15285ff07363cb22a7c5351459081e0f48489040e14a4830451b854e087a0a5c6d3043a014a09cc1391ab90316062814a8a0b309429a8c2684fb35bc13e8d7a89cb0a9c82544d3854e17ea263c4c70a7214cc6a244c7954614c454f431b861e0c6c06a420d82d20794020820c8983146468744b7a55e48ba24fcd4d0a62359a048c0911ac9118e8e18ffc85170c9414540038006187222dc0030d59109600184d284c7000c131440f8006146a1fcc00308c5061e001818682bb000c0ae41138006044a1f0c00316b10ed600186228757000c60b422b800608aa142c00305090d8e001931e8683000c1f0433b8006) (q (ReplayFast.packedGroup 6 0x1abc0ad85890d0a14441418112816f02dc139418b884a312205bc0c509fe02da0c3c18b18d102de19f80b7030e15d2241c55505090f364e58b5313710cfe05b8482830f02dc0c381f884e702dc0fc4187816e061c03c90f5189202dc25c80b700f20f345c341878a5a008c062833d04e609ac1cc8355026e061c1f38121067e13d4062433f80f202dc87a86a51026185c2f08c48867b19f419e833f046a40f22f0c4db0a6a13146c8426d886a343a0adc26d02b514b605b81c289d31cfc27485390a5a35fa2dec07918de176463b45178a2e3e4c56045178a6e14e46c344e98e7e145a0e1c1c309d116a63048e388aeb01e462485e3188504b6047812c89f71b0415144379b2e375a149ccb9043714d46544089886e02220d4c68b09f502de05b85750bfa06a40628023052612d427f86cf004a1dec49b8ec705fa125427a8d0f043605d2149c0b70aea17f4062802302ea05160198292816f06a42d485750b56031425a85bd035205140d48079253a410440e8605016e32422decd0f064e14f4896814a8b5701e40ea414580f213242ec81448b5301e463985d918f1162e5e48bb8835301e40d483e1989a14d461d41a9818a15d40d484b50b16008c1f0864f052a173a2d2c59307462fec29a8bfc8b27305429a8c1287c31b3c302861f0dea14f41f041d59eda408a0d4c07903aa03140118dad0352410430285cf050e09f414a864e835336b47b681a918310a16266911d1fad086634f838283ab15d406280231b5a075419380230b9e193c143827c818f031c0648219076e0a1228ac5150a6e16a2265cf330a6e14d4548435b86b6132a2bac0790a27144c29dcc290a722a0a289c5370a6a2a02288c6971d9513ee3468c52825b17fc18e8551136e099c09682e4818b01e428285e1018a01e4278cc4509db14d4619418b8a6230da062c0790316309c062818b0bd201e462444e98cb62b0a1e9c6eb0fb20d441e944d1828200120c5c4d100f2062a268c0c50bd2120e03c84258a6a30da0e1c5370a6a2ac2062c0c5011e031480d826b084a070c03c8482899731042998a8289072e0460a8bfd15ea046462641c3818a070c06284830d9e1a7c10a807906b5120e34f80c5042a10941ce80790762406c74885fd0996187c24144cb8c9a0a3c2e74483a4ae105a212c0c51d221b4403c84cb064e102490f8fb5203617f47e78e9100c21a7c0118215084a120a265c6d1018a3a4434f82150bfa0c9c204921f251e2dec967873e89073a4494792ce86b714dc5424335866a310a062c0c500f20d066218079066b14d461842078992306c50888eb11d2310c60284df090610641039040818b01e42f38504817704c4772405d87360d9202cc05900ba0782048c35b054501e61b68079012217741a08bef06de2e7c3568b90812301e406284d106da01e406284ca80f301e405d85dd012203141a083351bfe144c2ee86ad06de34521dac2a7072227f42fc4335884e004c29a8caa80f30cd405d85e90bba01e47b58a411aae361429884ff1bc90cd605d85dd06820ed419a853509fe28e224fc5351b1d0cd605d834106690ed62ee85e9076902ee05d80c5068238247008ce920820dbc68c83a3197d02ee05d8091018a385c1e6440f8a6a37221e6c0131d750d067b58078817703141a0840f017637ec52185e109fe356a05dc3cd018a02ec29a84ff147502ee2f080c501750f3606285351b750d060628079011e0dcc53289f306de288408c8a28812301e41e683410122127c27a85e90bba35d45d6836b19ee1ab464f44d186da2f4224fc079018a0d0404883cd093e178427a836d175d127e1b68bea812302442f485dd068201e41e6849f09ea355a24fc079079a14d427a8d48883718047534091868201e404880c5079a127c2f0868b0d4a204c40887f3249613447048e011e861b0c21f85110835134629a84f51a9912e629a8a3a893f37ec7258a5b02621a249538ce48837273c6ee434180f20f3420783358bba0d0419a440f818a07e6383852f1b51024627d84f9018a01e41e681f90bba17a404841f983f2178424f43cd8d360a2476543b38a7a2cfa13bc52914ed091e300840e83f309dc6fd40c580f217f412380c50ef60ca425a8025004605d43678e3d03f213d427f836f05fa086e21380330d9e24dc24a821b0afa10b40fb83599d0a0ab210dc2230af907e6194841b01a905661e6857c818b01e42fe82470d9e056471e925d0d3e08547b58b7b0c5a124c062415980f2091c2fe821b04da1b3c25c864d03f212cc1b7868500461a6c1d98159063e3f04788913d06b20f4a25cc4b300460fe210dc079048e3dac36785fd08b2098402a821b0812193415184b30b49086e03c85fd0a7e091c34f82151ed62dec367821b24ba24dc75c80c5892a1474062421b862a0ca4123802304350316062873f0bc237621d9c5fd16f615bc5f8424780f2091c2fe802302ea00cc55d8293885a3602096cacf153603c46f141118b260442094c6cf063a09fc2ff839b0d5619549be914082334a7440e874110262dc41d1829310122e4a03cc11900f2052409683b302660dbc09484b91bde37c430886e1208112e6094929d10261fcc29a8daf167636c430885850bee0a9c65444b189ce117e7b28abc80f30db409485d902320ecc27f84f508be109c03c8dff14ba186c5f740798bb2) (ReplayFast.packedGroup 6 0x1b3c343827f063a17fc35583b11e2d05c6577826f181d05be81c8c7882bb182481c8a6d1da247f431c415b82b614d42978da6823f156c42640f78b8e03dc52140ed9632346468a81b31911036615385c8819714bc67f40bf974a1a7c284851302e205742c98219005a02fc05b81a90d4220643788535186e2bcc0038c32817f08640b8815d0b2602dc016841d017e06a435088190de21c544098347023e1314297853511ba30dc7578c311866172438493af1f4a0fac1fa80d9047203b426c8a0d103a1d0440d872b2526032c0b7411f83521a8440c86f10e2a204c08f8c5082e305742978535185e12d4126415d8b260864016853b188a161405b81a90d42206437888130fe60574624800715ea02fc6218c290d963e920aec1a9073202dc35088130fe630a40ae8af50a56075461f86cf0d56105c6218fa508d6134c5fe415d826614c462041578a6a30aa09dc609189904de29a8a0c823f1fcc70685811f4a14d41fa8d911b1e001c2e486071d1a08bc2e091e304ae1b7c3d140ff8a6a27e205fc8a3017e098a06cc5850c2610442e040d78d9e189a064c0eb0ca1016e064805a806700cc21640cb80d20d9a061c03b05a902c62a882e8813b039c44c400d83d2003204ac0e70e1901be21890e680bf12443ad405b819a0c5a00ac693002900de1f485830b3500b61bc802c805f0b94171830f057900b61bb802d018613d41b680b7023e144a016c05b06da122c02f80c304ca0e5c05b869f0a0e1a8409988130fe6144c04e8355027600dc04a802d005e024c04c80cd02ae1484711825e806f016c1b681330a2602740658265072e0d5409b813b011e01bc058803705660a9405b85910b9e19c43028625079214746d092510992412c5b140b1806a490c2e7406f84ca0e5c099836d0a2602741aa822b019602dc124806f0ba2173c338860507ca37e418792c51cda0a8c05886b5031e15f429e857707c1032e14380d90532053421e409d872e1a1c122835111ee06d41a8867d0cfe099414382951cda02b40ae83e51bf2027202fc05b01861a7c02f81330a0d017e02d80c3011e09941cb80cb06aa017c20383dd07be048405b836d09161a7c35188130c2e0f9c28384350872035c2e782a30c0a0bf418783d70792178428e8fa081af09941cb835506da144c05b8d3b052a4b1473686b505b207442be85230a7a368415684df0aee302c3048c0881970db404e8ce70c0a19f4339867f016e06d480280d7092a14746d082ad0aee49445ff83a30a8e3002062c3f107de28d2061c05b011e0e5c13280c307fe0db434f86870a26142434b80cb06aa04ec09b823702ae08ac0628591006d032e13283970d0e19f4122835111ee031412d80ad00c60a8473640c5889a03fc14384ce818717fc18e84fb009e0b9202dc37906ee05c4135836d0d3e162481e80c30a26142479886bd0d5e406c343869707a602548e1805b07be0f6c279405b9b2a2df4200835500b619fc0ff86f324cd030e0b8826b20360db405b83e10a26031404a80970126026406180cb02ae1484196853d00561aa479e40c58b1240f41fd826b1e621af419e8355018a01ba0c3c6b102ad05c61b6837906ee05c40c382070d3e0bc4126c48b0d9e02dc350881d0e820f842d292510c0a3cf4327853d05fa15f40fb83c10b25081e26e84f50a0a02dc1f08689040e205440987d7049a30a44b18c34849b02dc29a83ef1d42311a0c3c69f06b6141c05b811f8d2e36046d684cd050a047c29e809d0c0a15da0b8c37906da05c40c38377016e43d435088130fe60f3440e87411022492c6248c6f18f623e46108aff18ae302c64184a71c1a094c791824d172610641fa83eb067215340f482ff25a1094e2c08fa509ae19820c3c1710d2e061c62485370a522a1c2418c6282e30db40b842378d56396426683aa82e30de40b8823709f2094c282837709ba02dc1398815102620743eb8741040e0cfc60482cb15f90cfe751833f15e909ce05b8c73189a31fc1f884a6846f0de4139411f8d560e6471686870d02163c115835508c6047c11b427384a6499a0b8c17104a70db41bb851307321a1c05b869f04a6021418884ff0daa180a129c41d016e09cc12986a915fa29b45814253816e122c350881d0e82094c63f8c090597307c164c3011725094e24586a110261fcc19f825318462fe428d8c1a84a7122c350881d0e82206c39588190de2204c3a583010596491c31d903908fa285460788ff18e631641648fa5094a0ef49498253049a13641f581e705be0d9c0b74341874629b219fcc15204e3132139c51309ea1a7c36a827307321a1c355860284e7316c7de426f8c1218ea102c0b71f490696102843c818b0a0c062824882270874321810f245d03160d285ce816f03142d584ff016e177403c84f100f203142d5811309ea09bc29a8b7f141a30ac098917917f509be05b8273018a16ac03c811309ea023c61e8c47170230a457a92490a56204c4088c3f16e21fcc92583e10c123b4429e83b517f9044e03c80b70bba13c40118079018a02dc139826f0b1209ac19e8113207a3cc41bb851307ce0fec35e8355024201bc141824909160f8415286a51026206430b87f30de20cfc29a84db098a30aa19fcc4718522bd460a860916d60c0490c427380f202dc2f1834082b740ac6f34113867a09ac79886bd06aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3b630485ea81bb247c065cb430a6a2d4205ec3f307de357a04ac3b5042502261cd8174800f062c7b58007019602241cd837b0d3e02f436a8094817b001c04480bd019605e40a2826281970dec00380dd203202dc06540dd800e0dec05b80dd019703b4297853503f2056c6d680cb0682329a06ec007017a0ff404491391c2619f43378d810d0a00cc06e8366817b1a7c00383c90a1902560ba8d80805f3684080882b1b39001e0038c6d0112001c1cd8601023e00bc0e2828707fa02f487b926107560c7c0198fdb086a10e42b884fb092e0c6a003c37b023e02dc35388190de20a1c07685350a52001c0848453012a2cdc1568da102323e6a084c33f1d7d025633d80ed0a6a1a9c408924b10321bc440987f3243604b40cd8caf07662f042758d06800f02dc08f837b01da022435388130fe600bc1fe81090066001c35e853f0cf6061c18f40078112047c1bd80b70d4e204c3f980ed050e062c0848033005e02f400390f70b4610e404a41098a5214d459b827702023e740d98ca4812b0ff41fd8243046a0a0412482b90545001e05b828706f602242b3811f0276109c05e80070af60eaa003c0ed0a6a1a9c408924b10321bc440987f316e207140dd8349067e001c084860d1c3a287c1eb91eb012a06cc68240bd89fe00be34f802f07921422017c11f01120dec14380b70276180422c8601005e118494784f923f64abc08d857b06b60172017c39b0c0200cc72c89cf02ea13e42bd81c3017a163418f80ad005d070e1668c5f03c104ee07685350a5204ec6ce82ad1b423e741a08ca4827714d47e686a71022492c40c86f110261fcc26684f9025a32bc1e08bc0825b001c19f81090276287c682411f81120dec34f85fd042a44e480c8365096a1b3c1fd83fd0b1a0bf43258937092a090464b911d09ea07dc213835882132cf46558bbd0232340a044c12d06f6047c21380b702121a8c408924b0a2a132c0e18089143e0cb2096c11f016e0dec08484270d46204492584cb0a2a070c04485350a6e287c544411f823e0426096837b050e02dc1e4839d0282132c28b81c30112181c0848301038a15848c5411f9576145c0e18089023e13a21cecabb0bfa1a14143837b09d20e741b6401b80360fe21e4c37303150d266ce83b31d7e00cc823819b06920f04700839116990f0629a801314750d265df834915d2161466e886c876b4abc1998112842708741ca82128767103c70443ab8d0a14fc33a86be873311840214113843a044c25b437b86de062e0ea8513002a0e54369821d06f602dc0c583e110b22e9205ac31901690dee289837b072a00521cbc85917650dee2fe8685170a19d489c4379850e069a1a8c4991655001e5a18d0b1b7e001c6e2433f990e2c24a35863a81db1a9c408924b10321bc440987f301da0cfc1a8436d8d9e1c6a04fc09f169d0d9e18f845a86cb17f43bd430f8a624882143c36d061d06de0db82a281670a1c059435b8e3a010a080cdd90a5204021aac60d0c750d4670480350b7632fa076c0ed1a2d0cfe01a863b16162d2450f8b50867b31bc2ee8c6a8197032c67d432d951614e465143178a6a32da187c37b062e30e41bd830e862f0ddc00a40b9891202e206bcec701ad0c3e29a8c4a85e337f429a8dbc85d337d429a8db484af364c29a8dd0848b095c122906e85c70b8c86a842924490b8e217842121ad06de02a81b71eea021a16cc9ef0a6a27c216ac57f0b821f542ce41bd9c0606f4660403585aa33a469a4021804200d404c845b24dd0b567048c671c090ace70386091c150a1e14382b31be90b2e9388e06857b313460a83a317f90ace1f683f11b690a1e1f783f11b150a162eb8a62833b03040ce42738c0e16a2137cdc71c0d09ae51e8535148909961f783f11665097e5b285e516ed096e0a5838923664bfa12bc4ef02d605a48a8424da3ca43940b491b4848b3ebc84242378a9e28ba115c22b216a16d485f422b8b6e0f42103c8a5097d06f61538b4e81a7034c1db41758d560d920b7cf7d0d4504ee7a183b30d8500b625e81bd0a9500565d281d5005a13e4289823703aa00b405b869f0b2608e40198015040e04ec29a8c3715e60c0481c83e0827702dc01681d5046e164c11c8033002a30f46248af50d1a0c0409d83d6802b08e435586850c020e6c13f8e3b09160f8435188190e2a1bc40b78535185630dc0ba808f184a0054619416f985231240b7822a846f0cd401681d509f208da11cd0a51f6908de0ea802d016e08dc29a8c2b0d1a4b3427f8c24846f30a461e868d1f4a0fbc115c4ff184d0866125859e80e70fbc039420789fe08520ffc535167106d62988ca283532eec5e541718a6a2b920b7c60912c103668e68d110a6a33fa05fc137141d00b65d28513016e086401680bf035242b4409881910221fcc378924b01b206d40b881ff03660c040b741ff96061aa453641b5836a302a06ccaf11842307406c8bf8835302fc10c802d035106d663b8c83074638620d4c0b7057e42b440c86f11022492c0d481b50a6a30dc5fd8c33143e30ea0dacc49188a2ff450f8c4c8353234c46a8c2102ba308a05fc1d5017e1a7c0d484f5042906a605f821903aa06a401680b7036a14d429481ff0fea1f147558c3283ff2bcc6188bfb185a0a9c2ad85fa836b2bd46228c4317fa1a9c15388130fe6412c3088c4c8353) (q (ReplayFast.packedGroup 6 0x374580427b977e02dc73c4277850e2f3211bc28704ed031650b85351431009616c85ff0d9a0dfc1ba831d01a219542ca83ff046e0314341827b0762489c1718ff900490a3e05b88150c120be440c853324a215dc29c86f1051e18e2131ce8904c5037e06f8d2e842b178c31c41eb83d648ca0bbc04702ed05862828161025d00a601f80291eb905861ba813900f2085409f8347063e0dbc15c8fef000e181412582a902c2448c40c86f105f50aa667c8b3105aa0aa431d42b980f2085409f834905710d9603c86a68693204c40c929f0de209b417dc0791942321458383010c7609e43028fef193d0bb61879122842b0dd410a801b098d0a3e075847b0691058603c8814816305844bc848f016109e630685dd1fcd09867498223a04a108c80b41d580f2070c0ea822305e1090e4fa8aeb02622d3a111c1310509075603c9286839f1f0426d41cb825602e4422411f850e0e0a07dc2431601035e00d8026804b191425d84b5036a021c707801f05f5006e07d8365096a009480d8589003619c414785d08037035c00d80fb096a0d94367857d0aae1ac41fc40fb803617f45bd82790a3a155c35886cf07f215bc20440258036035c2fe86cf0afa155c49b401b80360dd411c401b80360854274401b80361b3c06b84b50af9006e2fe86cf003600941b2849505da18b480d8589051e252407d80cd0ac9006e36785fd0ade192c24a86550536006c13040fb9baa510c0e540d78d9e17f42bc8655053617f434286cf01ae44e428085790ae619d432a811f01f6088c06b91390cea3fac2b981d50cf6073c28f823883ab0dd406bc0d7042e001c1ab40d78bfa1b3c06b83cf075603ec11181cf227219ec2b9851f000e358a06bc0d70bfa1a1436783c707960db41cc841681af406c1b285fd042a035c111417b82f60752121c24318e10e1e09584d086f7013c13b43678d0a106a102c205177d0d8e27e802681ff03fc4fd416f8d1605bc2e141c397c6070a1acc0e319a600fc3e64345874607fa0e0c7eb089d0276220809d0ec106d60e0827f0e4905de23c8471083e028a028c10d00a205dc0da4285850a2b1452b42858bb20a120eac10d23f5028e06f8345014506d6143814283633be477b86be804f075401380790361009e143858b004e06c61ba8daa804f009c34f837b036a247c40981b1253e09b62b58006835f0a9c06cc609071606bc3988657105e31d2013c0d9004e0dfc6d5836f01ba0d8a06cc359004e0d9c1bd881301b236ac55d839b036a36b41d1855f03ee05e4136437b8d4e36aa1b3c5ab1b550d8e18f81b086b701e479e4317905207dc0bc40638102018a0dac1b5062e329a1acc37503a90d2603d87b4867f0a1c5df433d891a03520e1c1c317cd0cb634f807901ba0e0a007cc81001e31ba04dc09b092a15f2190c2a70e1e152a18fc267000d0c6e03c8f1e862318f423385f4861f092c00342f9816e40e216acbb32726328215cc6a3102a1a2c6ba427984f202642fe86cf0812192c140c49307f109e62fe8f15243e3f7a13bc1e103ba043c44a427581ba0052136c2870b1506d629781b4847b08f4143827484d307dc8c9424384a2090a021c3b10085098e128887684930944198826884870a1c5c4424181d61ea496042359ade02f46a84221891e18aa106c4950ba9081e018801d04e907fe03c925081ef03dc11f860d044107e61f88bb483872fd42eb8bec8367094416a41a78e46136a0d1cdcb07e6382a0c5c3f107de33ea0bcd29f16e200ba06ec287001f02dc0074095821a411a017c54b075e428a007c00f03a9009e18781ff1689003e04a837d001e02e418c814b073e08741ca80270a7a3cf41db816d05f20bd406e85cf005d037629e8f3d00661554823848b03361a844098b712146303a013c09506fa009c20e80b9072a087418c814b01a621c436983b90376343c136843b062203740bc818785460bd40a6417985ae482206ecf6f202e3a4c1068f26804f02e404a831902960df401340d3889610cc0ed40c78d2e13cc33d8f0c804f003c1cf80b90d3e031c29e8f3d004e142204ac095017205e406940958172003c34f81870a7a0374192831304261464080809481bb02e40a58cc501b9061e4388d0f018e052c1be83250626142404a836304f105e61928313012a084c0bac8710202053426040d38172052c1cf839506fa087406e8f3d0a7a343c21d83b705ea0e1c15140c781a6081c687400f801e25e41f0860501720e542ff8321102a20643888ba4801f003c06381d48213247c58540c781720c9c84e91b30295003e0ea80b9064e21c40a5800f018e034c06a82f905ea173c8078108801f02e4193814b073e21c41be869f1e7a142429e8d0f018e034c04a89cf08ba003c766864281bb03740b6415b8662094a0acc331181504ee10c80da825b167c0d3402d9026207494f8b710e8200b206dc13b01730a1c28a80b90a2601e409681a70996145c40a881d0e82204c5b8929f0d12056454480db1549056629b802d194502e614381a70a2604b403c84cb123e14e429a85170a2a2a2c43e88810d120e8c2af8f3d24a21bbc0f486090171051603c833c8277001c2584109821226c2096c36f0a25047e3698158823710840d1411981d2231a084c7d702320a5c0844119978a2fbc2b18bb282132dbc598856316850406438845701a9) (ReplayFast.packedGroup 6 0xd4a08ec13b079e0b4414a86670cc61744341813d05e20a542b382a10536107408e857904e60a3c1018e6f0b723a0a101c0e5022e1bdc38092f70dce080a139cfb10b724072101c20308ea11f41fc92631eba3eea101c4ad095218bc29a8454823b107411a8e93047600fc31783f9062a09f423a903b01ca047209ec13b052a1a0c1e7811f083a01e47db9339027a40ea0e3c6830a0d05ee35d86b30d721a1c7498f6f02d605a40d8817b1e4d05860b186bb0d661ae47498f6f1d920c8c0c881c7036104ee27f802681f705a41508e9280230a5400886670cc61742008c01102c2080c09d86850d060c641b780fb046908ee34181c501824122101c02700221a1434186dd09f213d4150813b0d0609ac74980cf0d761acc35c8203036205ac7b79339257d080e34286830d0e08ec059901682c31a1434182d9001504f611a82a11eba3a4c97b803f0dee214a09dc011016e0714824803505fa04ec09e85351b7104f6342813d04e638d209ec035016e09d41b288130fae4b0c6df82f91b7504ee05b8685027618443038e4104ea0d9440987d72586372209dc5351b8218346e240118542004202dc4f5019d004614a868302760c9c0b0813d05e20ac43f082031f6e3a4c01f8e93063a19a41fc847500b6410c8128bf10b7e0d748249007002207d495f82df2075080e19382950d06058409e82f105620b8c737803f063a13747d4834d085200447d880e504060a047d642e3864e04ec14a868302c204f417882b10fc20c742dc85b705c60d741fc805b1d0600fc8148ffb204200440fa841120390b8e341816105e216dc2dc829502760c9c194813d0fc2198c33583692052075c2e942b1846a0a6c147cf770b723e220b0c13b064e0584341823500f2047a11ac29b1f290586193813b052a1a0c3f080791f6e01ac74984dd02c219148248f5d0eaa390c3d282350a1a15bc2bc90431ede12240f480e107b508d620e88072049058616c813fa57e033a09ec31d0d0a1a0c3438023027a227c7ca413b89f2009a09cc39b02f104be18087ba819f033c1ba8504819f04e414380b702c204bc13a836510261f5c0678bbf03f23a82067c13902c204bc11a813b016e167c48f82b10d12092c097827506ca206437888130fe61f5c05b85871d42033c6a190d308d604fc2a985fa819f0d94344881104a60cc4067413b816e04ea11ac12f04ea0d9440987d7016e35dc11a8ea082c304e4013828f0b2a0582147c01b027e0a1c4598bbf05c629c41478bb285c70a1c5df801b027e02dc17186d3072a08741cb42e3850e0c7c5708bbf003604fc5cb830105f22eca13cc55f03ee00ba115c04f17e60782017c3a3005d0176369808900ba052c4348232831738ec87b405380a6102c145415da7262fea0a3c22b0691022e24f8dcc80e709e468a82e3011e00de0138d1319f630542118d1b06ca206437888130fe601e40c58d19006e34343468d1721a6347201bcd13050e062c68c8cfb182a108c68d83651022492c40c86f110261d3c5b8929f0fae01e417182bf12562e6c7d984f9028e273c27a8d1d1912288c0cd843f19e201cc891854b024605745ab84a3006e022c239413588f607d409a42e3982a0dd42238d130316346458c8d1b00e20b8a223cc150846346c1b28813253e32241438447000d09e660a827906ea346a152c2a51e1110b6075847b07a504d609a83a884f309e4689830f182a0d94409929f050e2e6c9c98c8884f3347460a818b1a3205bc68d842d06c633c20b7c60d0bae15fc1b2816f14d209e47bc81ff10323d7438a86f11c8626bc7f1847901d60ff2216c57f03163464306842c888f15ac5cd442d8ea633ea0c5c2870846346c013801b1a262e6c0c58015016e0d94409829702662c620c5ccf10846346c013801b1a26179c68e8d1703164952211c375182904d609a83d287db32e4084c10917190bee1f68704851f0bec147409d85f60272120c2fb04810fde17d83f682bb0bec0ae411b85f6046a006c2fb001901ee17d807a88370bec9c3441985f6418220bc2fb12190b7e17d82de82330bec08c441185f621aa207c2fb25a1102617d91f6880f0bec7a7440185f6111a1fec2fb12fd0fee17d87fa87df0bec30743ed85f616b21f4c2fb27c90f9617d899887bf0bec3a243db85f64dc21e9c2fb0f79005e17d801687a30bec2d743cd85f64a8a1ccc2fb258108ce300839883f308cc1f781f8879715bc01341a7898a069a1e4cbdb00362f621e0c01b086d0ed61438bd8815b2f745ae891f1c41018e056806287670dbc06e43ab850e3b4a1cec501004d0e2e1c5848908f648f21c5d23908fa4902162c38b058a0b1c7df438b9ef60b0c7bf43838d661aec1ea87e086a7411c0a041558f660d4c3fc4115822a3f840aa4349a17a43bc2df90fa86672b6456b860915b50c5e63a83170d890bee17d833310260d9446e853511c50cce1438b710666244c43088bc86672dc429a88b510c2242a17dc333004e0a1c280885705f60dd447142fb85f614d442742fb82620bec29a890a8667263c29a896e85f72dcc43042e3850e2e6a16ac5e305a90b6e7788ee30c6a3bea16cc4f5004d0abe2a58aee85572be416d41d9a3860abc155833303b10b561438596828b05142f185bc85970a1414381c302620b2c93b9286850b0a1452d8a530573178c17842a995f6))) (q (ReplayFast.packedGroup 6 0x16c435d86b92076409495f80e105220282072c03f0d0e18d42cb8685246e461c12887011be61b9c29780c88057002402680e506960a0c04f80110b621a14343903b204a3e5c95f80e108f218141f3922d151a3e5401f91870dee1be497386d7244640cc1c085491fa200ac1ac8c6504b103960088e9281c34afc21e80ce81430b947ca8381007e461c8198939281d027e00880091fe10046148809f0012004473b804d1fd210c406785b11efe045c37f86e30391027e00480111cee01347f48431019e03942d886bb0d061ae47f0843d08f20a445468f7f022e00fc37c8a8f270a1b5c7f283811d6a0b942a4816104b2029405085e30a6e027a008c5b1009a038400886330c6e40fc026901d0852033c21e80090696038c01f8a8f205a124c7fb40118b620384026801105121074004834b0d06043c0e4c5ef0bda0536343802709fe0cb2087c7490e061d94380830d044a0ee40b1811e81c70a447c740118d0a033c04b843100210386026868501c2033c04b929681c30a240268e8b0c6e16c434280e118de037401384ff0fc1038620e804d1d1618dc00486850d761a0c35c86870bde38fc3f392e7052239ac0c08ddb05ca3a0c1c092231d0d01de2eb82b8809b013403b80cf01f61a141ff8077809a008c08780090d761ae403b80e3091e0bdc0a680e105c9071e2cc8f4c830339ac2cc8e7e829b01dc2a4807701c6053417b848f0c0a0134011810f030203840b04181809a1a140c08079038e2d9c2f18b78838f1a14341904105521aa20c0c68305122c020bfc13b023d058600482c51d6a3aa41608eb0829b0bdc11040e3879601dc0268023021e002433386630d761a0c35c86690b96058407182dd088a0dcc1af8bf1029a141a071c10f009a01dc33186670b9600243428683016e152407141618d061a1400486bb0d720bbc16e80b701c709c40e38ff51f320b047ea4077821e05ea026c10f001201dc0bf841d086a013480b8e931fe240948c386f725ce038c26e8839104216c424284872086205c82440e382fe1074749810f086a01340048ff11f2a461c37b92e701c6409403b8683030215bc446850724d641244318fb705ea07f419e80f302c20b1c7644181a04a10d480b83d9083a410c2428415082616c42718f270302123c3fb4181924608320bfc1c11d2504f617a82a281331a0c04c407780ee3a4a04cc57904460604286407780ee16c400486670cc605fc0e4841d086a17448128f97202e3fc417b83d901c626fc37b86ff25ce1da420a9223090a40cc821809903fa04f47b741c982fe01dc08780090d060a8c14481c90af249ea0e4c0091fe2401c01f86bb0d661ae47b7838303ce0eec0b1819103920aea111c6830a8215e42e9850284231a0c28685090ade174a0bfc10f1f2904761598e0280ef043c0138e931f2a00fc80385791ede409403b811c82f70024151413d80123fc48038835044e05fc7e8411d83ce00247f880e3204a04f403e84090dfe121c23f8769209240cc41a880b1fa1013608e8e7f009a39aa03bce93007e00247f886850d761acc35c8f6f03ce05ec23f903307020f74764865300ee06c20bdce9300123fc4071817b0835043e14886630cce1744341810f05e20714106c34d0805043e08782910cc6199c03085d106e2002434280b7038a40948198e931fe23edc824847f01c616fc3c981dd883a0ffa087c1dd0d06043c342865f08a9080e77585b91db9043e087841d1d26405c020829100123fc407190250cce198c2e88fb710c6412410187ed1fa1080e24787f083bb199c3318dec821f043c06741d19126461a0e3c6830181038607980d480130a840e38e93038e002474180cf0d0a0ffc07041c780120706067868507fe04f603a80fb04450476020803f1f0d043e13080fb81c2127474140e1884210a473f4097885e10ac7454095819e1a1481d8093883e4ab2008c3ff2021002600480970046024c20e829505423edc7498fd103823b22004c41d0d0a1a0c343813b023a0a5414d82a1001205040e58ed91dba3b5472d803f01c201f437b92f71eb9002609d811d0542071c07d829500221a0c34380951cce074456a8e5f0012043c28391fb027a10f20e8c2a1052a0254737811d0276071c07d80110cce198c35d86b30d0607740788507027a15f40e885cd041a142a0e8c6850d061a1c74185b905e201e41968c6a827b39bc34286670cc61a0c25a82111d05025609d811d0542071c07d829b052a107400886850cce198c35d86830d0e02547a68f51027a141c0e8904703ba00c410180e51ed212d47b182118ba216e40a282f0840700fc3f68f55059e472a0e8c22d083a07447528933089d04f635d8ed503b6059c56a8f02812b04ec08e81c700221aec0b4816b012a076c56a8ece812b04ec08e81c702d203840dd829b052a107400886830d0e02547838507007e26fc2b386f90dfa4e1436d813d021e07440a18e9f003e028415f867723963c3a09ecf0b01c206ec331866b0d761a0c343904703ba3bfc01881e304220ee408f83690fda0bac78782cf056d025635d868715aa025207dc0110d761acc35c86871ede3a4c07d816b1e4e06c456a813c838f0a8434380110d761acc35c8203046a3dbc74981c7037605040e4c1c90361071e0e38567007e12844d98f2703c62b547a342038d0602dc135413d821a) (q (ReplayFast.packedGroup 6 0x54c135814f0d1a042c952404187720df401c807d0dfe1da418640398d0a1a1c01c803d00823b747d3819f0285011e34286830d0e011c02fc36f001d011e00480110546004434280471f6e017c15f81970fc2055403c926d1db9017e00880471f6e01340048001069600c40cb86870fc201e49368edd028206ec0e98ead007700ec66f844e808f00240268001069600c4001804706121d9437d8e430411011e00186830d0e000401880cf009a1a1415f8207008e017c7038c8106e61ecc9368ef10a5e06b4775405f8d0a01e40a68c6e808f1a1434382bf040e165c12586bb0d661ae4023891f1be631bc1b987b314aa04c40d840478d061a1c2cb86851c7e011c0e8803d00821682023c6850d0638fc343859718fa1f7c640872f06e649b41a7400180de025c72d805f000239fc00180111cde01ac0268e8b01d600c43438ecd028206ec0238e8f013a3a5c23e809f08ca11c47438e5724fa0d0c82281d30a1e398c081810d24b617ca04ec031009a3a2c0088e6f00d6000c0008e7f00be025c72d86870282011c74781bb019e199c3318e83034a11e40bb88171cae39ec0e9809d1ccd027e04b8e5b00be000c0088e6f009a3a2c07580310d0a47d425582bf0f7205547218f5d1cd5011e0dd847b0232399c0e98e5708e2011c05140978d0e017c2cb80011cfe000c0088e6f00d6013474580eb00620184936809f012e11ec050904103ea11bc1fd40a180c2004434286670cc61a0c30285cd0141025e34180610d0a025c050c2cb1d25027e53281311c11025e02f806124da004434286670cc61a1c2e68e930c0a1bd4048c32d1c81017e001804d00be3a2a03fc22d00d61a1c03f8bb501fe049417d407f80fe136451a407f8262048c1fb4061806201fa000c04d1d16000c000805f8c6e3a4a000c03f00be395c0268e8b0d0a025c12e800108d2067c19d8e8680031aec00486b900be00c40268e8b000603ac01f8e5700c202440088e6f06121d8c9c2876b0dce025c17091f5014a080423b80011d2e3a1c2d8880a812f1a1c342923081231a1415f82c3047a39ca02fce9300be013474583811d0e000c0088e6f01d600c431b83090eca4d8c74185b92445017e01f86850d0e0afc103805f00df013474580030d063a4c31b80b706e6320202fc04d1d16000c3438d2b1cb63a4c31b80b724d900c6342841d00624a5c02680311d1610ac7494031809a01bc0189011012e40ea02bc1d3028100fe008817a800701340048fe91cee000c2188ff0800701340048fe91cee0d2c0088f9f00ae000c090819105461a0c135868701fe0024342866704963fc414280791292122c7704003809a00247f48e7700223e7c1a580570d0a1a0c3438ee3000600fc03f81ca807f002475a803f0df24e1437d8685037615b43bc80df057e3f747f283dd0306017c1c98fed058a11ec1fe82b51fb1000e004804d1fd239dc0088f9f0696000c03fc13b019d000e0048ee300ae1a14341868703960024771803f0dfa1b6c37b80a725fa1bec03380031e263cfc7ec807f02a2041479b81cd1eb101fe00481bb0d0609ac26e868d0a0e159c1078f591d0a07341e3857314563cdc7f6854703d5000e03f81bb00123b8c0538f37249e041c07792c91fb207b403d8827082e3fb47df80031fe9015e01f86f9270a1bec37b806700121aec0b180571dc605ac0b38f591e2601fc04880ef25923f6403d8fed02be06e42b9836f1ff902460048ee30d0a1aec341868703be072a03fc0090cce1994219811511123f6423c83fd1fd9015e0b180090d0a1a1c76681410376015c75a87850ca63f7202bc1630d0e0504004904503a604347ac81691e2500fe00486850d0e03f47ee803f00fa01fc01e81631dc63b34329403f801203f47ee80318d0a0772015c011009a00247458fb11f1e0d2c0be40118022013400486850d061a1c0188fe92076070c05b80e3005609441608e3f1f960c04222836f1a6100ae004804d00560d2c00886850d0600c481d800b083a038c4df86ff0ed20a447f486bb0d721a1c05082e505ba1114048837303aa400477882270282074c7b4403180560044148803f057e152415f86850d06058404f800b006204ec34286830d0e0a141658ed9165e015c0a18f4d021a05a47834031816e1a1c34286830386094471f863700620dcc1af81d5021e0a12018c009016e1a0c34286870386094471f86370c623fd417b800b051a00c409d80090d0a1a0c34382cb208a3b8a04fc0091fe23e541608fd0807f0a44004802b00221aec35c809f07720dbc22282dd01423fc47ca8fd1007e08bc18387650e8e096406e823a813f0a44004802b00221a1435d86830d721a1c04f844501220dcc1af80e1016e02840ea828505ca043c31b80e51a7e3b647c183bb05ce074c7a6410f80123b8c78982e703a605a47ac40e5807e10c431b923681c30024026834b00ce3fc47ca90071e4e00fc0f884012092202c09f9033083a11dc204409f8522002402680110d761ae416e80a1257e002400886bb0d720a4416e80a1013e00aa050c6850d0602dc138409f80123fc47ca80e5038a4122015c29100223a4c05b86830d0a002473b804d1d1618dc71f89d30d0e070c07586bb0d7239ac0c08ddb04a20b9416e8381088a3a1c048835f08ee39ec72f81f1073100460088e9300120134015809f0022) (ReplayFast.packedGroup 6 0x3440a881316e238dc1d783908053009c6b180b71bbe002414383950da6087442c8bbf05da333a011cd63016e377c003824b076a448c293401f87e2033a008c81d0e82204c5b89193172611b4897400d99a2006c665400b9996035c66840098e7e35fc29c8ab8800b1a2471b91230dde012416087be8007122407381e90731000600180090d661ae432680050016000414f8001087210740018011001a4122008c00300023e5c21c843b030a0024342868305960a64028820d05b63b642b48ee8801b000481290171f2a0a640328fb68017001400180010d0a1aec35986830d721a1c0c2804f1f2e002c8249025012a063c04c81b103c203da002c0050006000400486b30d7219347cb800d0022107421c813b004e159c2b9802b005200c4319801f00463d7a018c0090d0a1a0c7f081450b6a0bc200fc0290002007c78d8f21053206b4785401f8d061a141658145003e0bc42da900c8057000c00490491e4e3fc481d90251ede01a40f280c901d611e437383e88053000c00080091fea40fc7958f73205203ac23c81e5053249347dd402380023da47b1847907b216d414f81c71045007e034863300021aec34380e703ca046c80e8eeb08fa090411b81408023000c7cb80090d721acc32686850d06033c005903b01264092006c0f90ade130a002c001000a003421d8210800b004400f85d30009007e00180090002107421c900d204a3f848148f1b204240741c5863300d207cc07583fb08e2090475e40118ba6000434180110332141a008c5d3000a1acc2be80031f2e174c000868305320834178808b084e1a9440d872b00563c9c2719042800b000435986830a12140c0ca857c8007000414f80050002002435986b90876195421c81990022000c34286670cc61a0c34381a505963fc47ca801f04860b1c3928ec8803f001400080090d661ae421d865500221a1434181990cce10e433181a505960a647db9025202e0f64025903b1f2a107435d82dd101601fc23290328023009c001800d0002007c343868300a22254008857324a6358a00fc0010532001400186670cc61aec35986830d7206c421d8439034a080c178400d83320002002c0010332007c06780030002002434286bb0d661a0c35c8687053e013c1bd82e5025600341c38ed91dc60b1c14c8005036206dc12f401f8006000400486bb0d061ae434380f503260a7c0c48087009e007c02a82e5000a090c0b082f3056d001635c80090d760b9434286b30d0606c476c8ee31dd200142cc82c716c9000e00080090d761acc35c86870006064c14f8029007200c40c4804f05ca3b247f88f9503620b1c01140398d0a1a1c03c832d18e500c6000800301020a6400486670cc61acc35c80310caa17440e24031a4f20002014c6050dea4104014803103ea000414f800905323fc47ca8fb7087601ac81d842d25aa3d72018c029253a206c3958003005700042248001032607dc03a80090d0a199c33186b30d061ae421d8655034a0b2c0b9828480530004001829f0326013c14c80b700123b247f88f95008a3eda011c9f716a204c457640038c0a1aec34380030a7a00a409080230aee00ac11f81db11120042015c13b0055008e01580030002002401180790106075c0428382805702dc01480030a7a181400085770332000435d868706f608fa014c0010052066400086bb0d0e0a7c1bd80da8053000c29e860500021a1c21d81990dea00a444a810d002100a600486b30d72195434286bb0d0e3b8c77881b10c6e0242008c0010012198c335930909c20e0a006c0010d0e06340a04003804e000435d86b30afa03e421d8199053e08ac06d4001800200340088002801b070406792990019004625a8026801b03ec74940038002002495e40018062033c09d802900120134000834b0062033c0018011005600e401e807d0dee0a8c03386850d061a1c125803b0c6e18d47b7816b04d603fc00685770b3e296201dc6850d061a1c7b4903b02d618cc0e5826b0376053441d904114b100e60158029009a000400180110d0e00fc01c8fb11ed23bc4695810d0ebe3c8201cc6bb0d661ae434386371ede06c47db8d2b021a1d7c793402b800200c40018011009a1a1c01c8fb100563bc40a0803b0376074c7c780c31d8500ae015804d00721a1434182cb207500ae026801100723ec40008031000616c4015803b00823bc201dc00906961a14343814102aa06ec0e982bf00763b0a01cc0110cce198c2e88038808300f40e84039800600a431a863700120134000834b0062004435d86b30d721a1c7db904900721bdc227807d1d9200f402b81b08073019c01c904308f601ec04683df200e3d1c0f984331e4d00e697b84950b4e1fc47e840298d061a1c342805f0006013400880310002011c01c86830d0e165c03087e10052010404b806f1a7e01cc51483650262336a04bc6850d0e3d347b7807924da3b547668155057e17c41c98f5e80df1a1c2cb802900ce033c34281190ebe0eec037807906b6167c720406f8d06381c135820b1c6213d470a84c50d8e3952020c6831ed21d7c790903b06ba01e480083bb1a7d00e6004834b1f623d44020806f007a00e40c88edc80df01f437b86ff0e024bf43b486e708823e8c03783730f8e3eec23e80c9132a07ec204406f8d061a1c2cb87e106ba3c2c0f281690342)))) (q (q (ReplayFast.packedGroup 6 0x2dc440e8741009e2c541988065253e152c02e80790fae01842cf8255049e22ac5bc83d110321bc42078067002e085424d8b42802f003c14380b906ca204c94f8b150a96017445580790b3e095412787d700c2005c3ae83ef0e6a2de45b881bb0c16334c5ab81ab0a5200ba033ce1b082e18fa032c3a1077e078c1c640618b06166c26c802e80bb049c017404f801e09d403c859f049e0d9440e87411022492c40c86f110261fcc5b880b900222c4c4478b1100471a2481c8aa7202a31d410f830503ea11ec323401183760e8c2af8e370f86428c7918b9301ce041c0f787370eba1da466983410a89003e02e8cc900c20174013802300f20d94408828700ce4a7c3eb801100ca003c2a58b7516a21364750401180c2008c03c83651022017414380670fae12d4067804f04ca3a84008406796422c1456f8b1f00e61a240ad406595ba0194576405d804601e40308027052e0172032c02315be003e03c83a3001d004694f862f06624e4c00880ca8047165434f817f00450186409836504e90176143804f809e2e645c58bc50d1201740fc820480bb0e8c25a800f00f22dfa027d1f1009a013c3c787c50a6a0d945c0404f84ea05c4317807906ca204c40885350fae492c08488b907463c8c5c983450abe003c24482ff03d212d41e980cf0dca158c74a8618807b0b5401e8365103a1d041438597009214d45ea807302120b24572404995c62e645c582c9178900f634f811f0b2a00ee27f8022805f2d445ea80711c11003e2928f3b1e790006369837d00020d9c044800f02260174027802f05a60e2498492fe805f00041b386750c021144007837d0da60224089804f00ba0ddc1ca821d078a096c16e83ad08860b340ed400f8da6000404483670162180427e800f1e62001c0ce8232801f099c000c39506fa087418c814b01a60dfc1b782870772000401d83ff06f602cc1d38049072a0a1c10e837b07fe0dfc05982e904d6033c13785e504990006017853d0632052c1cf836f000202dc79e80dd18e5000610e86d306de0df414383190002096c01e814b055602ac0178871001e155c02fc13d01a900be369821d06fa0a1c1b783190002096c01e814b10e2061c687400f86fe358a000c0010876343a000c299053e04cc1ca837d043a0c640a580d306fe0dbc29e923b016a020c59a839f050e107410e84f50b9e1a74000805f04d60ba417880c1005e01dc007402f805e19040b291c080bf02dc79e80dd005e37dc1978a588003000444a40578c120ef476b878d0f22195c3f986f1062100f61cd803d24110156128826280a31fcc3eb858101da3a82026c53500e500060008110809700040da404980020d82023c00106d900860008020808b00040944041800209fa01fc0010c9100f600082d6805f45fc8ba918522de01948c54023850e1a7c0178023023d00be19a80cf0076009c05c8217007a02e41cd85e7007e2e04626881510264a7c5b8802f17f900fe05c839b0bce1a9c29a83e110262dfc94f8b7104f22fea01ec5e7007e179c29a803d1ae500fe5c08c4d1e3e2bd201ecb7f052e2bca01dc0230b2500c614381a8805728440158c428047008c1be80dd006200e630e8a3e8063037462180dd005700a4409929f017500a694e8c7280470ddc06e8b82801b18245df400b8bbe033a004c23906ea377c0068d63002a358c004800b06360eaa005c02901ae0024018800b054e358c03c800d1a460a1c3e18bda801700a41e08526801300a431780230016008c00480390736358c1b2881316e24a7c03c800d00564e4c125800704f2348a015c023050e0f240144023850e002401c839b0062358c1b288130fae01e4011802b176e4b0c5e3402b9ac60d94409807916e24a7c015800880732c340068b1b1ac601e42af8365103a1d045c980e7113620449258f2303d200a43178345006218541cc40318062358c1b2881d0e82204492588190e2a204c5b8929f00f21a24014862f001a00240dd8d27199e2d6c2af8b93068a3c8c0f482ff09120a1c01c8bbf05824e4a018c001001200a401892cb04fe009a018c031067d00e61d1912f071e197419c833703561cdc39a86e5079a0f9430c806d0b8900c6004839b1ac60d944098b71253e01e4015c00d04f20ab2014cd6300520c7c0158031050e2f6a018cd631bbe1a24006802b002a0d9440c86f110261fcc05b8031050e2f748698bb680630cfc015cd9d1b3600346b18ddf0056323405b9039060a10dc0148d63016e377c344800d002a0d94408924b18ea206437890151da207d423d82bf10261fcc2cf824f21a6087c4ad86468057358c6ef8689001a0024014839b002a0d9440c86f110261fcc5b8929f016e09e46918d2721a633f2014cd63001a00540158039005200c458d8b5b1bbe18241a28b0c8063358c00680711a4600c470f40298076377c0158d63001a00541b28813253e00e49c98ccf016e40e46b1800d002a0d94409929f00724e4c1a3802b161a0c04014403b861e358a01cc02b1ac600341438b9d177e2b9c018c30105f2377a015c02b050e2f72015cd63016e0d1c056830f001a358c00a836510264a7c9c98cd0800b0e8c00287c2805300345ce939319190036014800d06de3172014c3b31ac5008e6528535196900360148d63016e002418f8595050e377c1ca8023003608745ee8b5d1c52) (q (ReplayFast.packedGroup 6 0x2b4c25984bb10e2017c0a54007800e004a040c40d019d01fe2f280ce8013148c004407d89aa002203dc6ab001101c60008212808b033404d403580020112010c3e3004100ce50f8070802700b42cb8033002600d40184079805e01de29a8046806b01d41b7803480eb04bc1d18659035d013e01c8535009d00ee1288048805b00b429a803a80e3023c035400380060ba2037c00304dd01b6001826a80d7000c17840698006068a033c00303790196001825680c7000c1ab406180060a7202ec0030181016e001918880a3000c4b8404f8006346a026c0031b1501260018b40808f000c5e1403d8006364a01dc0031b8500e60018d08806f000c4b5403580062e8a019c003172900c60018b88805f000c5e9402d8006380a015c003169d00a60018dca8047000c7054019800632c200bc003181900560018cc08027000c5fb401186de2292007c5db019d00361be8327004e0c4c1928003023a0a1c294853700120ccc1ca8101043a133426a904702ea1422003c00317ee00342cb40058a3e0022001c003063e001a001c003001e00e40078149005a1a240028013001e0a4a002c02b000e00b40078073000a0e6c65c86e100220d946214011902620740bc874104d10016015800f050e310c00b83648007001c18f8373000e000c1cd8027042e0df4016800f0052204c26481791809000e001800f09cd000e003831f001e37dc4be833506fa344c002862f0dc201e43448007057e07fc1ad8a0700061bba002c00f1be6344c6fb86e106ca20449258079001e37dc344802d18ea001465c4007804e00bc05b881510264a7c00a8011005a0064003824b0a6a057200cc02f016e0054008801b0062008c29b8535195a3afc36983b9102a204492588190de21a2417c902f18ea405400c847b03ea0ea4075821d266a21cc1f24031805e0054008801b0a6a008c0188b091d7e02dc40a88190de20d54180863b05f218147f78ce2806302dc40a8811249620643788689160a24146498c9505f240bc63a9015060604d2011c02f016e2054409929f00460042017c02f181e00c4008802f000e092c01693930e5e207435286a7091617a402d4031802200bc00d8c82805f005429a8cb300220d94409929f004709b4016401580220a1c00a802306ca204c94f830f2261008e6268015802a01cc1b780b7102a204c94f802d0022001c125939317f90056008801b077200540088f6b0772005401a8345197e41041d286f5016e205440c86f10e2a204c3f986890c760f5c31c889716922d2c2168585061622442fb4011801e008c6218023001e117c1b2881d0e822044925881316e24a7c03c8023001e00ac689802d1bee0a1c00883ec80570dbc0078c430047008c016800f0056009c01d802386de00c4011800f0435008e016802f00460d94409929f103a1d04408924b16e201e40084031801e16ca017c00f096100b61bc828702da009c143802f063e00c4572802d0b2e2efc30482f920820bf4180839f029601ca018c027005e00b41438597177e4a7440e87411022492c344831f050e0be463a82fd073e052c29a8048805f0a1c00781a8805b003c013801b0061008e0078148802f003c6fb80371796005c55e4019902a204492588190de23b441a89014802f00b465c401180224e4a007c27500320d9440987d7005e01e400b83b30066166c26b800f0b3a14d4408924b10321bc43f982bf19661a243308231195a32bc4848023190d00ce29a85811959005e00c802f001e00cc01e8535002e01e41b288130fae3a841f583f51cf21a24408924b0fe6094c1188339008e341c63a8385043d011e1b2881d0e82204492580791e46464c5c983450682122407381e912ce103a00bc537155e0e6c1438016807b006401e85351b8900f603c836510261f5c00c929f1d424b0c26c854b050e2f12019c36510264a7c3eb800f0066092c9c9836b04f500ce02780da803300bc1b28811249620643788079001e0afc00c8d8912a236343448ca31b0e40e455390150c1231d41a281f5080d0066007803d005e0d9440e87411022492c40c86f110261fcc5b88079057e0a1c013800100e601442cf8047049e00644878cc3004632f200cc07906ca204c94f8b711022492c40e8741005e00f4143800f004e000403980510b3e011c125839b031614ac004804d0a9609e4090836510321bc440987d700f2003c0198e051d420f9c23780bd00c618e484c8605003101461b28813005e0a1c40c86f100f22f445ea8051177d013601e800f009a013e0008026809b003c01e839b06ca204c5b8929f00f201cc0268cbb1bfe09e413b404d807a0a1c1b28813005e20743a08811249620643788b710fae01e40578c7d08de011c0b787091c09011e2cb8cbf0022382201ec0db04960a1c01e402f850e00ba01ec079025900be1b28813005e092c03c87d71cf22efc03c8218805f0dbc1b28813005e00242948073050e003c06d839b16e24a7c03c852b176a363413c8ca2805f003c06d839b0bfe011c013401786ca204c5b8929f00f232b45df8d0504f23712007c3b3002e009c007802f00f2247c01e402f802e003c017807121ea09440ac93a2805f003c01e8026802f005c58b804d002f003c013803d04ea0d9440e874110321bc403c800f009e2de400b8305078603a431f4017801e0a1c13a83651026) (ReplayFast.packedGroup 5 0x304a00dc00100e500661b18002802f000c1ba84f71879005600083b080270e74001400d89fa000a005c0050a25002627b8002800b0dd400140018002009a001c0270002018c0148287005a013c006800b000a000c0048013008e0064024852907460e6c013852f002a15740df819b024204c4336806c802b0e8c01b85810c1207dc0bc878d10522e4c63a86c9060a1a440f4803d083213d423d848100fe35c2009c53500130014001800b0c12013c006802f002a0134015805b0736009c01f807f09ea01943488316800b013c006800b000a00bc00a804d0056016c198839b0c02015c17e82a501b10016005804f001a14d4023801900a201240198529097a066c3008031000a35ac004400d809e002c00b801d07460cc40d7802c801701bc0138013001600ac01180628017004c143802f0036000c005800d0029004e14380770016004c00d80030a6a018c294807b00820124006c2490059002e027828700c6002c0178023001a00aa011c04d004e14ac03d8040801b008c00a82bf01ae000c12880671ce1002e0058063001a004601380410a5201ea006c039001a035c0018069004e0fcc00f801100da04c47a287750e3200ec17e832b003100ee84e802d0c0a139400c403987ce092c80c800307e600ea008c01b09fe0042019c0390e6220bc019403f8b0200fc31c8d71100611ac87c403f88de1ce2018c6010cf601f41238b7a800b00248188004802f0a1c03c400782620152000c37f050e001c1b780630002052c1cf88a500e2066c0188717002d00a601485350045001e0038295079e102c369828b008a173a008c01f0005001e1bf828700d60c641938001005a01742c28011000e0c8400ec015002714d400c40118056003629a804880170a1c03b400186fe018c090864300021b4c10e80130afa03cc008800d09ea13dc27c8725097e01bc036848f06de0764063806b00160912006c36f0242190c369821d002615f40008ad30e4a0df400686d3043a15f443883c506fe061c284400d82420004321872506fa08741ca81db191e1b4c1ea837f052a1424369821d002615f4257806d0626004431485cf00d6051c0b58167001a467a009c121043a0e5400086430da60df41b7801307aa014c1bf82a101e212342ac801d0a11004e090821d0002190c1e28395002500764e3843c80271c9445283b7260e0bd402c82a28023048400088710c86004c193814b25ea012c0088ad3027a08a2008c1210c86004c193814b10e2004405481d70f110046090864300020c9c0a58011260d004e090821d072a076c0008643192e4d5400e8013256200fa009c21d192e048432180010e4a))) (q (ReplayFast.packedGroup 4 0x6c00380051889006e002800709d9005e7a282ae801f00140124007800a00b419a800d000a00a40038c4d0a761a3c0108019001e009c01a801715ea02040d94007800a004c014801b04a2001c1f98c3b003a1a3c0108e2517f5006e006801b000a009c29a813315e5006e0068005002600a400f80070a6a14a4289801b15e5001e0038136805b035c006401b80f600ba006c013001a001405f400d850e0014014800d02623134014800d026231240168029001a04c4013803103ee002400d853b187a1a445fe8c4718ea182403a882902722bd2018c00d005204c400d802d004e00241df878b2496311c63a8691187900b60148031001900a60148005170100a60028f8c801b003400282871f1a2e02006c005001a009600d8535003900360138005001a00e40148033004a00dc29a8af2804b14d45fd400d801600e40148025098a14d4294807b005a001461a8c31001a007c03f84db0fba3a82012c029004a00140ab4039805200142124029804a00cc0028028806f150c1644029989230f4348802917fa152c3b7924b18ea311a019c00507c1008630880051749000633c8021000100c60988028804300848d840258012009a000c0010085000e0128002805f1014001402d8e4e000a015c0d1000500a600082bc80471a54001401d8002) (q (ReplayFast.packedGroup 2 0x2c008800d000200a401380050026007c004800304a2001c09880c50492284a003c1cf1f8e131462a4003800a004c00f80030262005c3bb81a700c10006003800b000a3134014800f0036009c011800d000a005400e8af50056010430f8000803b0014128801d231e311a00ec00517f9006e0028c42800f) (ReplayFast.packedGroup 0 0xc8287005a00040018535000a30c2001c00d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40079 : (runProg 6 (evenMask 217) (s40079,get4 s40079 0) p40079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h27 h28 h30 h46 h64 h79 h84 h92 h93 h99 h102 h106 h108 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s40079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,Z6582,(R u1 Z3 1)⟩,⟨Z771,Z4796,Z7577,Z771⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5423 u27 27) u93 93),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u126 Z2816 126),(R (R Z5783 u106 106) u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4083 u106 106),Z6759,(R u84 Z183 84)⟩,⟨(R u84 Z945 84),(R (R Z4955 u27 27) u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1992 7),(R Z5506 u27 27),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),Z6000,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z386,(R (R Z4366 u27 27) u127 127),Z6886,Z386⟩,⟨Z1197,(R Z5220 u27 27),Z1197,Z1197⟩,⟨(R u108 Z2287 108),(R Z5602 u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3359,Z6172,Z3359,Z3359⟩⟩,⟨⟨(R u108 Z579 108),(R Z4569 u106 106),(R Z7153 u99 99),(R u108 Z579 108)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5317 u27 27) u106 106),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u57 Z2512 57),(R (R Z5710 u102 102) u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z6360,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3868,(R Z6642 u99 99),(R u65 Z23 65)⟩,⟨Z804,(R Z4823 u93 93),(R Z7713 u99 99),Z804⟩,⟨Z1821,(R Z5440 u27 27),Z1821,Z1821⟩,⟨Z2858,Z5825,Z2858,Z2858⟩⟩,⟨⟨Z268,Z4236,Z6790,Z268⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4992 u106 106),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2041,(R (R Z5531 u93 93) u127 127),Z2041,Z2041⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6036,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4407 u93 93) u117 117),(R Z6915 u116 116),Z440⟩,⟨Z1223,(R Z5246 u127 127),Z1223,Z1223⟩,⟨(R Z2345 u110 110),Z5625,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3424,Z6214,Z3424,Z3424⟩⟩,⟨⟨Z606,(R Z4618 u127 127),Z7202,Z606⟩,⟨Z1556,(R Z5348 u117 117),Z1556,Z1556⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5731 u102 102) u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3647,Z6408,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3976,Z6688,(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z4863 u106 106),(R Z7831 u99 99),(R u65 Z847 65)⟩,⟨Z1873,(R (R Z5466 u27 27) u106 106),Z1873,Z1873⟩,⟨Z2907,(R Z5861 u127 127),Z2907,Z2907⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4278,Z6820,(R (R u7 Z317 7) u23 23)⟩,⟨Z1077,(R (R Z5017 u106 106) u117 117),Z1077,Z1077⟩,⟨(R Z2080 u102 102),(R (R Z5549 u93 93) u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3231,Z6080,Z3231,Z3231⟩⟩,⟨⟨(R Z489 u106 106),(R Z4474 u106 106),(R Z7014 u116 116),(R Z489 u106 106)⟩,⟨(R u121 Z1276 121),(R Z5266 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2404,(R Z5651 u127 127),Z2404,Z2404⟩,⟨Z3472,Z6272,Z3472,Z3472⟩⟩,⟨⟨(R u46 Z656 46),Z4699,(R Z7292 u116 116),(R u46 Z656 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5370 u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2634,(R (R Z5747 u102 102) u117 117),Z2634,Z2634⟩,⟨Z3715,Z6452,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4038,(R Z6729 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),(R (R Z4900 u117 117) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5484 u27 27) u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5964,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4330 u27 27) u106 106),Z6858,(R u7 Z339 7)⟩,⟨Z1126,Z5196,Z1126,Z1126⟩,⟨Z2206,(R Z5574 u93 93),Z2206,Z2206⟩,⟨Z3322,Z6124,Z3322,Z3322⟩⟩,⟨⟨(R Z545 u79 79),(R Z4528 u102 102),Z7070,(R Z545 u79 79)⟩,⟨(R u92 Z1376 92),(R Z5291 u127 127),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5677,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3545,Z6320,Z3545,Z3545⟩⟩,⟨⟨(R Z704 u110 110),Z4745,Z7463,(R Z704 u110 110)⟩,⟨(R u65 Z1695 65),Z5400,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,(R (R Z5767 u106 106) u127 127),Z2674,Z2674⟩,⟨Z3784,(R Z6506 u99 99),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z6596 u116 116),(R u1 Z7 1)⟩,⟨Z776,(R Z4800 u27 27),(R (R Z7616 u99 99) u116 116),Z776⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R Z5427 u27 27) u93 93) u117 117),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2827,(R (R Z5787 u106 106) u127 127),Z2827,Z2827⟩⟩,⟨⟨Z194,Z4100,Z6767,Z194⟩,⟨(R u84 Z952 84),(R (R Z4968 u93 93) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1997 7),(R (R Z5511 u93 93) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),Z6008,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4377 u93 93) u102 102),Z6890,(R u1 Z398 1)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5224 u93 93) u102 102),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z5606 u102 102),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3376,Z6180,Z3376,Z3376⟩⟩,⟨⟨Z583,(R Z4578 u106 106),(R Z7170 u116 116),Z583⟩,⟨Z1464,(R Z5325 u27 27),Z1464,Z1464⟩,⟨(R u121 Z2535 121),(R (R Z5714 u102 102) u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z6374 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R Z6650 u99 99),(R u65 Z27 65)⟩,⟨(R Z809 u79 79),Z4835,(R Z7777 u99 99),(R Z809 u79 79)⟩,⟨Z1828,(R (R (R Z5454 u27 27) u102 102) u106 106),Z1828,Z1828⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5832 u117 117),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z284,Z4248,Z6800,Z284⟩,⟨Z1041,(R Z5005 u102 102),Z1041,Z1041⟩,⟨Z2052,(R (R Z5536 u93 93) u102 102),Z2052,Z2052⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6046,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨Z452,(R Z4426 u102 102),Z6934,Z452⟩,⟨(R u84 Z1227 84),Z5253,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5629,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3430,(R Z6228 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z620,Z4644,Z7224,Z620⟩,⟨(R (R Z1574 u23 23) u27 27),(R Z5353 u106 106),(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨(R Z2608 u116 116),(R Z5735 u102 102),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3663,(R Z6422 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3992 u27 27),(R Z6710 u116 116),(R u1 Z43 1)⟩,⟨Z859,Z4870,Z859,Z859⟩,⟨Z1883,(R (R Z5470 u27 27) u106 106),Z1883,Z1883⟩,⟨Z2924,Z5866,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z322 71),Z4306,Z6826,(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5023,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z5559 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6094 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4490,Z7040,Z493⟩,⟨Z1296,(R Z5272 u106 106),Z1296,Z1296⟩,⟨Z2415,(R Z5658 u102 102),Z2415,Z2415⟩,⟨Z3495,(R Z6288 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u46 Z665 46),(R Z4707 u127 127),Z7329,(R u46 Z665 46)⟩,⟨Z1640,(R Z5375 u106 106),Z1640,Z1640⟩,⟨Z2657,(R (R Z5751 u102 102) u127 127),Z2657,Z2657⟩,⟨Z3753,Z6472,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,(R Z6741 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R Z4923 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1928,(R Z5491 u27 27),Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z5972,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4345 u27 27),(R Z6863 u99 99),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5205,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u44 44),(R (R Z5581 u93 93) u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3326,Z6138,Z3326,Z3326⟩⟩,⟨⟨Z551,(R Z4542 u102 102),(R Z7080 u116 116),Z551⟩,⟨Z1393,(R Z5303 u117 117),Z1393,Z1393⟩,⟨(R u46 Z2456 46),Z5693,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3550,Z6330,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),Z4749,(R (R Z7472 u99 99) u116 116),(R u7 Z714 7)⟩,⟨Z1715,(R Z5407 u127 127),Z1715,Z1715⟩,⟨Z2683,(R Z5771 u106 106),Z2683,Z2683⟩,⟨Z3794,Z6514,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,Z6610,(R u1 Z15 1)⟩,⟨Z782,(R Z4807 u27 27),(R Z7641 u116 116),Z782⟩,⟨Z1782,(R Z5431 u27 27),Z1782,Z1782⟩,⟨Z2836,Z5799,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4200 u93 93),(R Z6772 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4980 u102 102),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u71 Z2018 71),(R Z5516 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),Z6020,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4382 u93 93) u106 106),Z6895,(R u65 Z421 65)⟩,⟨Z1212,(R (R Z5231 u93 93) u117 117),Z1212,Z1212⟩,⟨(R u46 Z2297 46),(R Z5610 u106 106),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3384,Z6188,Z3384,Z3384⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R Z4584 u106 106),(R Z7181 u99 99),(R u108 (R u92 Z588 92) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5335 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z5722 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3617,Z6384,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3895,Z6664,(R u65 Z31 65)⟩,⟨(R u1 Z819 1),Z4843,(R (R Z7801 u99 99) u116 116),(R u1 Z819 1)⟩,⟨Z1837,(R (R Z5458 u27 27) u102 102),Z1837,Z1837⟩,⟨Z2884,Z5850,Z2884,Z2884⟩⟩,⟨⟨(R Z295 u102 102),(R Z4258 u93 93),Z6809,(R Z295 u102 102)⟩,⟨(R Z1049 u23 23),(R Z5009 u102 102),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2062,(R (R Z5540 u93 93) u102 102),Z2062,Z2062⟩,⟨(R u126 Z3199 126),Z6054,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z456,Z4434,Z6950,Z456⟩,⟨(R u57 Z1242 57),(R Z5257 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5641,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3443,Z6240,Z3443,Z3443⟩⟩,⟨⟨Z632,Z4654,Z7267,Z632⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5361,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2613,(R (R Z5739 u102 102) u117 117),Z2613,Z2613⟩,⟨Z3670,Z6430,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4010 u106 106),Z6715,(R u65 Z63 65)⟩,⟨Z882,Z4886,Z882,Z882⟩,⟨Z1894,(R Z5475 u27 27),Z1894,Z1894⟩,⟨Z2928,(R (R Z5870 u117 117) u127 127),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4316 u27 27) u93 93),Z6833,(R u71 Z329 71)⟩,⟨Z1108,(R Z5046 u127 127),Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z5563 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3305 126),Z6104,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z515,(R (R Z4513 u102 102) u106 106),(R Z7051 u116 116),Z515⟩,⟨(R u92 Z1317 92),(R (R Z5276 u106 106) u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2425,(R (R Z5662 u102 102) u127 127),Z2425,Z2425⟩,⟨Z3503,Z6298,Z3503,Z3503⟩⟩,⟨⟨Z683,(R (R Z4720 u117 117) u127 127),Z7412,Z683⟩,⟨(R u92 Z1651 92),(R Z5379 u106 106),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z5759 u106 106),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3757,(R Z6486 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4064 u27 27),Z6748,(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z4940,Z909,Z909⟩,⟨Z1937,(R Z5497 u27 27),Z1937,Z1937⟩,⟨(R u121 Z2956 121),Z5980,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4352 u27 27),(R Z6868 u99 99),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5209 u27 27),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2225 108),(R Z5588 u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3335,Z6150,Z3335,Z3335⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4548 u102 102),(R Z7100 u99 99),(R (R Z571 u28 28) u44 44)⟩,⟨(R u92 Z1427 92),(R Z5307 u117 117),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u108 Z2486 108),Z5699,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3564,(R Z6344 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),(R Z4774 u106 106),Z7513,(R u7 Z722 7)⟩,⟨Z1726,(R Z5412 u117 117),Z1726,Z1726⟩,⟨Z2735,(R (R Z5775 u106 106) u117 117),Z2735,Z2735⟩,⟨Z3801,(R Z6526 u116 116),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,Z6628,(R u65 Z19 65)⟩,⟨Z798,(R (R Z4816 u93 93) u106 106),(R Z7668 u99 99),Z798⟩,⟨Z1790,(R Z5436 u27 27),Z1790,Z1790⟩,⟨(R Z2848 u23 23),Z5818,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4216 u106 106),(R Z6777 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4985,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2030,(R (R Z5521 u93 93) u102 102),Z2030,Z2030⟩,⟨(R u121 Z3059 121),Z6028,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4390 u93 93),Z6900,(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R Z5237 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2334,(R Z5614 u106 106),Z2334,Z2334⟩,⟨Z3390,Z6202,Z3390,Z3390⟩⟩,⟨⟨(R u108 (R u92 Z592 92) 108),Z4603,Z7191,(R u108 (R u92 Z592 92) 108)⟩,⟨(R u126 Z1545 126),(R Z5341 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2576,(R Z5727 u102 102),Z2576,Z2576⟩,⟨Z3633,Z6398,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3939,Z6680,Z35⟩,⟨(R u1 Z828 1),(R Z4854 u102 102),(R Z7824 u99 99),(R u1 Z828 1)⟩,⟨(R u108 Z1859 108),(R (R Z5462 u27 27) u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5856 u127 127),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4273 u106 106),Z6813,(R u7 Z304 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5013 u106 106),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2075,(R (R Z5545 u93 93) u106 106),Z2075,Z2075⟩,⟨(R u126 Z3204 126),Z6068,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z478,(R Z4456 u117 117),Z6973,Z478⟩,⟨(R u57 Z1254 57),(R Z5261 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5647 u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3449,Z6252,Z3449,Z3449⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4683,(R Z7275 u99 99),(R (R Z651 u79 79) u93 93)⟩,⟨Z1606,(R Z5366 u102 102),Z1606,Z1606⟩,⟨Z2623,(R (R Z5743 u102 102) u117 117),Z2623,Z2623⟩,⟨Z3691,(R Z6444 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,Z6723,(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R Z4893 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1918 u102 102) u117 117),(R (R Z5480 u27 27) u127 127),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u57 Z2941 57),Z5956,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4322 u27 27),Z6850,(R u7 Z335 7)⟩,⟨Z1121,Z5054,Z1121,Z1121⟩,⟨(R u46 Z2154 46),(R Z5569 u93 93),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3318,Z6114,Z3318,Z3318⟩⟩,⟨⟨Z535,(R Z4520 u102 102),(R Z7061 u99 99),Z535⟩,⟨(R u92 Z1370 92),Z5287,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2432,(R (R Z5668 u106 106) u117 117),Z2432,Z2432⟩,⟨Z3519,Z6306,Z3519,Z3519⟩⟩,⟨⟨(R Z700 u110 110),Z4734,Z7418,(R Z700 u110 110)⟩,⟨(R u1 Z1663 1),Z5390,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R Z5763 u106 106),Z2668,Z2668⟩,⟨Z3778,Z6498,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4078 u102 102),Z6755,(R Z162 u20 20)⟩,⟨(R (R (R Z938 u20 20) u23 23) u27 27),Z4947,(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,⟨(R u7 Z1984 7),(R (R Z5502 u27 27) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z5988,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4357 u27 27),(R Z6881 u116 116),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z5214 u27 27),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2275 108),(R Z5597 u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3352,(R Z6164 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u92 Z575 92),(R Z4562 u106 106),(R Z7145 u99 99),(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5311 u127 127),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u108 Z2498 108),Z5705,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3570,Z6352,Z3570,Z3570⟩⟩,⟨⟨Z764,(R Z4788 u102 102),(R Z7547 u99 99),Z764⟩,⟨Z1735,(R (R Z5418 u27 27) u93 93),Z1735,Z1735⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5779 u106 106) u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3818,Z6572,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,Z6584,(R u1 Z4 1)⟩,⟨Z773,Z4797,(R Z7612 u99 99),Z773⟩,⟨(R Z1761 u102 102),(R (R Z5424 u27 27) u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z5784 u106 106) u117 117),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4084 u106 106),Z6761,(R u84 Z186 84)⟩,⟨(R u84 Z947 84),(R (R Z4956 u27 27) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1993 7),(R (R Z5507 u27 27) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6002 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4368 u27 27) u127 127),Z6887,Z387⟩,⟨Z1198,(R (R Z5221 u27 27) u127 127),Z1198,Z1198⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5603 u102 102),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3372,Z6174,Z3372,Z3372⟩⟩,⟨⟨(R u92 Z580 92),(R Z4570 u106 106),(R Z7155 u99 99),(R u92 Z580 92)⟩,⟨(R u92 Z1443 92),(R Z5321 u27 27),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u57 Z2515 57),(R (R Z5711 u102 102) u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,Z6366,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3875,(R Z6644 u99 99),(R u65 Z24 65)⟩,⟨(R Z805 u79 79),(R Z4828 u106 106),(R (R Z7716 u99 99) u116 116),(R Z805 u79 79)⟩,⟨Z1822,(R (R Z5442 u27 27) u127 127),Z1822,Z1822⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5828 u117 117),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z269,(R Z4240 u117 117),(R Z6791 u116 116),Z269⟩,⟨(R (R u84 Z1019 84) u116 116),Z4995,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2042,(R (R (R Z5532 u93 93) u102 102) u106 106),Z2042,Z2042⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6040,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z443,(R (R Z4408 u93 93) u117 117),Z6920,Z443⟩,⟨Z1224,(R Z5247 u102 102),Z1224,Z1224⟩,⟨(R Z2346 u110 110),Z5626,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3425,Z6216,Z3425,Z3425⟩⟩,⟨⟨Z609,Z4630,(R Z7208 u99 99),Z609⟩,⟨Z1557,Z5350,Z1557,Z1557⟩,⟨Z2592,(R Z5732 u102 102),Z2592,Z2592⟩,⟨Z3649,Z6414,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3982,(R Z6702 u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z4865 u106 106),(R Z7852 u116 116),(R u65 Z849 65)⟩,⟨Z1874,(R (R Z5467 u27 27) u106 106),Z1874,Z1874⟩,⟨Z2913,(R Z5863 u117 117),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z318 71),Z4292,Z6821,(R u71 Z318 71)⟩,⟨Z1079,(R Z5018 u106 106),Z1079,Z1079⟩,⟨Z2081,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2081,Z2081⟩,⟨(R (R Z3232 u61 61) u64 64),Z6082,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4476 u106 106),(R Z7017 u99 99),(R Z490 u106 106)⟩,⟨(R u121 Z1277 121),(R (R Z5267 u102 102) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2407,(R (R Z5653 u102 102) u106 106),Z2407,Z2407⟩,⟨Z3488,Z6276,Z3488,Z3488⟩⟩,⟨⟨Z657,Z4702,Z7295,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5371 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2635,(R (R Z5748 u102 102) u117 117),Z2635,Z2635⟩,⟨Z3716,Z6460,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z87,Z4042,Z6733,Z87⟩,⟨Z897,Z4901,Z897,Z897⟩,⟨(R Z1923 u117 117),(R Z5485 u27 27),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2949 121),Z5966,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4331 u27 27) u106 106),Z6860,(R u7 Z340 7)⟩,⟨Z1127,(R Z5197 u102 102),Z1127,Z1127⟩,⟨Z2207,(R (R Z5577 u93 93) u117 117),Z2207,Z2207⟩,⟨Z3323,Z6126,Z3323,Z3323⟩⟩,⟨⟨Z546,(R Z4530 u102 102),Z7073,Z546⟩,⟨Z1378,(R Z5299 u117 117),Z1378,Z1378⟩,⟨(R (R Z2452 u79 79) u127 127),Z5682,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3546,(R Z6322 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),Z4746,Z7465,(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5403,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2677,(R Z5768 u106 106),Z2677,Z2677⟩,⟨Z3786,(R Z6508 u99 99),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,Z6600,(R u1 Z12 1)⟩,⟨Z777,(R Z4801 u27 27),Z7620,Z777⟩,⟨Z1771,(R (R Z5428 u27 27) u93 93),Z1771,Z1771⟩,⟨Z2828,(R (R Z5788 u106 106) u127 127),Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4116,Z6768,(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,(R (R Z4969 u93 93) u106 106),Z958,Z958⟩,⟨(R u71 Z2007 71),(R Z5512 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z6010,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4379 u93 93) u102 102),Z6892,(R u1 Z401 1)⟩,⟨(R Z1206 u23 23),(R (R Z5225 u93 93) u106 106),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u108 Z2293 108),(R (R Z5607 u102 102) u127 127),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3378,Z6182,Z3378,Z3378⟩⟩,⟨⟨(R u92 Z584 92),(R Z4579 u106 106),(R Z7172 u116 116),(R u92 Z584 92)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5329 u93 93) u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R (R Z5715 u102 102) u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,(R Z6376 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R Z6652 u99 99),(R u65 Z28 65)⟩,⟨Z811,(R Z4837 u127 127),(R (R Z7780 u99 99) u116 116),Z811⟩,⟨Z1830,(R (R Z5455 u27 27) u102 102),Z1830,Z1830⟩,⟨(R Z2876 u127 127),(R (R Z5834 u117 117) u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z287,(R Z4249 u127 127),Z6803,Z287⟩,⟨(R Z1044 u23 23),(R Z5006 u102 102),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2053,(R (R Z5537 u93 93) u102 102),Z2053,Z2053⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6048,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z453,(R Z4429 u106 106),Z6937,Z453⟩,⟨Z1228,(R Z5254 u117 117),Z1228,Z1228⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5631 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3437,Z6230,Z3437,Z3437⟩⟩,⟨⟨Z621,(R Z4646 u127 127),(R Z7225 u116 116),Z621⟩,⟨(R (R Z1579 u23 23) u27 27),Z5357,(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨(R Z2610 u116 116),(R Z5736 u102 102),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3665,(R Z6424 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R Z6712 u116 116),(R u1 Z44 1)⟩,⟨Z864,Z4873,Z864,Z864⟩,⟨Z1885,(R (R Z5471 u27 27) u106 106),Z1885,Z1885⟩,⟨(R Z2925 u116 116),(R Z5867 u127 127),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4308,Z6828,(R u71 Z325 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5028 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2097 57),(R Z5560 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3301 126),(R Z6096 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z497,Z4506,Z7041,Z497⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5273 u106 106) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2417,(R (R Z5659 u102 102) u117 117),Z2417,Z2417⟩,⟨Z3498,Z6292,Z3498,Z3498⟩⟩,⟨⟨Z679,(R Z4711 u117 117),Z7367,Z679⟩,⟨(R u92 Z1644 92),(R Z5376 u106 106),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z5752 u102 102) u127 127),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3754,Z6474,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4058,Z6743,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),(R Z4927 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u46 Z1929 46),(R Z5494 u27 27),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2953 121),Z5974,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4347 u27 27),(R Z6864 u99 99),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5206,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2219 108),(R (R Z5582 u93 93) u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3328,(R Z6142 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z557,(R Z4545 u102 102),Z7089,Z557⟩,⟨(R u92 Z1421 92),Z5304,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2463,Z5695,Z2463,Z2463⟩,⟨Z3551,Z6332,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z716 7),(R Z4750 u127 127),(R Z7488 u116 116),(R u7 Z716 7)⟩,⟨Z1720,Z5409,Z1720,Z1720⟩,⟨(R Z2688 u20 20),(R Z5772 u106 106),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3795,Z6516,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,Z6612,(R u1 Z16 1)⟩,⟨Z783,(R (R Z4809 u27 27) u117 117),Z7642,Z783⟩,⟨Z1787,(R (R Z5432 u27 27) u102 102),Z1787,Z1787⟩,⟨Z2837,(R Z5810 u127 127),Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4209 u102 102),Z6773,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z999 84),(R Z4981 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2019 71),(R (R Z5517 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),(R Z6022 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4383 u93 93) u106 106),Z6896,(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R Z5232 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z2299 46),(R Z5611 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3385,Z6190,Z3385,Z3385⟩⟩,⟨⟨(R u92 Z589 92),(R (R Z4586 u106 106) u127 127),Z7185,(R u92 Z589 92)⟩,⟨(R u126 Z1541 126),(R (R Z5336 u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2556 u117 117),(R Z5723 u102 102),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,Z6392,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3915 u27 27),(R Z6666 u116 116),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4846,Z7809,(R u1 Z823 1)⟩,⟨(R Z1844 u44 44),(R (R Z5459 u27 27) u102 102),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2885,(R Z5851 u127 127),Z2885,Z2885⟩⟩,⟨⟨(R Z296 u102 102),Z4265,Z6810,(R Z296 u102 102)⟩,⟨Z1050,(R Z5010 u102 102),Z1050,Z1050⟩,⟨Z2064,(R (R (R Z5541 u93 93) u102 102) u127 127),Z2064,Z2064⟩,⟨(R u126 Z3200 126),Z6056,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z459,Z4437,(R Z6957 u116 116),Z459⟩,⟨(R u57 Z1244 57),(R (R Z5258 u102 102) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5642 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3445,Z6244,Z3445,Z3445⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4666,Z7269,(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5362 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2617,(R Z5740 u102 102),Z2617,Z2617⟩,⟨Z3672,Z6432,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4012 u106 106),Z6718,(R u65 Z64 65)⟩,⟨Z883,Z4889,Z883,Z883⟩,⟨Z1895,(R Z5476 u27 27),Z1895,Z1895⟩,⟨(R Z2929 u116 116),(R (R Z5871 u117 117) u127 127),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4317 u27 27),(R Z6837 u116 116),(R u71 Z332 71)⟩,⟨Z1114,(R Z5047 u117 117),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R (R Z5565 u93 93) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),Z6108,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4514 u102 102) u106 106),Z7053,(R Z518 u27 27)⟩,⟨(R u92 Z1328 92),Z5278,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2427,(R Z5665 u106 106),Z2427,Z2427⟩,⟨Z3505,Z6300,Z3505,Z3505⟩⟩,⟨⟨Z689,Z4721,Z7415,Z689⟩,⟨Z1652,(R Z5380 u106 106),Z1652,Z1652⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z5760 u106 106) u127 127),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3763,(R Z6488 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4065 u93 93),Z6749,(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,(R Z4941 u102 102),Z910,Z910⟩,⟨(R Z1947 u54 54),(R (R Z5498 u27 27) u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2957 121),Z5982,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4354 u27 27) u117 117),Z6871,(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R (R Z5211 u27 27) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2241 u99 99),Z5590,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3337,Z6152,Z3337,Z3337⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4554 u106 106),Z7104,(R (R Z572 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5308 u117 117),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u108 Z2487 108),Z5700,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3566,Z6346,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),Z4781,(R Z7520 u116 116),(R u7 Z723 7)⟩,⟨Z1729,(R (R Z5414 u117 117) u127 127),Z1729,Z1729⟩,⟨Z2738,(R Z5776 u106 106),Z2738,Z2738⟩,⟨Z3803,(R Z6528 u116 116),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R Z6632 u99 99),(R u65 Z20 65)⟩,⟨Z799,(R Z4818 u93 93),(R (R Z7671 u99 99) u116 116),Z799⟩,⟨Z1791,(R Z5437 u27 27),Z1791,Z1791⟩,⟨(R Z2849 u23 23),(R Z5819 u117 117),(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨Z247,Z4221,Z6780,Z247⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4987 u117 117),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2033,(R (R Z5522 u93 93) u106 106),Z2033,Z2033⟩,⟨(R u121 Z3060 121),Z6030,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4392 u93 93),Z6904,(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5239,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2336,(R Z5615 u106 106),Z2336,Z2336⟩,⟨Z3412,(R Z6206 u99 99),Z3412,Z3412⟩⟩,⟨⟨Z599,Z4610,(R Z7195 u99 99),Z599⟩,⟨(R u126 Z1546 126),(R Z5342 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5728 u102 102) u117 117),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3642,Z6400,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3947,(R Z6682 u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z4856 u102 102),(R (R Z7825 u99 99) u116 116),(R u65 Z840 65)⟩,⟨(R u108 Z1862 108),(R (R (R Z5463 u27 27) u102 102) u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5857 u117 117),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4274 u106 106),Z6815,(R u7 Z306 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5014 u106 106),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2076,(R (R Z5546 u93 93) u106 106),Z2076,Z2076⟩,⟨(R u126 Z3206 126),Z6072,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z483,Z4464,(R Z6980 u116 116),Z483⟩,⟨(R Z1256 u27 27),(R Z5262 u102 102),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u46 Z2370 46),(R Z5648 u117 117),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3469,Z6260,Z3469,Z3469⟩⟩,⟨⟨Z652,Z4686,(R (R Z7276 u99 99) u116 116),Z652⟩,⟨Z1614,(R Z5367 u102 102),Z1614,Z1614⟩,⟨Z2626,(R Z5744 u102 102),Z2626,Z2626⟩,⟨Z3696,Z6446,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R Z6724 u99 99),(R u65 Z68 65)⟩,⟨(R Z888 u20 20),Z4895,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1919 u102 102),(R Z5481 u27 27),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2945 57),Z5958,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4326 u27 27) u102 102),Z6853,(R u7 Z336 7)⟩,⟨Z1123,(R Z5056 u127 127),Z1123,Z1123⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5571 u93 93) u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3319,Z6116,Z3319,Z3319⟩⟩,⟨⟨(R Z540 u79 79),(R Z4521 u102 102),Z7062,(R Z540 u79 79)⟩,⟨(R u92 Z1372 92),(R Z5288 u117 117),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2438,(R Z5669 u106 106),Z2438,Z2438⟩,⟨Z3521,Z6308,Z3521,Z3521⟩⟩,⟨⟨(R Z701 u110 110),Z4738,Z7420,(R Z701 u110 110)⟩,⟨(R u1 Z1672 1),Z5391,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,(R (R Z5764 u106 106) u117 117),Z2669,Z2669⟩,⟨Z3780,Z6500,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z163,(R Z4080 u102 102),Z6756,Z163⟩,⟨(R (R Z940 u20 20) u23 23),Z4949,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u7 Z1986 7),(R (R Z5503 u27 27) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z5994,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4360 u27 27),(R Z6883 u116 116),(R u71 Z368 71)⟩,⟨Z1177,(R Z5216 u27 27),Z1177,Z1177⟩,⟨(R u108 Z2277 108),(R (R Z5598 u102 102) u106 106),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3353,Z6166,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z576 108),(R Z4564 u106 106),Z7146,(R u108 Z576 108)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5312 u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u108 Z2499 108),(R Z5706 u127 127),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3589,Z6354,Z3589,Z3589⟩⟩,⟨⟨Z768,(R Z4789 u106 106),(R Z7549 u99 99),Z768⟩,⟨Z1741,(R (R (R Z5420 u27 27) u93 93) u102 102),Z1741,Z1741⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5780 u106 106),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3821,(R Z6574 u99 99),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,Z6592,(R u1 Z5 1)⟩,⟨Z774,(R Z4798 u127 127),(R Z7613 u99 99),Z774⟩,⟨(R Z1762 u106 106),(R (R Z5425 u27 27) u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2825,(R (R (R Z5785 u106 106) u117 117) u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u84 Z187 84),Z4097,(R Z6762 u116 116),(R u84 Z187 84)⟩,⟨(R u84 Z948 84),(R Z4959 u27 27),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1995 7),(R Z5509 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6004 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4369 u93 93),Z6888,(R u1 Z389 1)⟩,⟨Z1202,(R Z5222 u93 93),Z1202,Z1202⟩,⟨(R u108 (R Z2290 u106 106) 108),(R (R Z5604 u102 102) u117 117),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3373,Z6176,Z3373,Z3373⟩⟩,⟨⟨(R u108 Z581 108),(R Z4571 u106 106),(R (R Z7156 u99 99) u116 116),(R u108 Z581 108)⟩,⟨Z1458,(R (R Z5323 u27 27) u117 117),Z1458,Z1458⟩,⟨(R u57 Z2518 57),(R (R Z5712 u102 102) u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,Z6368,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R (R Z6646 u99 99) u116 116),(R u65 Z25 65)⟩,⟨(R Z806 u79 79),Z4830,(R Z7769 u99 99),(R Z806 u79 79)⟩,⟨Z1824,(R (R Z5443 u27 27) u102 102),Z1824,Z1824⟩,⟨(R (R Z2873 u117 117) u127 127),Z5829,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z270,Z4244,Z6798,Z270⟩,⟨Z1023,(R (R Z5002 u102 102) u106 106),Z1023,Z1023⟩,⟨Z2047,(R (R Z5534 u93 93) u102 102),Z2047,Z2047⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6042,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z444,(R Z4416 u93 93),(R Z6925 u99 99),Z444⟩,⟨(R u84 Z1225 84),(R Z5248 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2347,Z5627,Z2347,Z2347⟩,⟨Z3427,Z6224,Z3427,Z3427⟩⟩,⟨⟨Z615,Z4632,(R Z7220 u99 99),Z615⟩,⟨Z1563,(R Z5351 u127 127),Z1563,Z1563⟩,⟨Z2596,(R Z5733 u102 102),Z2596,Z2596⟩,⟨Z3651,Z6416,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3986,(R Z6704 u116 116),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z4866 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,(R (R Z5468 u27 27) u106 106),Z1876,Z1876⟩,⟨Z2914,(R Z5864 u117 117),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z319 71),Z4294,(R Z6822 u99 99),(R u71 Z319 71)⟩,⟨Z1082,(R Z5019 u106 106),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z5551 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6084,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u106 106),Z4482,(R (R Z7020 u99 99) u116 116),(R Z491 u106 106)⟩,⟨(R Z1282 u93 93),(R Z5270 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2408,(R Z5656 u102 102),Z2408,Z2408⟩,⟨Z3489,Z6284,Z3489,Z3489⟩⟩,⟨⟨(R u46 Z661 46),Z4704,(R Z7300 u99 99),(R u46 Z661 46)⟩,⟨(R u92 Z1637 92),(R (R Z5372 u102 102) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2637,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2637,Z2637⟩,⟨Z3722,Z6464,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,Z4044,Z6735,Z88⟩,⟨(R u84 Z901 84),(R Z4902 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1925,(R (R Z5487 u27 27) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2950 121),Z5968,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4334 u27 27),(R Z6861 u116 116),(R u7 Z341 7)⟩,⟨Z1128,(R Z5198 u106 106),Z1128,Z1128⟩,⟨(R Z2210 u44 44),(R Z5578 u93 93),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3324,Z6128,Z3324,Z3324⟩⟩,⟨⟨Z547,(R Z4535 u102 102),(R Z7075 u99 99),Z547⟩,⟨Z1384,Z5301,Z1384,Z1384⟩,⟨(R (R Z2453 u79 79) u127 127),Z5688,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3547,(R Z6324 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),(R Z4747 u117 117),(R Z7466 u116 116),(R u7 Z710 7)⟩,⟨(R Z1706 u99 99),Z5405,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2678,(R Z5769 u106 106),Z2678,Z2678⟩,⟨Z3789,Z6510,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R Z6602 u99 99),(R u1 Z13 1)⟩,⟨Z779,(R (R Z4802 u27 27) u102 102),Z7624,Z779⟩,⟨Z1773,(R (R Z5429 u27 27) u93 93),Z1773,Z1773⟩,⟨Z2830,(R Z5795 u127 127),Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4196 u27 27),Z6770,(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,(R Z4971 u93 93),Z969,Z969⟩,⟨(R u71 Z2012 71),(R Z5513 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),Z6012,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4380 u93 93) u102 102),Z6893,(R u65 Z415 65)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5227 u93 93),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z5608 u106 106),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3380,Z6184,Z3380,Z3380⟩⟩,⟨⟨(R u92 Z586 92),(R Z4582 u106 106),Z7175,(R u92 Z586 92)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5330 u93 93) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,Z6380,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,Z6654,(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4838 u102 102),(R Z7798 u99 99),(R u1 Z814 1)⟩,⟨Z1831,(R (R Z5456 u27 27) u102 102),Z1831,Z1831⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5836 u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z290,(R Z4252 u127 127),(R Z6804 u116 116),Z290⟩,⟨(R Z1046 u23 23),(R Z5007 u102 102),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2055,(R (R (R Z5538 u93 93) u102 102) u117 117),Z2055,Z2055⟩,⟨(R u126 Z3195 126),Z6050,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z454,(R Z4430 u106 106),(R Z6939 u99 99),Z454⟩,⟨Z1232,Z5255,Z1232,Z1232⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5638,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3439,Z6232,Z3439,Z3439⟩⟩,⟨⟨Z623,(R Z4648 u127 127),Z7262,Z623⟩,⟨Z1584,Z5358,Z1584,Z1584⟩,⟨Z2611,(R (R Z5737 u102 102) u127 127),Z2611,Z2611⟩,⟨Z3666,Z6426,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4006 u102 102),Z6713,(R u1 Z45 1)⟩,⟨Z871,Z4878,Z871,Z871⟩,⟨Z1888,(R (R (R Z5472 u27 27) u106 106) u127 127),Z1888,Z1888⟩,⟨(R Z2926 u116 116),(R Z5868 u127 127),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4310 u127 127),Z6831,(R u71 Z326 71)⟩,⟨Z1103,Z5031,Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R Z5561 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3302 126),Z6100,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z500,Z4508,Z7044,Z500⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5274 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2418,(R Z5660 u102 102),Z2418,Z2418⟩,⟨Z3500,Z6294,Z3500,Z3500⟩⟩,⟨⟨Z680,(R Z4716 u117 117),(R Z7378 u99 99),Z680⟩,⟨Z1646,(R Z5377 u106 106),Z1646,Z1646⟩,⟨(R Z2661 u116 116),(R Z5756 u106 106),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3755,Z6476,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,Z6745,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),Z4929,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1931,(R (R Z5495 u27 27) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2954 121),Z5976,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4348 u27 27),(R Z6866 u99 99),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z5207 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2221 108),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3331,(R Z6144 u99 99),Z3331,Z3331⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4546 u102 102),Z7090,(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5305,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u46 Z2469 46),Z5696,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3555,Z6340,Z3555,Z3555⟩⟩,⟨⟨(R u7 Z719 7),Z4768,Z7503,(R u7 Z719 7)⟩,⟨Z1723,Z5410,Z1723,Z1723⟩,⟨(R Z2689 u20 20),(R (R Z5773 u106 106) u127 127),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3799,Z6522,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,Z6620,(R u1 Z17 1)⟩,⟨Z795,(R (R Z4812 u27 27) u127 127),Z7659,Z795⟩,⟨Z1788,(R (R Z5433 u27 27) u106 106),Z1788,Z1788⟩,⟨Z2839,Z5814,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4211 u102 102),Z6774,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4982,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u71 Z2023 71),(R Z5518 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R Z6024 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4384 u93 93) u106 106),Z6898,(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 Z2304 46),(R Z5612 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3386,Z6192,Z3386,Z3386⟩⟩,⟨⟨(R u108 Z590 108),Z4590,Z7188,(R u108 Z590 108)⟩,⟨(R u126 Z1542 126),(R Z5338 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,(R Z5725 u102 102),Z2560,Z2560⟩,⟨Z3620,(R Z6394 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3931 u102 102),(R Z6668 u116 116),(R u65 Z33 65)⟩,⟨(R u1 Z825 1),(R (R Z4849 u102 102) u106 106),(R Z7810 u116 116),(R u1 Z825 1)⟩,⟨(R u108 Z1855 108),(R (R (R Z5460 u27 27) u102 102) u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2888,Z5854,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z302 7),(R Z4271 u102 102),(R Z6811 u99 99),(R u7 Z302 7)⟩,⟨(R Z1070 u93 93),(R (R Z5011 u102 102) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2073,(R (R Z5543 u93 93) u106 106),Z2073,Z2073⟩,⟨(R u126 Z3201 126),Z6058,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z461,Z4444,(R Z6964 u99 99),Z461⟩,⟨(R u57 Z1245 57),(R Z5259 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5643 u117 117),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3446,Z6248,Z3446,Z3446⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4668,(R Z7270 u116 116),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5363 u102 102) u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2619,(R Z5741 u102 102),Z2619,Z2619⟩,⟨Z3689,Z6440,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4014,Z6719,(R u65 Z65 65)⟩,⟨Z884,Z4891,Z884,Z884⟩,⟨Z1897,(R (R Z5477 u27 27) u117 117),Z1897,Z1897⟩,⟨(R Z2930 u116 116),(R Z5872 u127 127),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4319 u27 27),Z6848,(R (R u71 Z333 71) u79 79)⟩,⟨Z1118,Z5048,Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R Z5567 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3315 u127 127),Z6110,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4516 u102 102) u106 106),Z7056,(R Z519 u27 27)⟩,⟨Z1339,Z5283,Z1339,Z1339⟩,⟨Z2428,(R Z5666 u106 106),Z2428,Z2428⟩,⟨Z3506,Z6302,Z3506,Z3506⟩⟩,⟨⟨Z692,Z4724,(R Z7416 u99 99),Z692⟩,⟨Z1656,(R (R Z5381 u106 106) u127 127),Z1656,Z1656⟩,⟨(R Z2665 u99 99),(R Z5761 u106 106),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3775,Z6490,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,(R Z4068 u93 93),Z6751,Z141⟩,⟨Z915,(R Z4942 u106 106),Z915,Z915⟩,⟨Z1977,(R (R Z5499 u27 27) u117 117),Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z5984,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4355 u27 27) u117 117),(R Z6872 u116 116),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R (R Z5212 u27 27) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2273 108),Z5592,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3341,Z6160,Z3341,Z3341⟩⟩,⟨⟨Z573,(R Z4556 u106 106),(R Z7105 u116 116),Z573⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5309 u117 117) u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2489,(R Z5701 u127 127),Z2489,Z2489⟩,⟨Z3568,Z6348,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z725 7),Z4782,(R Z7539 u99 99),(R u7 Z725 7)⟩,⟨Z1732,Z5415,Z1732,Z1732⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5777 u106 106),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3805,Z6530,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R Z6634 u99 99),(R u65 Z21 65)⟩,⟨Z800,(R Z4820 u93 93),(R Z7672 u99 99),Z800⟩,⟨Z1818,(R Z5438 u27 27),Z1818,Z1818⟩,⟨(R Z2850 u23 23),(R Z5822 u127 127),(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z261,Z4224,Z6785,Z261⟩,⟨(R u84 Z1008 84),(R Z4990 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2035,(R Z5526 u93 93),Z2035,Z2035⟩,⟨(R Z3069 u127 127),Z6032,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4399 u93 93),Z6909,(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),Z5241,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2342 u110 110),(R (R Z5616 u106 106) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3413,(R Z6208 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z602,Z4614,(R Z7200 u116 116),Z602⟩,⟨(R Z1547 u93 93),Z5344,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5729 u102 102),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3644,Z6404,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3955,(R Z6684 u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z4857 u102 102),(R Z7826 u99 99),(R u65 Z843 65)⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z5464 u27 27) u106 106),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z5859 u117 117) u127 127),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4275 u106 106),(R Z6816 u116 116),(R u7 Z308 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5015 u106 106),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2078 u102 102),(R (R (R Z5547 u93 93) u106 106) u117 117),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3208 126),(R Z6074 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z487,(R Z4470 u102 102),Z6983,Z487⟩,⟨(R u121 Z1270 121),(R Z5263 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2401,(R (R Z5649 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3470,Z6264,Z3470,Z3470⟩⟩,⟨⟨Z653,Z4688,(R Z7285 u116 116),Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5368 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,(R Z5745 u102 102),Z2629,Z2629⟩,⟨Z3708,Z6448,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,Z6725,(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R Z4897 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5482 u27 27),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2946 57),Z5960,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4327 u27 27) u102 102),(R Z6856 u99 99),(R u7 Z337 7)⟩,⟨Z1124,(R Z5194 u93 93),Z1124,Z1124⟩,⟨Z2189,(R Z5572 u93 93),Z2189,Z2189⟩,⟨Z3320,Z6118,Z3320,Z3320⟩⟩,⟨⟨(R Z541 u79 79),(R Z4524 u102 102),Z7067,(R Z541 u79 79)⟩,⟨(R u92 Z1373 92),Z5289,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2449 u79 79),(R Z5670 u106 106),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3524,Z6316,Z3524,Z3524⟩⟩,⟨⟨(R Z702 u110 110),(R Z4741 u106 106),(R Z7421 u116 116),(R Z702 u110 110)⟩,⟨(R u65 Z1692 65),Z5394,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,(R Z5765 u106 106),Z2671,Z2671⟩,⟨Z3782,Z6502,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4081 u106 106),(R Z6757 u99 99),(R Z164 u20 20)⟩,⟨(R (R (R Z942 u20 20) u23 23) u27 27),Z4950,(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,⟨(R u7 Z1987 7),(R (R Z5504 u27 27) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z5996,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4364 u27 27),Z6884,(R u71 Z369 71)⟩,⟨Z1182,(R (R Z5218 u27 27) u117 117),Z1182,Z1182⟩,⟨(R u108 Z2285 108),(R Z5600 u102 102),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3355,Z6168,Z3355,Z3355⟩⟩,⟨⟨Z577,(R Z4565 u106 106),Z7147,Z577⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5314 u27 27),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2504 u110 110),(R Z5707 u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3591,Z6356,Z3591,Z3591⟩⟩,⟨⟨Z769,Z4793,(R (R Z7550 u99 99) u116 116),Z769⟩,⟨Z1754,(R (R (R Z5421 u27 27) u93 93) u106 106),Z1754,Z1754⟩,⟨(R u126 Z2809 126),(R Z5781 u106 106),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3823,(R Z6576 u99 99),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R Z6594 u116 116),(R u1 Z6 1)⟩,⟨Z775,(R (R Z4799 u27 27) u93 93),(R Z7615 u99 99),Z775⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5426 u27 27) u93 93),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2826,(R Z5786 u106 106),Z2826,Z2826⟩⟩,⟨⟨Z189,Z4099,Z6766,Z189⟩,⟨(R u84 Z950 84),(R Z4963 u27 27),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1996 7),(R (R Z5510 u93 93) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6006,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4376 u93 93),Z6889,(R u1 Z392 1)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5223 u93 93),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5605 u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3375,Z6178,Z3375,Z3375⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R Z4577 u106 106),(R Z7165 u116 116),(R u108 (R u92 Z582 92) 108)⟩,⟨Z1461,(R Z5324 u27 27),Z1461,Z1461⟩,⟨(R u57 Z2521 57),(R (R (R Z5713 u102 102) u106 106) u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3611,Z6370,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R (R Z6648 u99 99) u116 116),(R u65 Z26 65)⟩,⟨(R Z807 u79 79),Z4832,(R Z7774 u116 116),(R Z807 u79 79)⟩,⟨Z1825,(R (R Z5444 u27 27) u106 106),Z1825,Z1825⟩,⟨(R Z2874 u117 117),(R Z5831 u127 127),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z272,Z4246,(R Z6799 u99 99),Z272⟩,⟨Z1032,(R Z5004 u102 102),Z1032,Z1032⟩,⟨Z2048,(R (R Z5535 u93 93) u102 102),Z2048,Z2048⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6044,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z450,Z4424,Z6933,Z450⟩,⟨(R u84 Z1226 84),Z5250,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5628 u117 117),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3428,(R Z6226 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z618,Z4640,Z7222,Z618⟩,⟨Z1569,(R Z5352 u102 102),Z1569,Z1569⟩,⟨(R Z2607 u116 116),(R (R Z5734 u102 102) u117 117),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3656,Z6418,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3988,Z6708,(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R (R Z4867 u106 106) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R (R (R Z5469 u27 27) u106 106) u117 117),Z1879,Z1879⟩,⟨Z2920,(R (R Z5865 u117 117) u127 127),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z321 71),(R Z4300 u117 117),Z6823,(R u71 Z321 71)⟩,⟨Z1088,(R (R Z5020 u106 106) u127 127),Z1088,Z1088⟩,⟨(R u57 Z2091 57),(R Z5553 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6092,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u106 106),Z4486,Z7038,(R Z492 u106 106)⟩,⟨Z1288,(R Z5271 u106 106),Z1288,Z1288⟩,⟨Z2413,(R Z5657 u102 102),Z2413,Z2413⟩,⟨Z3491,(R Z6286 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z663,(R Z4706 u127 127),(R Z7325 u99 99),Z663⟩,⟨(R u92 Z1638 92),(R Z5374 u106 106),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2652,(R Z5750 u102 102),Z2652,Z2652⟩,⟨Z3742,(R Z6468 u99 99),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4046 u127 127),Z6740,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),Z4921,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u46 Z1926 46),(R (R Z5490 u27 27) u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2951 121),Z5970,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4342 u27 27),Z6862,(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5200,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),(R (R Z5580 u93 93) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3325,Z6136,Z3325,Z3325⟩⟩,⟨⟨Z548,(R Z4541 u102 102),Z7076,Z548⟩,⟨Z1385,(R Z5302 u127 127),Z1385,Z1385⟩,⟨Z2454,Z5690,Z2454,Z2454⟩,⟨Z3548,Z6328,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z713 7),Z4748,(R Z7469 u99 99),(R u7 Z713 7)⟩,⟨Z1712,Z5406,Z1712,Z1712⟩,⟨Z2680,(R (R Z5770 u106 106) u117 117),Z2680,Z2680⟩,⟨Z3793,Z6512,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R Z6604 u99 99),(R u1 Z14 1)⟩,⟨Z780,(R (R Z4803 u27 27) u106 106),Z7634,Z780⟩,⟨Z1779,(R (R (R Z5430 u27 27) u93 93) u127 127),Z1779,Z1779⟩,⟨Z2833,(R Z5798 u117 117),Z2833,Z2833⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4197 u93 93),Z6771,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z4975 u93 93) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2013 71),(R Z5514 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),Z6018,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4381 u93 93) u106 106),(R Z6894 u99 99),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R Z5230 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2295,(R Z5609 u106 106),Z2295,Z2295⟩,⟨Z3382,Z6186,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z587 108),(R Z4583 u106 106),Z7179,(R u108 Z587 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5334 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z5720 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,Z6382,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,Z6656,(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4839 u106 106),(R Z7800 u99 99),(R u1 Z817 1)⟩,⟨Z1834,(R (R Z5457 u27 27) u102 102),Z1834,Z1834⟩,⟨Z2878,Z5844,Z2878,Z2878⟩⟩,⟨⟨Z294,(R Z4256 u27 27),Z6806,Z294⟩,⟨(R Z1047 u23 23),(R (R Z5008 u102 102) u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2061,(R (R Z5539 u93 93) u102 102),Z2061,Z2061⟩,⟨(R u126 Z3197 126),Z6052,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z455,(R Z4432 u106 106),Z6940,Z455⟩,⟨Z1235,Z5256,Z1235,Z1235⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5639 u117 117),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3441,Z6236,Z3441,Z3441⟩⟩,⟨⟨Z625,Z4650,(R Z7265 u99 99),Z625⟩,⟨(R (R Z1600 u79 79) u93 93),Z5360,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2612 u116 116),(R Z5738 u102 102),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3668,Z6428,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4007 u102 102),Z6714,(R u65 Z62 65)⟩,⟨Z873,(R Z4882 u127 127),Z873,Z873⟩,⟨Z1893,(R Z5473 u27 27),Z1893,Z1893⟩,⟨(R Z2927 u116 116),(R Z5869 u117 117),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4314 u27 27) u93 93),(R Z6832 u99 99),(R u71 Z328 71)⟩,⟨Z1105,(R Z5035 u127 127),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R (R Z5562 u93 93) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3304 126),Z6102,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4510 u127 127),(R Z7046 u99 99),(R Z514 u27 27)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5275 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2423,(R Z5661 u102 102),Z2423,Z2423⟩,⟨Z3501,Z6296,Z3501,Z3501⟩⟩,⟨⟨Z681,(R (R Z4719 u117 117) u127 127),Z7398,Z681⟩,⟨(R u92 Z1649 92),(R (R Z5378 u106 106) u117 117),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z5758 u106 106),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3756,Z6484,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4062 u27 27),(R Z6746 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,Z4932,Z908,Z908⟩,⟨(R u46 Z1935 46),(R Z5496 u27 27),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2955 121),Z5978,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4350 u27 27),(R (R Z6867 u99 99) u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5208 u27 27) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2222 108),(R (R Z5585 u93 93) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3333,Z6148,Z3333,Z3333⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4547 u102 102),(R Z7093 u116 116),(R (R Z570 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5306 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u108 Z2485 108),(R Z5697 u127 127),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3563,(R Z6342 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z720 7),(R Z4773 u102 102),(R Z7510 u116 116),(R u7 Z720 7)⟩,⟨Z1724,(R Z5411 u127 127),Z1724,Z1724⟩,⟨(R Z2691 u20 20),(R Z5774 u106 106),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3800,Z6524,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z6622 u116 116),(R u1 Z18 1)⟩,⟨Z797,(R (R Z4815 u93 93) u102 102),(R Z7667 u99 99),Z797⟩,⟨Z1789,(R Z5435 u27 27),Z1789,Z1789⟩,⟨Z2842,(R Z5815 u127 127),Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4213 u106 106),Z6776,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1002 84),Z4983,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2024 u99 99),(R (R Z5520 u93 93) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z3058 121),Z6026,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4386 u93 93),(R Z6899 u116 116),(R u65 Z427 65)⟩,⟨Z1217,(R Z5236 u102 102),Z1217,Z1217⟩,⟨Z2310,(R (R Z5613 u106 106) u117 117),Z2310,Z2310⟩,⟨Z3388,Z6200,Z3388,Z3388⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),Z4602,Z7189,(R u108 (R u92 Z591 92) 108)⟩,⟨(R u126 Z1544 126),Z5340,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2564,(R Z5726 u102 102),Z2564,Z2564⟩,⟨Z3632,(R Z6396 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3935 u106 106),Z6672,(R u65 Z34 65)⟩,⟨(R u1 Z827 1),(R Z4853 u102 102),(R Z7815 u116 116),(R u1 Z827 1)⟩,⟨Z1857,(R (R Z5461 u27 27) u102 102),Z1857,Z1857⟩,⟨Z2897,Z5855,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z303 7),(R Z4272 u102 102),Z6812,(R u7 Z303 7)⟩,⟨(R Z1072 u117 117),(R Z5012 u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2074,(R (R Z5544 u93 93) u106 106),Z2074,Z2074⟩,⟨(R u126 Z3203 126),Z6060,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z472,(R Z4455 u117 117),Z6968,Z472⟩,⟨(R u57 Z1253 57),(R Z5260 u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5644,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3447,Z6250,Z3447,Z3447⟩⟩,⟨⟨(R Z650 u93 93),Z4674,(R Z7273 u99 99),(R Z650 u93 93)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5365 u102 102),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2620,(R (R Z5742 u102 102) u127 127),Z2620,Z2620⟩,⟨Z3690,(R Z6442 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4018,Z6722,(R u65 Z66 65)⟩,⟨(R Z885 u20 20),Z4892,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1908,(R Z5478 u27 27),Z1908,Z1908⟩,⟨(R u57 Z2939 57),Z5954,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R Z4320 u27 27),(R Z6849 u99 99),Z334⟩,⟨Z1119,(R Z5052 u117 117),Z1119,Z1119⟩,⟨(R u46 Z2141 46),(R (R Z5568 u93 93) u117 117),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3317,Z6112,Z3317,Z3317⟩⟩,⟨⟨Z529,(R Z4518 u102 102),Z7059,Z529⟩,⟨(R u92 Z1369 92),Z5286,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2429,(R Z5667 u106 106),Z2429,Z2429⟩,⟨Z3517,Z6304,Z3517,Z3517⟩⟩,⟨⟨Z695,(R Z4732 u127 127),Z7417,Z695⟩,⟨Z1659,Z5387,Z1659,Z1659⟩,⟨Z2667,(R Z5762 u106 106),Z2667,Z2667⟩,⟨Z3776,Z6492,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z156,Z4069,Z6752,Z156⟩,⟨Z917,Z4946,Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z5500 u27 27),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),Z5986,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4356 u27 27) u117 117),(R Z6876 u116 116),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5213 u27 27),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2274 108),Z5593,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3351,(R Z6162 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z574,(R Z4560 u106 106),Z7113,Z574⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5310,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u108 Z2497 108),(R (R Z5704 u117 117) u127 127),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3569,Z6350,Z3569,Z3569⟩⟩,⟨⟨Z758,(R Z4783 u127 127),Z7541,Z758⟩,⟨Z1734,(R Z5417 u127 127),Z1734,Z1734⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5778 u106 106) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3806,Z6532,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z6636 u99 99),(R u65 Z22 65)⟩,⟨Z801,(R (R Z4822 u93 93) u117 117),(R Z7710 u116 116),Z801⟩,⟨Z1819,(R (R Z5439 u27 27) u117 117),Z1819,Z1819⟩,⟨Z2857,(R Z5824 u117 117),Z2857,Z2857⟩⟩,⟨⟨Z267,Z4232,(R Z6786 u99 99),Z267⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4991 u102 102),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2036,(R Z5527 u93 93),Z2036,Z2036⟩,⟨Z3071,Z6034,Z3071,Z3071⟩⟩,⟨⟨Z436,(R (R Z4405 u93 93) u117 117),(R Z6910 u99 99),Z436⟩,⟨Z1222,(R Z5243 u117 117),Z1222,Z1222⟩,⟨(R Z2344 u110 110),(R Z5624 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3422,Z6212,Z3422,Z3422⟩⟩,⟨⟨Z603,Z4616,Z7201,Z603⟩,⟨Z1553,Z5347,Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5730 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,Z6406,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3974,Z6686,(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z4862 u106 106),(R (R Z7830 u99 99) u116 116),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z5465 u27 27) u106 106),Z1871,Z1871⟩,⟨(R (R Z2904 u54 54) u64 64),Z5860,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4276 u106 106),Z6817,(R u7 Z315 7)⟩,⟨Z1076,(R Z5016 u106 106),Z1076,Z1076⟩,⟨(R Z2079 u102 102),(R (R Z5548 u93 93) u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6076 u99 99),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4472 u102 102),(R Z6990 u116 116),(R Z488 u106 106)⟩,⟨(R u121 Z1271 121),(R Z5265 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2402,Z5650,Z2402,Z2402⟩,⟨Z3471,(R Z6268 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z654,(R Z4695 u117 117),(R Z7290 u116 116),Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5369 u102 102) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R (R Z5746 u102 102) u127 127),Z2632,Z2632⟩,⟨Z3713,Z6450,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4030,Z6728,(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R Z4898 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5483 u27 27),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2947 57),Z5962,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4328 u27 27) u102 102),Z6857,(R u7 Z338 7)⟩,⟨Z1125,Z5195,Z1125,Z1125⟩,⟨Z2200,(R (R Z5573 u93 93) u117 117),Z2200,Z2200⟩,⟨Z3321,Z6120,Z3321,Z3321⟩⟩,⟨⟨(R Z544 u79 79),(R Z4526 u102 102),Z7069,(R Z544 u79 79)⟩,⟨(R u92 Z1375 92),Z5290,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z5671 u106 106) u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3528,Z6318,Z3528,Z3528⟩⟩,⟨⟨(R Z703 u110 110),Z4742,(R Z7461 u99 99),(R Z703 u110 110)⟩,⟨(R u65 Z1694 65),Z5398,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,(R Z5766 u106 106),Z2672,Z2672⟩,⟨Z3783,Z6504,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4082 u106 106),Z6758,(R Z166 u20 20)⟩,⟨(R (R Z943 u23 23) u27 27),(R Z4951 u127 127),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u7 Z1990 7),(R (R (R Z5505 u27 27) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z5998,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4365 u27 27) u127 127),Z6885,(R u71 Z370 71)⟩,⟨Z1196,(R Z5219 u27 27),Z1196,Z1196⟩,⟨(R u108 Z2286 108),(R Z5601 u102 102),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3357,Z6170,Z3357,Z3357⟩⟩,⟨⟨(R u92 Z578 92),(R Z4566 u106 106),(R Z7150 u116 116),(R u92 Z578 92)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5316 u27 27) u102 102),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u57 Z2509 57),(R (R Z5709 u102 102) u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z6358,Z3593,Z3593⟩⟩,⟨⟨Z770,Z4794,Z7572,Z770⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5422 u27 27) u93 93),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u126 Z2813 126),(R (R Z5782 u106 106) u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3824,Z6580,Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40079 ok40079)
