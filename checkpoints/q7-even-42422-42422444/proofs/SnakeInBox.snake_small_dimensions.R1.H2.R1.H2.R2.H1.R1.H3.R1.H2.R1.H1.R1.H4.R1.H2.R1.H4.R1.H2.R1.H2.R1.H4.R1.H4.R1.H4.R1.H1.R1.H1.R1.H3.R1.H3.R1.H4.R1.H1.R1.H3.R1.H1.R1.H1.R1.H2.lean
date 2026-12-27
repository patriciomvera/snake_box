import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29445 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1080990363466727526) (lf 1071957876451164182) (lf 286725)) (node (lf 1400875) (lf 864785690750566444) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 136347495645242) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227913) (lf 1130493676758532122) (lf 3227913) (lf 3227913))) (node (node (lf 774704907278172292) (lf 1080947480969297944) (lf 999913472794427424) (lf 774704907278172292)) (node (lf 12148170915) (lf 1080958476085968940) (lf 12148170915) (lf 12148170915)) (node (lf 745549) (lf 1026926276613275712) (lf 745549) (lf 745549)) (node (lf 3391821) (lf 6493920521460625080328) (lf 3391821) (lf 3391821))) (node (node (lf 7896026202252887867526) (lf 774704903854850076) (lf 7305793463174249873470) (lf 7896026202252887867526)) (node (lf 1414164371814629402) (lf 1080962874132348980) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16577847527) (lf 131948912263244) (lf 16577847527) (lf 16577847527)) (node (lf 1035911486239457304) (lf 666609712812425228) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 3422871587) (lf 1008892084881031196) (lf 3422871587) (lf 3422871587)) (node (lf 1026930679425286276) (lf 1008906378532306998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1728691) (lf 1117024657037197402) (lf 1728691) (lf 1728691)) (node (lf 131950724382778) (lf 855765297221861396) (lf 131950724382778) (lf 131950724382778)))) (node (node (node (lf 1335443) (lf 702645109854011416) (lf 909811792090497050) (lf 1335443)) (node (lf 1351106279510458380) (lf 8412580083304722071596) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12470404365078690807826) (lf 131948912394298) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3260709) (lf 138001460477984) (lf 3260709) (lf 3260709))) (node (node (lf 14027202705) (lf 900803495471939608) (lf 828755801064947750) (lf 14027202705)) (node (lf 101716973625493) (lf 819754096684089396) (lf 101716973625493) (lf 101716973625493)) (node (lf 123160269340878) (lf 1080973869248512072) (lf 123160269340878) (lf 123160269340878)) (node (lf 3539301) (lf 7453160220494521352200) (lf 3539301) (lf 3539301))) (node (node (lf 12416393367) (lf 8855247889082935050268) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705591) (lf 1116991672091082804) (lf 69823216705591) (lf 69823216705591)) (node (lf 2040009) (lf 126452293746764) (lf 2040009) (lf 2040009)) (node (lf 1035913685262712860) (lf 7674521151578461880332) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 55528357404677) (lf 1026906483659063324) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120453701) (lf 1026920779055136822) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781975) (lf 9150621013826612281444) (lf 16577781975) (lf 16577781975)) (node (lf 109960491532360) (lf 909828289731313684) (lf 109960491532360) (lf 109960491532360)))) (node (node (node (lf 13221568645) (lf 8264916047727113371672) (lf 909817289648668704) (lf 13221568645)) (node (lf 16040452267) (lf 94564040409132) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248573974) (lf 963875879145537600) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3391797) (lf 1130507971215212582) (lf 3391797) (lf 3391797))) (node (node (lf 14161240211) (lf 9150548914451132366872) (lf 1071957877793341482) (lf 14161240211)) (node (lf 101717107859607) (lf 8265006135112823734324) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181492323) (lf 1117002666804461640) (lf 7181492323) (lf 7181492323)) (node (lf 3252619) (lf 999873890375434248) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 900805692213379100) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744825) (lf 8412580088802280210486) (lf 141300197744825) (lf 141300197744825)) (node (lf 1648386740300103782) (lf 8855446079352376918102) (lf 1648386740300103782) (lf 1648386740300103782)) (node (lf 1116987274916986924) (lf 828753600296828940) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 15369281669) (lf 1026906485403975708) (lf 15369281669) (lf 15369281669)) (node (lf 13490495625) (lf 1035933474257109050) (lf 13490495625) (lf 13490495625)) (node (lf 2056381) (lf 1117024657439916144) (lf 2056381) (lf 2056381)) (node (lf 123154631229516) (lf 747680004065984534) (lf 123154631229516) (lf 123154631229516)))) (node (node (node (lf 7379382255801213173892) (lf 7379517368183718068248) (lf 108863999754272) (lf 7379382255801213173892)) (node (lf 16174686381) (lf 94565114265644) (lf 16174686381) (lf 16174686381)) (node (lf 2040033) (lf 1008911876090445888) (lf 2040033) (lf 2040033)) (node (lf 3408193) (lf 138003608961118) (lf 3408193) (lf 3408193))) (node (node (lf 12147957909) (lf 9150611964845915668504) (lf 999903583229689918) (lf 12147957909)) (node (lf 101717107974297) (lf 1008905279020564532) (lf 101717107974297) (lf 101717107974297)) (node (lf 125909316706469) (lf 109959619362888) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539327) (lf 909828288926007304) (lf 3539327) (lf 3539327))) (node (node (lf 221207) (lf 8412580074508629049372) (lf 221207) (lf 221207)) (node (lf 14161584323) (lf 963870381587398710) (lf 14161584323) (lf 14161584323)) (node (lf 9445818464107209818288) (lf 1035951066443415642) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 1008906381418037302) (lf 8191246158425383026700) (lf 1008906381418037302) (lf 1008906381418037302))) (node (node (lf 1368229) (lf 7896017206044386557996) (lf 1368229) (lf 1368229)) (node (lf 42336231399437) (lf 123151745384506) (lf 42336231399437) (lf 42336231399437)) (node (lf 1157561459784024256) (lf 1130525561656688652) (lf 1157561459784024256) (lf 1157561459784024256)) (node (lf 126452897726554) (lf 7231871356900223533078) (lf 126452897726554) (lf 126452897726554))))) (node (node (node (node (lf 1161964990027153412) (lf 136348502524010) (lf 7674701301061115166742) (lf 1161964990027153412)) (node (lf 1342130966025822242) (lf 94564040261676) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 132506252353743) (lf 1080987063388209210) (lf 132506252353743) (lf 132506252353743)) (node (lf 3244301) (lf 138001058578458) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 864774696439644184) (lf 7305658340891777351716) (lf 1695889)) (node (lf 819754100241744018) (lf 1116987274044571692) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 630813) (lf 1080969471202246720) (lf 630813) (lf 630813)) (node (lf 3424599) (lf 7674512142180183867400) (lf 3424599) (lf 3424599))) (node (node (lf 18143619768341) (lf 8855211860285916020764) (lf 8191246185913173721150) (lf 18143619768341)) (node (lf 12953559213) (lf 8486511179185817124916) (lf 12953559213) (lf 12953559213)) (node (lf 15503777959) (lf 1035951066443415628) (lf 15503777959) (lf 15503777959)) (node (lf 83571944439832) (lf 7305577262904345001996) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 12013838499) (lf 1080949679992700956) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1080963973643976758) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147495) (lf 1026943867457142880) (lf 8121147495) (lf 8121147495)) (node (lf 9329164346) (lf 936830091722489876) (lf 9329164346) (lf 9329164346)))) (node (node (node (lf 872488965) (lf 8412417942723020161048) (lf 7453232287984164061210) (lf 872488965)) (node (lf 130303739076749) (lf 9150449846254446313516) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 131949851967546) (lf 14430134467) (lf 14430134467)) (node (lf 3227943) (lf 138003608223776) (lf 3227943) (lf 3227943))) (node (node (lf 3422724115) (lf 83568924131352) (lf 909828290939273254) (lf 3422724115)) (node (lf 828761849185206420) (lf 963869282075623476) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510338081) (lf 8265105225299742343240) (lf 6510338081) (lf 6510338081)) (node (lf 3391851) (lf 828747002958528520) (lf 3391851) (lf 3391851))) (node (node (lf 1269787) (lf 7379517370382741323804) (lf 1269787) (lf 1269787)) (node (lf 12886466742) (lf 100061598400566) (lf 12886466742) (lf 12886466742)) (node (lf 1630363545429098538) (lf 1117024657037197388) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1116978478555529244) (lf 828747003226963980) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 10773348923200854310916) (lf 1116978477548650524) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1477224663142154308) (lf 1035927978309894198) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2039929) (lf 125352782151780) (lf 2039929) (lf 2039929)) (node (lf 1008916276754251848) (lf 7674728321559367811092) (lf 1008916276754251848) (lf 1008916276754251848)))) (node (node (node (lf 11074183301) (lf 8855211858086892765208) (lf 882796790993436704) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 94565114150956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967038103) (lf 1035933474257207360) (lf 14967038103) (lf 14967038103)) (node (lf 3359031) (lf 1130525563401519142) (lf 3359031) (lf 3359031))) (node (node (lf 29138736029701) (lf 1080947480969560088) (lf 7674728333653995716650) (lf 29138736029701)) (node (lf 105015642742935) (lf 8855301945472603127860) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789603) (lf 1008916274808094792) (lf 15369789603) (lf 15369789603)) (node (lf 3449251) (lf 828753600028393480) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186389) (lf 1008892084880883740) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194305118384) (lf 9150449851752004452406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131957436039342) (lf 8855464093750886432854) (lf 131957436039342) (lf 131957436039342)) (node (lf 963869285364187188) (lf 7453250294686092181516) (lf 963869285364187188) (lf 963869285364187188))) (node (node (lf 8412526040113556504708) (lf 1035913684658733084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646729) (lf 109956263641146) (lf 1646729) (lf 1646729)) (node (lf 140754267504828) (lf 1130496974085505032) (lf 140754267504828) (lf 140754267504828)) (node (lf 136348502523980) (lf 882787994900365334) (lf 136348502523980) (lf 136348502523980)))) (node (node (node (lf 1663115) (lf 819738702179123224) (lf 130854232637472) (lf 1663115)) (node (lf 16174686353) (lf 8412724198492798189612) (lf 16174686353) (lf 16174686353)) (node (lf 2039961) (lf 1080969471202115648) (lf 2039961) (lf 2039961)) (node (lf 3547567) (lf 1130517869235929162) (lf 3547567) (lf 3547567))) (node (node (lf 12147925125) (lf 9150620972045170425880) (lf 936856486981271620) (lf 12147925125)) (node (lf 12416639129) (lf 1080962874132234292) (lf 12416639129) (lf 12416639129)) (node (lf 1062975421309026468) (lf 117653784674380) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 819738704125280280) (lf 7231979435594699227144) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 778263) (lf 864776898818342940) (lf 778263) (lf 778263)) (node (lf 15235342531) (lf 1035927976699068470) (lf 15235342531) (lf 15235342531)) (node (lf 811059) (lf 123153758814298) (lf 811059) (lf 811059)) (node (lf 1116992772206690358) (lf 7674521155976508391444) (lf 1116992772206690358) (lf 1116992772206690358))) (node (node (lf 1368201) (lf 810742499382820908) (lf 1368201) (lf 1368201)) (node (lf 12248998395249496195084) (lf 131948912148538) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3219847) (lf 1130493676490096662) (lf 3219847) (lf 3219847)) (node (lf 136348502523994) (lf 6494019608349008805910) (lf 136348502523994) (lf 136348502523994))))) (node (node (node (node (lf 1335429) (lf 1117024658043895920) (lf 8191237156723686408214) (lf 1335429)) (node (lf 95669055742090) (lf 1080958476085575724) (lf 95669055742090) (lf 95669055742090)) (node (lf 1080978823360086160) (lf 125351439925306) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3227925) (lf 1130517866014703642) (lf 3227925) (lf 3227925))) (node (node (lf 1695879) (lf 864774698452910104) (lf 936849888569327652) (lf 1695879)) (node (lf 169328347856916) (lf 819754093328646196) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701915) (lf 1080969472141819968) (lf 69825498701915) (lf 69825498701915)) (node (lf 3318163) (lf 675614713043927048) (lf 3318163) (lf 3318163))) (node (node (lf 1261025489527685140) (lf 810733698726395932) (lf 8191291226307494019142) (lf 1261025489527685140)) (node (lf 12684992669) (lf 1026919679543509044) (lf 12684992669) (lf 12684992669)) (node (lf 1974503) (lf 123153758814284) (lf 1974503) (lf 1974503)) (node (lf 900805696441352220) (lf 675616912067182604) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 15235080355) (lf 8265105201110486532124) (lf 15235080355) (lf 15235080355)) (node (lf 1468229559387750471) (lf 8486511180285328752694) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 8523800663) (lf 9150621011627589025888) (lf 8523800663) (lf 8523800663)) (node (lf 105562176700480) (lf 7674584206371291693076) (lf 105562176700480) (lf 105562176700480)))) (node (node (node (lf 1409392645) (lf 9150287705672744402968) (lf 909828290133966874) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 900814489514475564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14094467220) (lf 900825484630753344) (lf 14094467220) (lf 14094467220)) (node (lf 3195179) (lf 1130507971080994852) (lf 3195179) (lf 3195179))) (node (node (lf 10134659219) (lf 83569997873176) (lf 7674728331454972461094) (lf 10134659219)) (node (lf 34638307581975) (lf 1035926877187293236) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321425) (lf 8855401035659521736776) (lf 15101321425) (lf 15101321425)) (node (lf 3285391) (lf 747672307484590088) (lf 3285391) (lf 3285391))) (node (node (lf 50031738707987) (lf 8264961085922410414108) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 100062672142390) (lf 1581121) (lf 1581121)) (node (lf 15906676909) (lf 1026938369496268886) (lf 15906676909) (lf 15906676909)) (node (lf 94567328743468) (lf 747674506507845644) (lf 94567328743468) (lf 94567328743468))) (node (node (lf 15369281699) (lf 1008892085552283676) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614661) (lf 9150666024534118629430) (lf 114912455614661) (lf 114912455614661)) (node (lf 3080313) (lf 1080990361923174502) (lf 3080313) (lf 3080313)) (node (lf 109960223342664) (lf 8191291198819703324692) (lf 109960223342664) (lf 109960223342664)))) (node (node (node (lf 1237127) (lf 810731500911099928) (lf 999890383049900064) (lf 1237127)) (node (lf 1369155863667154988) (lf 8412679162496524402732) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1843415) (lf 105561572606016) (lf 1843415) (lf 1843415)) (node (lf 3522871) (lf 1130512369530224682) (lf 3522871) (lf 3522871))) (node (node (lf 99516071190675) (lf 8486511163792654336024) (lf 1071957878195994672) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 900818887560986676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 8855464086054305038408) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 7231889363602151653384) (lf 3187075) (lf 3187075))) (node (node (lf 103364630364308) (lf 1080949679992553500) (lf 103364630364308) (lf 103364630364308)) (node (lf 1153027620231119024) (lf 900819987072614454) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129856716849) (lf 1035945570495938646) (lf 62129856716849) (lf 62129856716849)) (node (lf 98965107064884) (lf 936849886958714892) (lf 98965107064884) (lf 98965107064884))) (node (node (lf 161635054706722) (lf 9150666010240467468316) (lf 161635054706722) (lf 161635054706722)) (node (lf 113263322349706) (lf 1026930672914726970) (lf 113263322349706) (lf 113263322349706)) (node (lf 1720444884563509310) (lf 1130517864806744072) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 1008923973335646294) (lf 999881586956828694) (lf 1008923973335646294) (lf 1008923973335646294)))) (node (node (node (lf 1207006483456303108) (lf 864774695634288664) (lf 1071961172301299744) (lf 1207006483456303108)) (node (lf 3691421747) (lf 1008900882987483180) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867253129368) (lf 1008911876761583680) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3162439) (lf 5534653800828964536328) (lf 3162439) (lf 3162439))) (node (node (lf 3691192343) (lf 83571340296216) (lf 999907981276201030) (lf 3691192343)) (node (lf 136902151184565) (lf 8265105214304626065460) (lf 136902151184565) (lf 136902151184565)) (node (lf 56631493189671) (lf 117654858416204) (lf 56631493189671) (lf 56631493189671)) (node (lf 83571944030232) (lf 8781505937789120135176) (lf 83571944030232) (lf 83571944030232))) (node (node (lf 53328528777241) (lf 8265042150715703230492) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505150531) (lf 100064014467126) (lf 55530505150531) (lf 55530505150531)) (node (lf 2023651) (lf 125352782102618) (lf 2023651) (lf 2023651)) (node (lf 109960491499578) (lf 828747003763834900) (lf 109960491499578) (lf 109960491499578))) (node (node (lf 12416491657) (lf 819749695282135084) (lf 12416491657) (lf 12416491657)) (node (lf 16040730831) (lf 1026938369496236090) (lf 16040730831) (lf 16040730831)) (node (lf 3318163) (lf 1130507970141470742) (lf 3318163) (lf 3318163)) (node (lf 1035951068658057312) (lf 7305703369191469744150) (lf 1035951068658057312) (lf 1035951068658057312))))) (node (node (node (node (lf 1597575) (lf 6346382606463792283672) (lf 101165404782618) (lf 1597575)) (node (lf 26941055131685) (lf 864785691555921964) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 126450951569466) (lf 1728595) (lf 1728595)) (node (lf 3277089) (lf 137999849668640) (lf 3277089) (lf 3277089))) (node (node (lf 11879456909) (lf 900803493458673688) (lf 7305793448880598712356) (lf 11879456909)) (node (lf 103915996995749) (lf 8486322028001467220020) (lf 103915996995749) (lf 103915996995749)) (node (lf 123710025162959) (lf 1008916274136842312) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391845) (lf 828744803935240200) (lf 3391845) (lf 3391845))) (node (node (lf 84122774184073) (lf 810733700873879580) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956091) (lf 1080962874132480052) (lf 69823350956091) (lf 69823350956091)) (node (lf 2040037) (lf 125352782102604) (lf 2040037) (lf 2040037)) (node (lf 963856091224653852) (lf 6493929530858903093260) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 1351717) (lf 8855401011470265925660) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1008906380545622070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986667575) (lf 9150666047623862812768) (lf 7986667575) (lf 7986667575)) (node (lf 1116998269764829248) (lf 828759098391920660) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 4630814725) (lf 7379472332187444281368) (lf 7453340374375221149722) (lf 4630814725)) (node (lf 12819243183) (lf 900814490588217388) (lf 12819243183) (lf 12819243183)) (node (lf 65426780905495) (lf 900825485704495168) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178801) (lf 1130517866685792292) (lf 3178801) (lf 3178801))) (node (node (lf 10403111059) (lf 963853889181499416) (lf 891813892698193962) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 7379562419573154644020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859683) (lf 1026930672914874440) (lf 1859683) (lf 1859683)) (node (lf 3457393) (lf 882780298318970888) (lf 3457393) (lf 3457393))) (node (node (lf 1286173) (lf 8855256896282189807644) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 864791189114060854) (lf 175926222913568) (lf 175926222913568)) (node (lf 69826572574827) (lf 1117010363385856086) (lf 69826572574827) (lf 69826572574827)) (node (lf 1035922481624170540) (lf 882782497342226444) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 11611185285) (lf 8486529180390187106332) (lf 11611185285) (lf 11611185285)) (node (lf 14027399367) (lf 105558217064506) (lf 14027399367) (lf 14027399367)) (node (lf 2105593) (lf 1117019159881777254) (lf 2105593) (lf 2105593)) (node (lf 109960223506504) (lf 7453178242589612261398) (lf 109960223506504) (lf 109960223506504)))) (node (node (node (lf 145137145552900) (lf 8486313005409049673752) (lf 891809487940616224) (lf 145137145552900)) (node (lf 12953460911) (lf 963864886713696300) (lf 12953460911) (lf 12953460911)) (node (lf 16711950551) (lf 963875880487796800) (lf 16711950551) (lf 16711950551)) (node (lf 3473723) (lf 1130507971886301232) (lf 3473723) (lf 3473723))) (node (node (lf 86321931657349) (lf 1008889887871205400) (lf 882809992917844030) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 9150485879449511854132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603336999258325028) (lf 8855473093253559795784) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3383707) (lf 7674638242969750470664) (lf 3383707) (lf 3383707))) (node (node (lf 270363) (lf 864776895462899740) (lf 270363) (lf 270363)) (node (lf 5570601027) (lf 900819988146356278) (lf 5570601027) (lf 5570601027)) (node (lf 16175194321) (lf 9150666042126304673878) (lf 16175194321) (lf 16175194321)) (node (lf 900819990092513334) (lf 7453340366678639755276) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 15503646887) (lf 810742494819418156) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 1117002666804314170) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018049) (lf 1130494775330652172) (lf 17249018049) (lf 17249018049)) (node (lf 1117010364392734806) (lf 828752501456273430) (lf 1117010364392734806) (lf 1117010364392734806)))) (node (node (node (lf 6346382602072256233604) (lf 1008889885857628184) (lf 936857579513495584) (lf 6346382602072256233604)) (node (lf 3691405347) (lf 1035922479409578028) (lf 3691405347) (lf 3691405347)) (node (lf 6107521051) (lf 8486529200181396406336) (lf 6107521051) (lf 6107521051)) (node (lf 3490121) (lf 5534689829625983565832) (lf 3490121) (lf 3490121))) (node (node (lf 100615582834835) (lf 774704901707366428) (lf 1071967774337515594) (lf 100615582834835)) (node (lf 16711688377) (lf 963869284760207412) (lf 16711688377) (lf 16711688377)) (node (lf 13208400242012121219110) (lf 123151745499212) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 1008889888475185176) (lf 8191246156226359771144) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 2617548835) (lf 9150485866255372320796) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 963870382929657910) (lf 13490495683) (lf 13490495683)) (node (lf 2056403) (lf 126452293746778) (lf 2056403) (lf 2056403)) (node (lf 123154631229498) (lf 7453178241490100633620) (lf 123154631229498) (lf 123154631229498))) (node (node (lf 1515697) (lf 819749697295401004) (lf 1515697) (lf 1515697)) (node (lf 16040714439) (lf 123151745499194) (lf 16040714439) (lf 16040714439)) (node (lf 3547567) (lf 1130517865746268182) (lf 3547567) (lf 3547567)) (node (lf 1080989264223535204) (lf 891813891356016662) (lf 1080989264223535204) (lf 1080989264223535204)))))) (node (node (node (node (node (lf 548869) (lf 1117019160485757030) (lf 7231979443291280621590) (lf 548869)) (node (lf 32438613270563) (lf 900814488306401324) (lf 32438613270563) (lf 32438613270563)) (node (lf 62128917192781) (lf 8456454202) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260681) (lf 1130494776270176282) (lf 3260681) (lf 3260681))) (node (node (lf 1187979) (lf 1116976278525132824) (lf 1071971067906097184) (lf 1187979)) (node (lf 12148170899) (lf 94566456573996) (lf 12148170899) (lf 12148170899)) (node (lf 745501) (lf 1035933474525855808) (lf 745501) (lf 745501)) (node (lf 3342673) (lf 828743704423596040) (lf 3342673) (lf 3342673))) (node (node (lf 963870386017198214) (lf 8264916049926136627228) (lf 7674728344649111994430) (lf 963870386017198214)) (node (lf 1414164371814563866) (lf 1116991671688183860) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16040911047) (lf 136347495645260) (lf 16040911047) (lf 16040911047)) (node (lf 83571944275992) (lf 6272559594774731063308) (lf 83571944275992) (lf 83571944275992))) (node (node (lf 6644097059) (lf 1026906483658948636) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 1026920777310224438) (lf 1630279) (lf 1630279)) (node (lf 1126035161941164210) (lf 131949851967578) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 136348502523962) (lf 882786895388737556) (lf 136348502523962) (lf 136348502523962)))) (node (node (node (lf 1597587) (lf 7895909108658213191704) (lf 936833390257373210) (lf 1597587)) (node (lf 95119232770189) (lf 8486367059599694495788) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761491) (lf 136347495776314) (lf 1761491) (lf 1761491)) (node (lf 3309861) (lf 138001997414432) (lf 3309861) (lf 3309861))) (node (node (lf 936845489248239752) (lf 8855337958876459368472) (lf 7453250308979743342630) (lf 936845489248239752)) (node (lf 103915996881045) (lf 864790088797077556) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967029966) (lf 1117002666804346952) (lf 14967029966) (lf 14967029966)) (node (lf 3359079) (lf 7674521149379438624776) (lf 3359079) (lf 3359079))) (node (node (lf 10268876937) (lf 810733703289798684) (lf 10268876937) (lf 10268876937)) (node (lf 8523341883) (lf 900819985864540214) (lf 8523341883) (lf 8523341883)) (node (lf 1117024664420122824) (lf 131948912394316) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 85771235967004) (lf 8781325796003048243212) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 55528894275589) (lf 1035913683048022044) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 1035927976967716918) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781943) (lf 1035953267077333092) (lf 16577781943) (lf 16577781943)) (node (lf 963880280480464968) (lf 936849887495585812) (lf 963880280480464968) (lf 963880280480464968)))) (node (node (node (lf 10000375941) (lf 8412490000317058220056) (lf 936838887815544864) (lf 10000375941)) (node (lf 12819226791) (lf 1008900880974053420) (lf 12819226791) (lf 12819226791)) (node (lf 14430134423) (lf 105559156686912) (lf 14430134423) (lf 14430134423)) (node (lf 3424565) (lf 1130512369261789222) (lf 3424565) (lf 3424565))) (node (node (lf 1220629) (lf 963853891597418520) (lf 7231979454286396899370) (lf 1220629)) (node (lf 105015642841255) (lf 8412580087702768582708) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181459523) (lf 109959619231816) (lf 7181459523) (lf 7181459523)) (node (lf 3375481) (lf 7231862342004387381256) (lf 3375481) (lf 3375481))) (node (node (lf 1946378253) (lf 85767007715356) (lf 1946378253) (lf 1946378253)) (node (lf 141300197744817) (lf 8486367065097252634678) (lf 141300197744817) (lf 141300197744817)) (node (lf 131957436235982) (lf 9150593984532266614870) (lf 131957436235982) (lf 131957436235982)) (node (lf 94567329153068) (lf 7305658327697637818380) (lf 94567329153068) (lf 94567329153068))) (node (node (lf 99517413499013) (lf 1035913683316555804) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712329) (lf 105560230330426) (lf 1712329) (lf 1712329)) (node (lf 2105581) (lf 1130485978969063432) (lf 2105581) (lf 2105581)) (node (lf 125353654517836) (lf 792716001010778134) (lf 125353654517836) (lf 125353654517836)))) (node (node (node (lf 1155211) (lf 819738700165857304) (lf 111063023042592) (lf 1155211)) (node (lf 132504104607917) (lf 1080958476085837868) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843353) (lf 1026926274868363328) (lf 1843353) (lf 1843353)) (node (lf 3440961) (lf 138004682702958) (lf 3440961) (lf 3440961))) (node (node (lf 99516339626117) (lf 1026904286380720152) (lf 1071961177267748926) (lf 99516339626117)) (node (lf 12953526455) (lf 1026919677798481972) (lf 12953526455) (lf 12953526455)) (node (lf 15906676933) (lf 9150666034429723279432) (lf 15906676933) (lf 15906676933)) (node (lf 702645113813434392) (lf 936849886690279432) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 516123) (lf 8486367050803601473564) (lf 516123) (lf 516123)) (node (lf 15235326147) (lf 100061598548022) (lf 15235326147) (lf 15235326147)) (node (lf 974947) (lf 123152416637018) (lf 974947) (lf 974947)) (node (lf 1035927978913873974) (lf 6124994653782087483412) (lf 1035927978913873974) (lf 1035927978913873974))) (node (node (lf 12416589991) (lf 810742496966901804) (lf 12416589991) (lf 12416589991)) (node (lf 5436448837) (lf 125351037075514) (lf 5436448837) (lf 5436448837)) (node (lf 3162371) (lf 1130507970007253012) (lf 3162371) (lf 3162371)) (node (lf 9060565082) (lf 7305658333195195957270) (lf 9060565082) (lf 9060565082))))) (node (node (node (node (lf 1106053) (lf 136348770959466) (lf 8191210135125922136086) (lf 1106053)) (node (lf 1342130966965354539) (lf 1008900880973905964) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 132506252353681) (lf 1117015860944044090) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293453) (lf 1130507970409906202) (lf 3293453) (lf 3293453))) (node (node (lf 1433739) (lf 7896071238244798824472) (lf 828755800930730020) (lf 1433739)) (node (lf 1482805) (lf 819754092120686644) (lf 1482805) (lf 1482805)) (node (lf 1567305452923486236) (lf 1116998268758081600) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3490135) (lf 8191020976244990836744) (lf 3490135) (lf 3490135))) (node (node (lf 13745439023113) (lf 9150359765465805717532) (lf 8191291221909447508030) (lf 13745439023113)) (node (lf 12953559197) (lf 8855446060660679245876) (lf 12953559197) (lf 12953559197)) (node (lf 9076870067985174806694) (lf 123152416637004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 819740903148535836) (lf 7453151215494289850380) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 15235063971) (lf 1116978477548535836) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 1116992771199811638) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121147479) (lf 8855464099248444571744) (lf 8121147479) (lf 8121147479)) (node (lf 900825487650652224) (lf 999880487445200916) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 1409359877) (lf 8486204919017992585240) (lf 7453250302382673575962) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 864785694911365164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728709) (lf 136347898544186) (lf 1728709) (lf 1728709)) (node (lf 3309863) (lf 138004682096672) (lf 3309863) (lf 3309863))) (node (node (lf 5570207763) (lf 1008889885857775640) (lf 999900283486847014) (lf 5570207763)) (node (lf 846776247694688404) (lf 98962086772788) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332689952801) (lf 8412679177889687191624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3441003) (lf 7453178234893030866952) (lf 3441003) (lf 3441003))) (node (node (lf 3959660571) (lf 819740899189112860) (lf 3959660571) (lf 3959660571)) (node (lf 12886466734) (lf 1008906378532044854) (lf 12886466734) (lf 12886466734)) (node (lf 1630361895557480490) (lf 131949851967564) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1116978478823964700) (lf 7010456379322219577356) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 10773348927599370608644) (lf 85770363420700) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1477220814650114056) (lf 1080963973644107830) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 25233924214) (lf 9150666049822886068324) (lf 25233924214) (lf 25233924214)) (node (lf 1008916277022687304) (lf 8191237155624174780436) (lf 1008916277022687304) (lf 1008916277022687304)))) (node (node (node (lf 13221666949) (lf 9150359763266782461976) (lf 891803990382395424) (lf 13221666949)) (node (lf 1450033) (lf 1116987273641558060) (lf 1450033) (lf 1450033)) (node (lf 14430036119) (lf 105560230428736) (lf 14430036119) (lf 14430036119)) (node (lf 3408183) (lf 138001058709546) (lf 3408183) (lf 3408183))) (node (node (lf 83417800140907063963435012) (lf 1116976278525394968) (lf 855785096081817648) (lf 83417800140907063963435012)) (node (lf 135802505322663) (lf 864790092957876276) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504007363) (lf 8855446071655795523656) (lf 15504007363) (lf 15504007363)) (node (lf 3473785) (lf 7231871349203642138632) (lf 3473785) (lf 3473785))) (node (node (lf 103914386186381) (lf 1026906483658801180) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545776) (lf 864791192469504054) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1080995317645164718) (lf 1026938371241181270) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1008905281637974068) (lf 855785093665898508) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 1368103) (lf 1080949679992946716) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 963880277192015930) (lf 1663051) (lf 1663051)) (node (lf 69826438225983) (lf 1130507969201946632) (lf 69826438225983) (lf 69826438225983)) (node (lf 136348770959436) (lf 891795194289324054) (lf 136348770959436) (lf 136348770959436)))) (node (node (node (lf 1155085) (lf 8855256894083166552088) (lf 882809985133166624) (lf 1155085)) (node (lf 132504104607889) (lf 1008900881645305900) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950537) (lf 1116998268757950528) (lf 16711950537) (lf 16711950537)) (node (lf 3178821) (lf 1130525565817438282) (lf 3178821) (lf 3178821))) (node (node (lf 6641530511650192507012) (lf 1035911485635477528) (lf 1071964475802632260) (lf 6641530511650192507012)) (node (lf 16711622839) (lf 1116991671688069172) (lf 16711622839) (lf 16711622839)) (node (lf 1892455) (lf 1008923970718318668) (lf 1892455) (lf 1892455)) (node (lf 83571943882776) (lf 7305766411889671651336) (lf 83571943882776) (lf 83571943882776))) (node (node (lf 778303) (lf 900805692481929244) (lf 778303) (lf 778303)) (node (lf 8338874188302428700867) (lf 100062672289846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 679987) (lf 125351439925338) (lf 679987) (lf 679987)) (node (lf 100064618856502) (lf 8191029990041315360788) (lf 100064618856502) (lf 100064618856502))) (node (node (lf 12416589989) (lf 819749694074175532) (lf 12416589989) (lf 12416589989)) (node (lf 14027448523) (lf 136347495530554) (lf 14027448523) (lf 14027448523)) (node (lf 3227907) (lf 1130494776001740822) (lf 3227907) (lf 3227907)) (node (lf 136348770959450) (lf 828755799991205910) (lf 136348770959450) (lf 136348770959450))))) (node (node (node (node (lf 1597573) (lf 1117024658312331376) (lf 7674737329858134196246) (lf 1597573)) (node (lf 94569476931722) (lf 1116987273641410604) (lf 94569476931722) (lf 94569476931722)) (node (lf 1080987069898670224) (lf 1080989262411497530) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3277077) (lf 1130525562596212762) (lf 3277077) (lf 3277077))) (node (node (lf 1695919) (lf 8855301930079440338968) (lf 1071957877390688292) (lf 1695919)) (node (lf 1387137825643986964) (lf 7896026217641687826484) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701911) (lf 1116998269160849472) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440993) (lf 6051207670890045292552) (lf 3440993) (lf 3440993))) (node (node (lf 1261021641035644936) (lf 7084360458003596869660) (lf 8781587036667273412678) (lf 1261021641035644936)) (node (lf 1564735) (lf 1035926877456089140) (lf 1564735) (lf 1564735)) (node (lf 2040039) (lf 125351439925324) (lf 2040039) (lf 2040039)) (node (lf 900805696709787676) (lf 6051207673089068548108) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 12013887651) (lf 8412679153700431380508) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 1008906379203444790) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523800631) (lf 1035951068054077536) (lf 8523800631) (lf 8523800631)) (node (lf 1008911878707740736) (lf 7305658332095684329492) (lf 1008911878707740736) (lf 1008911878707740736)))) (node (node (node (lf 2483134469) (lf 702645113209454616) (lf 936849887898239002) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 8265042159511796252716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 8265042170506912530496) (lf 1761367) (lf 1761367)) (node (lf 3244331) (lf 1130511269615927332) (lf 3244331) (lf 3244331))) (node (node (lf 10403094675) (lf 1080947480969445400) (lf 7674737338654227218470) (lf 10403094675)) (node (lf 65424633159703) (lf 1080962874132086836) (lf 65424633159703) (lf 65424633159703)) (node (lf 17248821471) (lf 9150548940839411433544) (lf 17248821471) (lf 17248821471)) (node (lf 3375473) (lf 792708304429383688) (lf 3375473) (lf 3375473))) (node (node (lf 10470252682) (lf 8412535038512355262492) (lf 10470252682) (lf 10470252682)) (node (lf 35738356162593) (lf 1080963973643714614) (lf 35738356162593) (lf 35738356162593)) (node (lf 131957302001836) (lf 1035945568885227606) (lf 131957302001836) (lf 131957302001836)) (node (lf 963864887317676076) (lf 765688905285763084) (lf 963864887317676076) (lf 963864887317676076))) (node (node (lf 99517413499043) (lf 8855446047466539712540) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 1080963974583681078) (lf 13490512069) (lf 13490512069)) (node (lf 17249018103) (lf 1117019159479009382) (lf 17249018103) (lf 17249018103)) (node (lf 109960491778120) (lf 693636808134836246) (lf 109960491778120) (lf 109960491778120)))) (node (node (node (lf 1368199) (lf 7896017195049270280216) (lf 891806189405683744) (lf 1368199)) (node (lf 167133284016172) (lf 8486466138791496826924) (lf 167133284016172) (lf 167133284016172)) (node (lf 1761481) (lf 963875879414054976) (lf 1761481) (lf 1761481)) (node (lf 3359035) (lf 1130514568553513002) (lf 3359035) (lf 3359035))) (node (node (lf 99516339626131) (lf 1008889886529028120) (lf 7305793455477668479024) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 8265042163909842763828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 55531981545509) (lf 9150611991234194735176) (lf 55531981545509) (lf 55531981545509)) (node (lf 3219847) (lf 7453250292487068925960) (lf 3219847) (lf 3219847))) (node (node (lf 103364630364300) (lf 1116978477548388380) (lf 103364630364300) (lf 103364630364300)) (node (lf 1153027620096901296) (lf 8265042165009354391606) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 202317723713616) (lf 1080981565830152278) (lf 202317723713616) (lf 202317723713616)) (node (lf 1116991672695062580) (lf 999900281742016524) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 161635054829607) (lf 1080949680932519964) (lf 161635054829607) (lf 161635054829607)) (node (lf 13826089098) (lf 1035937872303685690) (lf 13826089098) (lf 13826089098)) (node (lf 1720444884026638398) (lf 1130488178260787212) (lf 1720444884026638398) (lf 1720444884026638398)) (node (lf 1026938372113596502) (lf 1071939182068498454) (lf 1026938372113596502) (lf 1026938372113596502)))) (node (node (node (lf 1207006484530044932) (lf 900803493190123544) (lf 891820483057057824) (lf 1207006484530044932)) (node (lf 3959857203) (lf 8855464070661142249516) (lf 3959857203) (lf 3959857203)) (node (lf 6376087627) (lf 8855446067257749012544) (lf 6376087627) (lf 6376087627)) (node (lf 3211591) (lf 5682227753418909384712) (lf 3211591) (lf 3211591))) (node (node (lf 5838675991) (lf 9150666008041444212760) (lf 1071965575314260038) (lf 5838675991)) (node (lf 12416622745) (lf 8412679166894570913844) (lf 12416622745) (lf 12416622745)) (node (lf 65428391780391) (lf 1080981565829988428) (lf 65428391780391) (lf 65428391780391)) (node (lf 963853892201398296) (lf 7305793433487435923464) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 53330676293661) (lf 8412616103305648078876) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 8265105215404137693238) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023635) (lf 126450951569498) (lf 2023635) (lf 2023635)) (node (lf 117656804573242) (lf 7010456383720266088468) (lf 117656804573242) (lf 117656804573242))) (node (node (lf 1515685) (lf 7896026213243641315372) (lf 1515685) (lf 1515685)) (node (lf 13893198023) (lf 117654858416186) (lf 13893198023) (lf 13893198023)) (node (lf 3449251) (lf 1130511268676403222) (lf 3449251) (lf 3449251)) (node (lf 1080987064931844192) (lf 7674638250666331865110) (lf 1080987064931844192) (lf 1080987064931844192))))) (node (node (node (node (lf 1204363) (lf 6641530511643681980440) (lf 855768595756744730) (lf 1204363)) (node (lf 26941055131661) (lf 7896071249239915102252) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 1080990361923141690) (lf 6107619411) (lf 6107619411)) (node (lf 3178789) (lf 138000118136864) (lf 3178789) (lf 3178789))) (node (node (lf 14026940557) (lf 900803494398197784) (lf 7453367401470543560740) (lf 14026940557)) (node (lf 103915996995733) (lf 819754095341912116) (lf 103915996995733) (lf 103915996995733)) (node (lf 123160269340878) (lf 1026930672914759752) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424613) (lf 7010438362724686807048) (lf 3424613) (lf 3424613))) (node (node (lf 101715094462613) (lf 8264952078723155656732) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592311) (lf 98964503085108) (lf 4362592311) (lf 4362592311)) (node (lf 1876169) (lf 126450951569484) (lf 1876169) (lf 1876169)) (node (lf 85771235835932) (lf 828744804203675660) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 55528357404707) (lf 9150548916650155622428) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466157489772093574) (lf 8486529194683838267446) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712130791) (lf 1080987064327864416) (lf 16712130791) (lf 16712130791)) (node (lf 105562176995392) (lf 7674638249566820237332) (lf 105562176995392) (lf 105562176995392)))) (node (node (node (lf 9463472261) (lf 774702703892070424) (lf 8191210137324945391642) (lf 9463472261)) (node (lf 16040468655) (lf 9150485875051465343020) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672326) (lf 8855337980866691924032) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211569) (lf 1130525563267301412) (lf 3211569) (lf 3211569))) (node (node (lf 12013723795) (lf 8265105198911463276568) (lf 909828291207708714) (lf 12013723795)) (node (lf 105015777091751) (lf 864790089602433076) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913040483) (lf 1035937872303833160) (lf 6913040483) (lf 6913040483)) (node (lf 3482023) (lf 891787497707929608) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 9150404801462079504412) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421881) (lf 7896071254737473241142) (lf 106115691421881) (lf 106115691421881)) (node (lf 69826572574823) (lf 117656200626262) (lf 69826572574823) (lf 69826572574823)) (node (lf 94567328989228) (lf 891789696731185164) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 15369347237) (lf 1026906484061798428) (lf 15369347237) (lf 15369347237)) (node (lf 14027399365) (lf 963875879145439290) (lf 14027399365) (lf 14027399365)) (node (lf 2039993) (lf 1117024657037197418) (lf 2039993) (lf 2039993)) (node (lf 117656804573260) (lf 7674539171474529533974) (lf 117656804573260) (lf 117656804573260)))) (node (node (node (lf 145140366778372) (lf 8855247886883911794712) (lf 909823886718533664) (lf 145140366778372)) (node (lf 16174686383) (lf 1008900880974168108) (lf 16174686383) (lf 16174686383)) (node (lf 16711868617) (lf 8855401031261475225664) (lf 16711868617) (lf 16711868617)) (node (lf 3522875) (lf 138001461477438) (lf 3522875) (lf 3522875))) (node (node (lf 99516339658901) (lf 8486529178191163850776) (lf 891817192172601406) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 900818889976905780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603336999258325028) (lf 1035937873914544200) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408255) (lf 855785093397463048) (lf 3408255) (lf 3408255))) (node (node (lf 270359) (lf 7896071240443822080028) (lf 270359) (lf 270359)) (node (lf 5033746499) (lf 8855337975369133785142) (lf 5033746499) (lf 5033746499)) (node (lf 16175177937) (lf 1080981566769725526) (lf 16175177937) (lf 16175177937)) (node (lf 100064618446902) (lf 7453367388276404027404) (lf 100064618446902) (lf 100064618446902))) (node (node (lf 8486322024707295297670) (lf 7084360466799689891884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448843) (lf 109959619084346) (lf 5436448843) (lf 5436448843)) (node (lf 17248952545) (lf 1130496974353940492) (lf 17248952545) (lf 17248952545)) (node (lf 117656804900950) (lf 7674584207470803320854) (lf 117656804900950) (lf 117656804900950)))) (node (node (node (lf 702640716170477700) (lf 1026904284635545624) (lf 999907975236206624) (lf 702640716170477700)) (node (lf 3691405331) (lf 8855473077860397006892) (lf 3691405331) (lf 3691405331)) (node (lf 52232909840411) (lf 1026926275271098432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162443) (lf 5682263782215928414216) (lf 3162443) (lf 3162443))) (node (node (lf 118209782145171) (lf 7379472334386467536924) (lf 999913478834339920) (lf 118209782145171)) (node (lf 9150449853405433594008) (lf 1008905279020679220) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 13208400238163494748198) (lf 125351037190220) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 1008889888743620632) (lf 8191291192222633558024) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 2885984291) (lf 900805695837372444) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 8855401025763917086774) (lf 15369543875) (lf 15369543875)) (node (lf 2056371) (lf 131948912394330) (lf 2056371) (lf 2056371)) (node (lf 125353654517818) (lf 747678904554356756) (lf 125353654517818) (lf 125353654517818))) (node (node (lf 1450121) (lf 8855256905078282829868) (lf 1450121) (lf 1450121)) (node (lf 16040845519) (lf 125351037190202) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 1130525562327777302) (lf 3383707) (lf 3383707)) (node (lf 1117018061242564708) (lf 909828289865531414) (lf 1117018061242564708) (lf 1117018061242564708)))))) (node (node (node (node (node (lf 286739) (lf 126452897923174) (lf 7305766419586253045782) (lf 286739)) (node (lf 58827831877675) (lf 94563100737580) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192777) (lf 1026943867054456890) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293449) (lf 1130496975293464602) (lf 3293449) (lf 3293449))) (node (node (lf 1187975) (lf 83571339903000) (lf 1071978764487606304) (lf 1187975)) (node (lf 12282388643) (lf 9150666019036560490540) (lf 12282388643) (lf 12282388643)) (node (lf 794701) (lf 9150620994035402981440) (lf 794701) (lf 794701)) (node (lf 3162451) (lf 7231790284410349322248) (lf 3162451) (lf 3162451))) (node (node (lf 963870385950048390) (lf 8412490002516081475612) (lf 8191237178713918963774) (lf 963870385950048390)) (node (lf 1414162721943142426) (lf 98964502954036) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16040911015) (lf 8456454220) (lf 16040911015) (lf 16040911015)) (node (lf 1080947482513244184) (lf 828743704692031500) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 11208532131) (lf 1035913683047907356) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 1035927976699183158) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023543) (lf 136347898544218) (lf 2023543) (lf 2023543)) (node (lf 136348770959418) (lf 891794094777696276) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 1597603) (lf 702645110793535512) (lf 7453223280784909303834) (lf 1597603)) (node (lf 97318390243469) (lf 864785693569187884) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 8456585274) (lf 1728707) (lf 1728707)) (node (lf 3162407) (lf 138002265882656) (lf 3162407) (lf 3162407))) (node (node (lf 1543675923) (lf 9150485864056349065240) (lf 7305703377987562766374) (lf 1543675923)) (node (lf 846777897163571364) (lf 900818886352912436) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1843297) (lf 109959619117128) (lf 1843297) (lf 1843297)) (node (lf 3424615) (lf 8191029983444245594120) (lf 3424615) (lf 3424615))) (node (node (lf 12416393365) (lf 819740897981153308) (lf 12416393365) (lf 12416393365)) (node (lf 106115691372719) (lf 100060658876470) (lf 106115691372719) (lf 106115691372719)) (node (lf 61030076604459) (lf 136347495776332) (lf 61030076604459) (lf 61030076604459)) (node (lf 1080949681536499740) (lf 693631310576697356) (lf 1080949681536499740) (lf 1080949681536499740))) (node (node (lf 10773132750418740527108) (lf 85769021243420) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 8855473083357955145782) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577650871) (lf 1080989262411546724) (lf 16577650871) (lf 16577650871)) (node (lf 109960223211592) (lf 999900282278887444) (lf 109960223211592) (lf 109960223211592)))) (node (node (node (lf 11074117765) (lf 8486276976612030644248) (lf 101166210138144) (lf 11074117765)) (node (lf 16040452263) (lf 1026915279751970860) (lf 16040452263) (lf 16040452263)) (node (lf 14967038151) (lf 1008911876090331200) (lf 14967038151) (lf 14967038151)) (node (lf 3473717) (lf 1130514568285077542) (lf 3473717) (lf 3473717))) (node (node (lf 29138736029715) (lf 1008889885857890328) (lf 7453340383171314171946) (lf 29138736029715)) (node (lf 105015642841239) (lf 8486367063997741006900) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504023779) (lf 8412724213885960978504) (lf 15504023779) (lf 15504023779)) (node (lf 3408249) (lf 7305649318299359805448) (lf 3408249) (lf 3408249))) (node (node (lf 18143888187405) (lf 963856087936090140) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 864791191127326774) (lf 106115557171377) (lf 106115557171377)) (node (lf 131957436235950) (lf 8486529212276024311894) (lf 131957436235950) (lf 131957436235950)) (node (lf 819754097288069172) (lf 828755799320117260) (lf 819754097288069172) (lf 819754097288069172))) (node (node (lf 125906229502117) (lf 8855473069064303984668) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399305) (lf 1116998268757737530) (lf 14027399305) (lf 14027399305)) (node (lf 2105533) (lf 1130488177992351752) (lf 2105533) (lf 2105533)) (node (lf 9329000524) (lf 101165136347158) (lf 9329000524) (lf 9329000524)))) (node (node (node (lf 1269899) (lf 8412535036313332006936) (lf 114361557975072) (lf 1269899)) (node (lf 12953460881) (lf 1116987273641672748) (lf 12953460881) (lf 12953460881)) (node (lf 2040009) (lf 1035933474257322048) (lf 2040009) (lf 2040009)) (node (lf 3473729) (lf 1130514570432561222) (lf 3473729) (lf 3473729))) (node (node (lf 10537312389) (lf 1035911484293300248) (lf 891820490707484740) (lf 10537312389)) (node (lf 106115288719513) (lf 1035926877187440692) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906676901) (lf 1080973870188331080) (lf 15906676901) (lf 15906676901)) (node (lf 774702707851493400) (lf 999900281473581064) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 778267) (lf 864776897476165660) (lf 778267) (lf 778267)) (node (lf 13624729795) (lf 1008906378532192310) (lf 13624729795) (lf 13624729795)) (node (lf 974899) (lf 1080987063388209242) (lf 974899) (lf 974899)) (node (lf 100064887128118) (lf 828744804740546580) (lf 100064887128118) (lf 100064887128118))) (node (node (lf 1450151) (lf 8264952087519248678956) (lf 1450151) (lf 1450151)) (node (lf 44535388872717) (lf 126450682921018) (lf 44535388872717) (lf 44535388872717)) (node (lf 3187075) (lf 1130488178931875862) (lf 3187075) (lf 3187075)) (node (lf 9329000538) (lf 7674593214670058078230) (lf 9329000538) (lf 9329000538))))) (node (node (node (node (lf 1138821) (lf 9060728938) (lf 7305793441184017317910) (lf 1138821)) (node (lf 1342130966965346338) (lf 1035922479140782124) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1080987069898670280) (lf 123153758814266) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3178773) (lf 1130512368456482842) (lf 3178773) (lf 3178773))) (node (node (lf 1695883) (lf 8412580072309605793816) (lf 855785095276511268) (lf 1695883)) (node (lf 29140480991253) (lf 7084369478396991160372) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 105561572851776) (lf 1826911) (lf 1826911)) (node (lf 3178845) (lf 8781316786604770230280) (lf 3178845) (lf 3178845))) (node (node (lf 18143619768329) (lf 774704906270769180) (lf 8781587032269226901566) (lf 18143619768329)) (node (lf 12685058221) (lf 1008905281033994292) (lf 12685058221) (lf 12685058221)) (node (lf 16175128805) (lf 1080987063388209228) (lf 16175128805) (lf 16175128805)) (node (lf 819740903416971292) (lf 7674512144379207122956) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 11476983971) (lf 85770363306012) (lf 11476983971) (lf 11476983971)) (node (lf 1468220762355195970) (lf 100064014581814) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8121147447) (lf 1026943868799320160) (lf 8121147447) (lf 8121147447)) (node (lf 105562445021248) (lf 828752501322055700) (lf 105562445021248) (lf 105562445021248)))) (node (node (node (lf 2483101701) (lf 702645111867277336) (lf 7453277323980437848090) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 900814488574951468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728661) (lf 900825483691229248) (lf 1728661) (lf 1728661)) (node (lf 3326247) (lf 1130494776941264932) (lf 3326247) (lf 3326247))) (node (node (lf 1812127763) (lf 1026904284635693080) (lf 8781505954281794551846) (lf 1812127763)) (node (lf 846777897163456660) (lf 1008905279020417076) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6510223393) (lf 8486466154184659615816) (lf 6510223393) (lf 6510223393)) (node (lf 3457387) (lf 8191047997842755108872) (lf 3457387) (lf 3457387))) (node (node (lf 50031738724379) (lf 7896026204447548293148) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935550638) (lf 1026920777309962294) (lf 105565935550638) (lf 105565935550638)) (node (lf 16175177957) (lf 136347898544204) (lf 16175177957) (lf 16175177957)) (node (lf 900814492802809900) (lf 7231817308207136849932) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 11611185315) (lf 8412724189696705167388) (lf 11611185315) (lf 11611185315)) (node (lf 1477224663142154248) (lf 1116992771199942710) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 25233924214) (lf 1080989263351119972) (lf 25233924214) (lf 25233924214)) (node (lf 1026930675263766600) (lf 7674737328758622568468) (lf 1026930675263766600) (lf 1026930675263766600)))) (node (node (node (lf 13221798021) (lf 774702707247513624) (lf 909818389160312864) (lf 13221798021)) (node (lf 62126769446957) (lf 94566456328236) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976533143) (lf 1080969471202000960) (lf 122609976533143) (lf 122609976533143)) (node (lf 3424567) (lf 1130507971483648042) (lf 3424567) (lf 3424567))) (node (node (lf 10182728842672787832836) (lf 83571340165144) (lf 909828291610361904) (lf 10182728842672787832836)) (node (lf 135802505322647) (lf 900818886621462580) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007331) (lf 9150593976835685220424) (lf 15504007331) (lf 15504007331)) (node (lf 3506553) (lf 7305658325498614562824) (lf 3506553) (lf 3506553))) (node (node (lf 103914386137229) (lf 1035913683047759900) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 900819986133090358) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407076245678) (lf 1035945569153761366) (lf 131407076245678) (lf 131407076245678)) (node (lf 1026919680415924276) (lf 882806691430170636) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 56628540137507) (lf 1116978477548781596) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979623499) (lf 109957203165242) (lf 58829979623499) (lf 58829979623499)) (node (lf 1720444884563640414) (lf 1130512367248523272) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 9060728908) (lf 909809593067241494) (lf 9060728908) (lf 9060728908)))) (node (node (node (lf 42334217805837) (lf 9150404799263056248856) (lf 891817184522125344) (lf 42334217805837)) (node (lf 8855301943827497320592) (lf 8855446056262632734764) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711950489) (lf 105561572720704) (lf 16711950489) (lf 16711950489)) (node (lf 3227973) (lf 1130525566220091472) (lf 3227973) (lf 3227973))) (node (node (lf 1237015) (lf 1080947480969691160) (lf 909835988728627270) (lf 1237015)) (node (lf 12953526453) (lf 98964502839348) (lf 12953526453) (lf 12953526453)) (node (lf 61029808365639) (lf 1026938369496236108) (lf 61029808365639) (lf 61029808365639)) (node (lf 864774700399067160) (lf 7674701293364533772296) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 4362346521) (lf 7896107269240841109532) (lf 4362346521) (lf 4362346521)) (node (lf 1613893) (lf 1080963973643862070) (lf 1613893) (lf 1613893)) (node (lf 1666396739890462770) (lf 1080989262411497562) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 100064887291958) (lf 8781325800401094754324) (lf 100064887291958) (lf 100064887291958))) (node (node (lf 11879620745) (lf 7084369473998944649260) (lf 11879620745) (lf 11879620745)) (node (lf 14027448519) (lf 8456339514) (lf 14027448519) (lf 14027448519)) (node (lf 3252619) (lf 1130496975025029142) (lf 3252619) (lf 3252619)) (node (lf 9060728922) (lf 7453250300183650320406) (lf 9060728922) (lf 9060728922))))) (node (node (node (node (lf 1204359) (lf 136348502573176) (lf 8191246163922941165590) (lf 1204359)) (node (lf 95668988559498) (lf 94566456180780) (lf 95668988559498) (lf 95668988559498)) (node (lf 8855446076609906933904) (lf 1117018059967332410) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3424537) (lf 1130534358689366042) (lf 3424537) (lf 3424537))) (node (node (lf 927837190414745734) (lf 9150449835259330035736) (lf 7231979450987862016036) (lf 927837190414745734)) (node (lf 169328347742228) (lf 8264961099116549947444) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364451415) (lf 963880277192048712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 6124994647185017716744) (lf 3514795) (lf 3514795))) (node (node (lf 1261025489527685128) (lf 810733699934355484) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738356244535) (lf 8855473082258443518004) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892553) (lf 1080989262411497548) (lf 1892553) (lf 1892553)) (node (lf 85770967285788) (lf 6124994649384040972300) (lf 85770967285788) (lf 85770967285788))) (node (node (lf 15235113123) (lf 8486466129995403804700) (lf 15235113123) (lf 15235113123)) (node (lf 7896134315035445444742) (lf 8855446061760190873654) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986798679) (lf 1080987063388291168) (lf 7986798679) (lf 7986798679)) (node (lf 1035933476472012864) (lf 7674593213570546450452) (lf 1035933476472012864) (lf 1035933476472012864)))) (node (node (node (lf 4630618117) (lf 6641602569237720039448) (lf 999900282681540634) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 8412616112101741101100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 47834326425623) (lf 8412616123096857378880) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309867) (lf 1130512369127571492) (lf 3309867) (lf 3309867))) (node (node (lf 12013707411) (lf 1116976278525280280) (lf 8191246172719034187814) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1116991671687921716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17248821457) (lf 963880279876485192) (lf 17248821457) (lf 17248821457)) (node (lf 3408241) (lf 101164196823048) (lf 3408241) (lf 3408241))) (node (node (lf 85772310036618) (lf 8486322014807327686684) (lf 85772310036618) (lf 85772310036618)) (node (lf 175926223028272) (lf 1116992771199549494) (lf 175926223028272) (lf 175926223028272)) (node (lf 1957999) (lf 117654858448982) (lf 1957999) (lf 1957999)) (node (lf 1008900883591462956) (lf 101164465258508) (lf 1008900883591462956) (lf 1008900883591462956))) (node (node (lf 125906229436579) (lf 9150593952646429409308) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 1116992771602710582) (lf 13490512069) (lf 13490512069)) (node (lf 2040055) (lf 126452293779558) (lf 2040055) (lf 2040055)) (node (lf 1080973870792310856) (lf 828747003898052630) (lf 1080973870792310856) (lf 1080973870792310856)))) (node (node (node (lf 1630343) (lf 810731501850624024) (lf 909820588183601184) (lf 1630343)) (node (lf 167133284139057) (lf 963864885371519020) (lf 167133284139057) (lf 167133284139057)) (node (lf 2040023) (lf 8412679173491640680512) (lf 2040023) (lf 2040023)) (node (lf 3391803) (lf 1130517867088445482) (lf 3391803) (lf 3391803))) (node (node (lf 10537312403) (lf 8855446045267516456984) (lf 7674728336952530599984) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 8412616116499787612212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 195719848542276) (lf 1026930674659786824) (lf 195719848542276) (lf 195719848542276)) (node (lf 3416479) (lf 7231916385199915925512) (lf 3416479) (lf 3416479))) (node (node (lf 846763051944411276) (lf 85770363158556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4765294659) (lf 8412616117599299239990) (lf 4765294659) (lf 4765294659)) (node (lf 202317723713584) (lf 1117010363385987158) (lf 202317723713584) (lf 202317723713584)) (node (lf 98965107228724) (lf 1071957875780075532) (lf 98965107228724) (lf 98965107228724))) (node (node (lf 12282290339) (lf 1116978477951549468) (lf 12282290339) (lf 12282290339)) (node (lf 13624688778) (lf 109958276907066) (lf 13624688778) (lf 13624688778)) (node (lf 17249018097) (lf 137998104789004) (lf 17249018097) (lf 17249018097)) (node (lf 1035945571099918422) (lf 6272631657866327261206) (lf 1035945571099918422) (lf 1035945571099918422)))) (node (node (node (lf 95118293082253) (lf 83567984459800) (lf 936856480001851424) (lf 95118293082253)) (node (lf 3557187603) (lf 9150611975841031946284) (lf 3557187603) (lf 3557187603)) (node (lf 6376087579) (lf 9150593972437638709312) (lf 6376087579) (lf 6376087579)) (node (lf 3293511) (lf 630578716770140168) (lf 3293511) (lf 3293511))) (node (node (lf 47832447000599) (lf 1080947481909264408) (lf 936859785516154954) (lf 47832447000599)) (node (lf 16711622837) (lf 8486466143189543338036) (lf 16711622837) (lf 16711622837)) (node (lf 61029808136231) (lf 1117010363385823308) (lf 61029808136231) (lf 61029808136231)) (node (lf 83571944144920) (lf 8191237149027105013768) (lf 83571944144920) (lf 83571944144920))) (node (node (lf 53330676293657) (lf 8486403079600620503068) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530236715013) (lf 8412679167994082541622) (lf 55530236715013) (lf 55530236715013)) (node (lf 2023603) (lf 1080990361923141722) (lf 2023603) (lf 2023603)) (node (lf 9328869434) (lf 7231817312605183361044) (lf 9328869434) (lf 9328869434))) (node (node (lf 1351817) (lf 8264961094718503436332) (lf 1351817) (lf 1351817)) (node (lf 14966972619) (lf 1080981565829988410) (lf 14966972619) (lf 14966972619)) (node (lf 3482023) (lf 1130512368188047382) (lf 3482023) (lf 3482023)) (node (lf 1117015861950873696) (lf 855785094336987158) (lf 1117015861950873696) (lf 1117015861950873696))))) (node (node (node (node (lf 1335435) (lf 702645108646051864) (lf 882790193923620890) (lf 1335435)) (node (lf 24741897609229) (lf 864785692495446060) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 1117019159478976570) (lf 5839151171) (lf 5839151171)) (node (lf 3195173) (lf 138000520839200) (lf 3195173) (lf 3195173))) (node (node (lf 11879456905) (lf 8265042148516679974936) (lf 7674728330355460833316) (lf 11879456905)) (node (lf 99517816152213) (lf 8855256909476329340980) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034212566) (lf 1035937872303718472) (lf 15034212566) (lf 15034212566)) (node (lf 3457381) (lf 7231799291609604079624) (lf 3457381) (lf 3457381))) (node (node (lf 10268893333) (lf 8412526031313100505116) (lf 10268893333) (lf 10268893333)) (node (lf 69823350956087) (lf 9150666023434607001652) (lf 69823350956087) (lf 69823350956087)) (node (lf 2040049) (lf 1080990361923141708) (lf 2040049) (lf 2040049)) (node (lf 1008892087498440732) (lf 7010438364923710062604) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 55528894275619) (lf 963856090620674076) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489704943750) (lf 1026920777712959542) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712130775) (lf 1117015861346893920) (lf 16712130775) (lf 16712130775)) (node (lf 105562445430848) (lf 855785094202769428) (lf 105562445430848) (lf 105562445430848)))) (node (node (node (lf 10000343173) (lf 7895981166252251250712) (lf 8191291202118238208026) (lf 10000343173)) (node (lf 11745452199) (lf 900814491930394668) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672278) (lf 9150485886046581620800) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244337) (lf 1130496976098770982) (lf 3244337) (lf 3244337))) (node (node (lf 14161207443) (lf 8412679151501408124952) (lf 936849888971980842) (lf 14161207443)) (node (lf 105015777091735) (lf 7896071253637961613364) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181475939) (lf 109958277054536) (lf 7181475939) (lf 7181475939)) (node (lf 3359091) (lf 909801896485847048) (lf 3359091) (lf 3359091))) (node (node (lf 18143888236557) (lf 819740902544556060) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421873) (lf 864791190053584950) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826438324327) (lf 8412724221582542372950) (lf 69826438324327) (lf 69826438324327)) (node (lf 1080958477897957420) (lf 909804095509102604) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 12148056197) (lf 8855464061865049227292) (lf 12148056197) (lf 12148056197)) (node (lf 114912455598217) (lf 105559156588602) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105595) (lf 131949851967594) (lf 2105595) (lf 2105595)) (node (lf 9328869452) (lf 8191048005539336503318) (lf 9328869452) (lf 9328869452)))) (node (node (node (lf 145140366901257) (lf 819738698957897752) (lf 104465953177632) (lf 145140366901257)) (node (lf 132504104607919) (lf 1026915279752085548) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430052505) (lf 9150548936441364922432) (lf 14430052505) (lf 14430052505)) (node (lf 3350935) (lf 138001998348358) (lf 3350935) (lf 3350935))) (node (node (lf 10537345173) (lf 1026904285038542872) (lf 909831590682116158) (lf 10537345173)) (node (lf 106115288719541) (lf 963869282075770932) (lf 106115288719541) (lf 106115288719541)) (node (lf 195719848296484) (lf 1080973869248757832) (lf 195719848296484) (lf 195719848296484)) (node (lf 3441023) (lf 882806691161735176) (lf 3441023) (lf 3441023))) (node (node (lf 516129) (lf 864776896402423836) (lf 516129) (lf 516129)) (node (lf 13356277955) (lf 9150485880549023481910) (lf 13356277955) (lf 13356277955)) (node (lf 16175177905) (lf 1117010363788755030) (lf 16175177905) (lf 16175177905)) (node (lf 963870384875814966) (lf 7674728317161321299980) (lf 963870384875814966) (lf 963870384875814966))) (node (node (lf 11879637157) (lf 7379508371979579588652) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 117653516156986) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952513) (lf 1130507969470382092) (lf 17248952513) (lf 17248952513)) (node (lf 123154631229530) (lf 8191093041535610290198) (lf 123154631229530) (lf 123154631229530)))) (node (node (node (lf 774698310208405636) (lf 1035911484024504344) (lf 999910174259494944) (lf 774698310208405636)) (node (lf 3959840787) (lf 9150620983040286703660) (lf 3959840787) (lf 3959840787)) (node (lf 50033349713947) (lf 8855464081656258527296) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195211) (lf 666607513789169672) (lf 3195211) (lf 3195211))) (node (node (lf 819738705199775878) (lf 774704902915325980) (lf 1071971072872398928) (lf 819738705199775878)) (node (lf 32439015923739) (lf 1026919677798596660) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911075) (lf 126450683035724) (lf 16040911075) (lf 16040911075)) (node (lf 1026904286984699928) (lf 5534689831825006821388) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 3422855203) (lf 963856087936237596) (lf 3422855203) (lf 3422855203)) (node (lf 13490495621) (lf 9150548930943806783542) (lf 13490495621) (lf 13490495621)) (node (lf 1859795) (lf 136347495776346) (lf 1859795) (lf 1859795)) (node (lf 126452897726522) (lf 765693303332274196) (lf 126452897726522) (lf 126452897726522))) (node (node (lf 1515657) (lf 9150404810258172526636) (lf 1515657) (lf 1515657)) (node (lf 1712209) (lf 7114276922) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 1130534358420930582) (lf 3178761) (lf 3178761)) (node (lf 125353654730852) (lf 936849887629803542) (lf 125353654730852) (lf 125353654730852)))))) (node (node (node (node (node (lf 548899) (lf 131950724382826) (lf 7453340372176197894166) (lf 548899)) (node (lf 1342104577746755618) (lf 963864884029112364) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1513262256791060552) (lf 123152416636986) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 3195149) (lf 1130500273828397082) (lf 3195149) (lf 3195149))) (node (node (lf 1433745) (lf 7379562404179991855128) (lf 828753601907441700) (lf 1433745)) (node (lf 12282388627) (lf 1080958477025542188) (lf 12282388627) (lf 12282388627)) (node (lf 794653) (lf 1035933475868033088) (lf 794653) (lf 794653)) (node (lf 3359063) (lf 7305577260705321746440) (lf 3359063) (lf 3359063))) (node (node (lf 1253401) (lf 8486276978811053899804) (lf 7674737351848366751806) (lf 1253401)) (node (lf 12953559221) (lf 8412724202890844700724) (lf 12953559221) (lf 12953559221)) (node (lf 16577781959) (lf 1026943867054456908) (lf 16577781959) (lf 16577781959)) (node (lf 1116976279532273688) (lf 7010429357724455305228) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 11476967587) (lf 85769021128732) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 100062672404534) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523817079) (lf 8486529217773582450784) (lf 8523817079) (lf 8523817079)) (node (lf 9060728890) (lf 909808493555613716) (lf 9060728890) (lf 9060728890)))) (node (node (node (lf 7158066364012550996100) (lf 8264843990133075312664) (lf 828753601236353050) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 8855301941074556616748) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 1117024657037197370) (lf 1728659) (lf 1728659)) (node (lf 3211559) (lf 138002668584992) (lf 3211559) (lf 3211559))) (node (node (lf 1812111379) (lf 900803496814116888) (lf 891813892429758502) (lf 1812111379)) (node (lf 846777897163571348) (lf 98961147248692) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6510338129) (lf 963880277460566088) (lf 6510338129) (lf 6510338129)) (node (lf 3457383) (lf 693629111553441800) (lf 3457383) (lf 3457383))) (node (node (lf 828746454143238280) (lf 7084369465202851627036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565935550638) (lf 963870381587251254) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630363545429098570) (lf 8456585292) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1080949681804935196) (lf 6272586616372495335436) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 10773348927599370608674) (lf 1080949679992815644) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120437257) (lf 9150620988537844842550) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117028512710705334) (lf 1117018059967381604) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 109960491647048) (lf 7305793440084505690132) (lf 109960491647048) (lf 109960491647048)))) (node (node (node (lf 13221601413) (lf 774702705905336344) (lf 855775192826560544) (lf 13221601413)) (node (lf 16040583343) (lf 1035922479140929580) (lf 16040583343) (lf 16040583343)) (node (lf 16577716439) (lf 1026926274868248640) (lf 16577716439) (lf 16577716439)) (node (lf 3522869) (lf 1130517866820010022) (lf 3522869) (lf 3522869))) (node (node (lf 29139004497941) (lf 83569997987864) (lf 8781505956480817807402) (lf 29139004497941)) (node (lf 100617327796375) (lf 864790091615698996) (lf 100617327796375) (lf 100617327796375)) (node (lf 15369789635) (lf 8486511190180933402696) (lf 15369789635) (lf 15369789635)) (node (lf 3424633) (lf 7674584199774221926408) (lf 3424633) (lf 3424633))) (node (node (lf 86322065875085) (lf 85767947239452) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197695665) (lf 8855301946572114755638) (lf 141300197695665) (lf 141300197695665)) (node (lf 1080995317645164718) (lf 1026938369899003990) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 900818890580885556) (lf 7231889365801174908940) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 125906229436549) (lf 9150620974244193681436) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399305) (lf 105561572507706) (lf 14027399305) (lf 14027399305)) (node (lf 1941693) (lf 1130493675550572552) (lf 1941693) (lf 1941693)) (node (lf 131950724382796) (lf 855766396733489174) (lf 131950724382796) (lf 131950724382796)))) (node (node (node (lf 1400971) (lf 8486322012608304431128) (lf 122058139484192) (lf 1400971)) (node (lf 16174817457) (lf 94566456442924) (lf 16174817457) (lf 16174817457)) (node (lf 1646745) (lf 105560230543424) (lf 1646745) (lf 1646745)) (node (lf 3522881) (lf 1130517868967493702) (lf 3522881) (lf 3522881))) (node (node (lf 12147990677) (lf 8855473066865280729112) (lf 909834889216999492) (lf 12147990677)) (node (lf 136902151184567) (lf 98963160662068) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369543845) (lf 1117002667207360584) (lf 15369543845) (lf 15369543845)) (node (lf 810731504870522904) (lf 1071957875511640072) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 516119) (lf 8855301932278463594524) (lf 516119) (lf 516119)) (node (lf 14161600707) (lf 1026920777310109750) (lf 14161600707) (lf 14161600707)) (node (lf 811091) (lf 1117015860944044122) (lf 811091) (lf 811091)) (node (lf 1080963975187660854) (lf 7305586274501646270484) (lf 1080963975187660854) (lf 1080963975187660854))) (node (node (lf 1515687) (lf 8486313016404165951532) (lf 1515687) (lf 1515687)) (node (lf 5167947789) (lf 7114162234) (lf 5167947789) (lf 5167947789)) (node (lf 3195139) (lf 137998775877654) (lf 3195139) (lf 3195139)) (node (lf 131950724382810) (lf 8191102048734865047574) (lf 131950724382810) (lf 131950724382810))))) (node (node (node (node (lf 1204357) (lf 9329164394) (lf 7674728322658879438870) (lf 1204357)) (node (lf 783720904639398026) (lf 94565114003500) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322158224) (lf 1035953265466703930) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195157) (lf 1130514567479771162) (lf 3195157) (lf 3195157))) (node (node (lf 1433735) (lf 8486367048604578218008) (lf 909828290805055524) (lf 1433735)) (node (lf 169328347856932) (lf 7379517383576880857140) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690034775) (lf 9150666030031676768320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195229) (lf 5682272789415183171592) (lf 3195229) (lf 3195229))) (node (node (lf 18143619751945) (lf 6715425576528734748700) (lf 7674737355146901635140) (lf 18143619751945)) (node (lf 12685058205) (lf 8486529193584326639668) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 1117015860944044108) (lf 1892581) (lf 1892581)) (node (lf 85770967138332) (lf 8191020978444014092300) (lf 85770967138332) (lf 85770967138332))) (node (node (lf 12013854883) (lf 963856088204754972) (lf 12013854883) (lf 12013854883)) (node (lf 1468229558448218178) (lf 8412724203990356328502) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 8523800679) (lf 8855473106447699329120) (lf 8523800679) (lf 8523800679)) (node (lf 963875882433953856) (lf 7453223277486374420500) (lf 963875882433953856) (lf 963875882433953856)))) (node (node (node (lf 4630585349) (lf 8855139800492854706200) (lf 891813891624452122) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 7896107278036934131756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1613973) (lf 7896107289032050409536) (lf 1613973) (lf 1613973)) (node (lf 3162411) (lf 1130496975964553252) (lf 3162411) (lf 3162411))) (node (node (lf 5570256915) (lf 1035911484024651800) (lf 7305793449980110340134) (lf 5570256915)) (node (lf 1499191) (lf 1026919677798334516) (lf 1499191) (lf 1499191)) (node (lf 1585320401457250336) (lf 963880278534307912) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244399) (lf 738665108095631368) (lf 3244399) (lf 3244399))) (node (node (lf 6107389979) (lf 819740900128636956) (lf 6107389979) (lf 6107389979)) (node (lf 12819284142) (lf 1035927976698921014) (lf 12819284142) (lf 12819284142)) (node (lf 16175177901) (lf 1008923970718351446) (lf 16175177901) (lf 16175177901)) (node (lf 94567060308012) (lf 7305604284502109274124) (lf 94567060308012) (lf 94567060308012))) (node (node (lf 12148056227) (lf 8486511165991677591580) (lf 12148056227) (lf 12148056227)) (node (lf 1477224663142137864) (lf 100064014712886) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 25233924214) (lf 1117018060370149476) (lf 25233924214) (lf 25233924214)) (node (lf 1035937874518523976) (lf 8191246162823429537812) (lf 1035937874518523976) (lf 1035937874518523976)))) (node (node (node (lf 1122439) (lf 810731499703140376) (lf 936839987327189024) (lf 1122439)) (node (lf 167130062790700) (lf 963864884297777196) (lf 167130062790700) (lf 167130062790700)) (node (lf 9076798001593970114710) (lf 1116998268757835840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3506487) (lf 1130511270018580522) (lf 3506487) (lf 3506487))) (node (node (lf 10182836931262867980292) (lf 8412724187497681911832) (lf 936849889374634032) (lf 10182836931262867980292)) (node (lf 135801968320663) (lf 7896107282434980642868) (lf 135801968320663) (lf 135801968320663)) (node (lf 1035953273856082082) (lf 1008916276150272072) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539321) (lf 7674593206973476683784) (lf 3539321) (lf 3539321))) (node (node (lf 86321998758028) (lf 85769020981276) (lf 86321998758028) (lf 86321998758028)) (node (lf 1153027620231151792) (lf 7896107283534492270646) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1974385) (lf 8855473100950141190230) (lf 1974385) (lf 1974385)) (node (lf 1035926879402246196) (lf 909828289194442764) (lf 1035926879402246196) (lf 1035926879402246196))) (node (node (lf 161631833481250) (lf 85770363551772) (lf 161631833481250) (lf 161631833481250)) (node (lf 1486237360156401730) (lf 1008916274136809530) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1720444884563640382) (lf 1130514566271811592) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 117656804606038) (lf 936831191234117654) (lf 117656804606038) (lf 117656804606038)))) (node (node (node (lf 1206988891270258692) (lf 819738703521300504) (lf 909831583300042784) (lf 1206988891270258692)) (node (lf 1466419) (lf 9150593961442522431532) (lf 1466419) (lf 1466419)) (node (lf 16711753881) (lf 8412724209487914467392) (lf 16711753881) (lf 16711753881)) (node (lf 3293509) (lf 5460866824533992112136) (lf 3293509) (lf 3293509))) (node (node (lf 47830433718291) (lf 1116976278525526040) (lf 936857586492899398) (lf 47830433718291)) (node (lf 106115288703129) (lf 963869282344288308) (lf 106115288703129) (lf 106115288703129)) (node (lf 61029808365607) (lf 1035945568885194828) (lf 61029808365607) (lf 61029808365607)) (node (lf 900803497418096664) (lf 8191210127429340741640) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 35736342732825) (lf 900805693421453340) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530236715075) (lf 1116992771199696950) (lf 55530236715075) (lf 55530236715075)) (node (lf 2056439) (lf 1117018059967332442) (lf 2056439) (lf 2056439)) (node (lf 109960223064122) (lf 6272586620770541846548) (lf 109960223064122) (lf 109960223064122))) (node (node (lf 1450149) (lf 7379517379178834346028) (lf 1450149) (lf 1450149)) (node (lf 14966989007) (lf 117653784674362) (lf 14966989007) (lf 14966989007)) (node (lf 3293443) (lf 1130500273559961622) (lf 3293443) (lf 3293443)) (node (lf 1026943869403299936) (lf 828759098526138390) (lf 1026943869403299936) (lf 1026943869403299936))))) (node (node (node (node (lf 1335431) (lf 136348771008632) (lf 765696601867157530) (lf 1335431)) (node (lf 1417261) (lf 7379562415175108132908) (lf 1417261) (lf 1417261)) (node (lf 1080987069898621072) (lf 125352782102586) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3490073) (lf 137999715434528) (lf 3490073) (lf 3490073))) (node (node (lf 9731940489) (lf 864774699795087384) (lf 8781505953182282924068) (lf 9731940489)) (node (lf 101716973740181) (lf 8412535051706494795828) (lf 101716973740181) (lf 101716973740181)) (node (lf 8523604055) (lf 109957203198024) (lf 8523604055) (lf 8523604055)) (node (lf 3375461) (lf 6493929528659879837704) (lf 3375461) (lf 3375461))) (node (node (lf 1261025489527668744) (lf 7896017197248293535772) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4362592315) (lf 1035926878798266420) (lf 4362592315) (lf 4362592315)) (node (lf 1974501) (lf 1117018059967332428) (lf 1974501) (lf 1974501)) (node (lf 85771235721244) (lf 6272568601973985820684) (lf 85771235721244) (lf 85771235721244))) (node (node (lf 8338730055520019054755) (lf 963856089278496796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 9150593966940080570422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798647) (lf 1117015860944126048) (lf 7986798647) (lf 7986798647)) (node (lf 105562445267008) (lf 7453250299084138692628) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 2483200005) (lf 6715389545532692463640) (lf 7231979445490303877146) (lf 2483200005)) (node (lf 11879702699) (lf 8486403088396713525292) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 8486403099391829803072) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391789) (lf 1130514568150859812) (lf 3391789) (lf 3391789))) (node (node (lf 14161191059) (lf 83571340050456) (lf 828759099868315690) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 98964502691892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140752589668560) (lf 1008916274136957000) (lf 140752589668560) (lf 140752589668560)) (node (lf 3441009) (lf 855758700152094728) (lf 3441009) (lf 3441009))) (node (node (lf 10403070090) (lf 819740901202378780) (lf 10403070090) (lf 10403070090)) (node (lf 175926223028256) (lf 7379562420672666271798) (lf 175926223028256) (lf 175926223028256)) (node (lf 62129856929895) (lf 1080981565830021206) (lf 62129856929895) (lf 62129856929895)) (node (lf 1035922481355735084) (lf 855760899175350284) (lf 1035922481355735084) (lf 1035922481355735084))) (node (node (lf 12148121765) (lf 1008892086894460956) (lf 12148121765) (lf 12148121765)) (node (lf 14027399367) (lf 900825483422728250) (lf 14027399367) (lf 14027399367)) (node (lf 16712130745) (lf 9150666050922397696102) (lf 16712130745) (lf 16712130745)) (node (lf 1117002667811340360) (lf 7010456384819777716246) (lf 1117002667811340360) (lf 1117002667811340360)))) (node (node (node (lf 1122313) (lf 8412526029114077249560) (lf 101166881308704) (lf 1122313)) (node (lf 11879702701) (lf 8855401020266358947884) (lf 11879702701) (lf 11879702701)) (node (lf 1761433) (lf 8486466149786613104704) (lf 1761433) (lf 1761433)) (node (lf 3440955) (lf 1130525563669954602) (lf 3440955) (lf 3440955))) (node (node (lf 12147925139) (lf 9150593950447406153752) (lf 7674737344151785357360) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 8486403092794760036404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 195719848542244) (lf 1035937872572366920) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359103) (lf 7305703361494888349704) (lf 3359103) (lf 3359103))) (node (node (lf 103364630315148) (lf 7379562406379015110684) (lf 103364630315148) (lf 103364630315148)) (node (lf 5033730115) (lf 8486403093894271664182) (lf 5033730115) (lf 5033730115)) (node (lf 202317723467824) (lf 117656200757334) (lf 202317723467824) (lf 202317723467824)) (node (lf 864791193341919286) (lf 7231979437793722482700) (lf 864791193341919286) (lf 864791193341919286))) (node (node (lf 12282355879) (lf 6715425585324827770924) (lf 12282355879) (lf 12282355879)) (node (lf 113263322349706) (lf 1080973869248479290) (lf 113263322349706) (lf 113263322349706)) (node (lf 17249018081) (lf 1130493675819008012) (lf 17249018081) (lf 17249018081)) (node (lf 1080981567373705302) (lf 6493992586751244533782) (lf 1080981567373705302) (lf 1080981567373705302)))) (node (node (node (lf 95118293049477) (lf 963853888912834584) (lf 999906875724562464) (lf 95118293049477)) (node (lf 3959873587) (lf 1026915281496997932) (lf 3959873587) (lf 3959873587)) (node (lf 6107586587) (lf 1008911878103760960) (lf 6107586587) (lf 6107586587)) (node (lf 3457353) (lf 7231754255613330292744) (lf 3457353) (lf 3457353))) (node (node (lf 47832446984211) (lf 1116976278928293912) (lf 999910180299456586) (lf 47832446984211)) (node (lf 12953526425) (lf 9150548929844295155764) (lf 12953526425) (lf 12953526425)) (node (lf 13208400242012121219142) (lf 117656200593484) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 83572212580376) (lf 7674737322161552801800) (lf 83572212580376) (lf 83572212580376))) (node (node (lf 10625756967207516209176) (lf 900805694495195164) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11953832472922519257092) (lf 8486466144289054965814) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2056419) (lf 1117019159478976602) (lf 2056419) (lf 2056419)) (node (lf 123154362794042) (lf 7305604288900155785236) (lf 123154362794042) (lf 123154362794042))) (node (node (lf 12416589961) (lf 8412535047308448284716) (lf 12416589961) (lf 12416589961)) (node (lf 14966972615) (lf 117656200593466) (lf 14966972615) (lf 14966972615)) (node (lf 3514795) (lf 1130514567211335702) (lf 3514795) (lf 3514795)) (node (lf 123154363039840) (lf 882806692101259286) (lf 123154363039840) (lf 123154363039840))))) (node (node (node (node (lf 1597579) (lf 7379400274593406222360) (lf 891797393312579610) (lf 1597579)) (node (lf 26941055082509) (lf 8265006130714777223212) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 126452293746746) (lf 5839151123) (lf 5839151123)) (node (lf 3227941) (lf 16845832224) (lf 3227941) (lf 3227941))) (node (node (lf 14026940553) (lf 8486403077401597247512) (lf 7674737337554715590692) (lf 14026940553)) (node (lf 103916265447573) (lf 9150404814656219037748) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034212558) (lf 109958276939848) (lf 15034212558) (lf 15034212558)) (node (lf 3506533) (lf 7305586267904576503816) (lf 3506533) (lf 3506533))) (node (node (lf 10268893321) (lf 8486313007608072929308) (lf 10268893321) (lf 10268893321)) (node (lf 8523358271) (lf 1080962875072053300) (lf 8523358271) (lf 8523358271)) (node (lf 1974473) (lf 1117019159478976588) (lf 1974473) (lf 1974473)) (node (lf 1026906486007955484) (lf 7305586270103599759372) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 55528894341157) (lf 1008892084881145884) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 8855464076158700388406) (lf 1646665) (lf 1646665)) (node (lf 16712130743) (lf 8855473108646722584676) (lf 16712130743) (lf 16712130743)) (node (lf 109960223096904) (lf 891813891221798932) (lf 109960223096904) (lf 109960223096904)))) (node (node (node (lf 11074084997) (lf 774702704831594520) (lf 101166075904032) (lf 11074084997)) (node (lf 12819226795) (lf 963864884029259820) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419007622332438) (lf 900825487046672448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3375413) (lf 138001058676774) (lf 3375413) (lf 3375413))) (node (node (lf 12013756563) (lf 963853890255241240) (lf 999900283755282474) (lf 12013756563)) (node (lf 135802505339063) (lf 864790090541957172) (lf 135802505339063) (lf 135802505339063)) (node (lf 6778806339) (lf 1080973869248626760) (lf 6778806339) (lf 6778806339)) (node (lf 3391859) (lf 936823494652723208) (lf 3391859) (lf 3391859))) (node (node (lf 2214830107) (lf 864776894657544220) (lf 2214830107) (lf 2214830107)) (node (lf 106115691389105) (lf 8265006136212335362102) (lf 106115691389105) (lf 106115691389105)) (node (lf 1648379043718709350) (lf 8486511197877514797142) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 1116987274648551468) (lf 1071933684510359564) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 15369412773) (lf 9150611967044938924060) (lf 15369412773) (lf 15369412773)) (node (lf 1646789) (lf 1026926274868150330) (lf 1646789) (lf 1646789)) (node (lf 2056429) (lf 136347898544234) (lf 2056429) (lf 2056429)) (node (lf 123154362794060) (lf 738672804677025814) (lf 123154362794060) (lf 123154362794060)))) (node (node (node (lf 9731907717) (lf 7084369463003828371480) (lf 107764488110112) (lf 9731907717)) (node (lf 12953460909) (lf 1035922479141044268) (lf 12953460909) (lf 12953460909)) (node (lf 1843401) (lf 963875881829974080) (lf 1843401) (lf 1843401)) (node (lf 3375425) (lf 138002669437008) (lf 3375425) (lf 3375425))) (node (node (lf 99516071190661) (lf 8855464059666025971736) (lf 936853188446388286) (lf 99516071190661)) (node (lf 12416639157) (lf 98962086920244) (lf 12416639157) (lf 12416639157)) (node (lf 15369789637) (lf 1117002666804592712) (lf 15369789637) (lf 15369789637)) (node (lf 3473791) (lf 891813890416492552) (lf 3473791) (lf 3473791))) (node (node (lf 778273) (lf 8265006121918684200988) (lf 778273) (lf 778273)) (node (lf 13624713411) (lf 900819989488533558) (lf 13624713411) (lf 13624713411)) (node (lf 17248952529) (lf 1026943867054456922) (lf 17248952529) (lf 17248952529)) (node (lf 1008906381149601846) (lf 8781532961585907662860) (lf 1008906381149601846) (lf 1008906381149601846))) (node (node (lf 12416508069) (lf 810742496027377708) (lf 12416508069) (lf 12416508069)) (node (lf 5167996997) (lf 6040420410) (lf 5167996997) (lf 5167996997)) (node (lf 17248821441) (lf 1130512367516958732) (lf 17248821441) (lf 17248821441)) (node (lf 125353654517850) (lf 828753600967917590) (lf 125353654517850) (lf 125353654517850)))) (node (node (node (lf 774704907479523466) (lf 83569997725720) (lf 1071967769371164704) (lf 774704907479523466)) (node (lf 12282405043) (lf 1035922480751755308) (lf 12282405043) (lf 12282405043)) (node (lf 794715) (lf 9150611986836148224064) (lf 794715) (lf 794715)) (node (lf 3244363) (lf 6124985639985762959368) (lf 3244363) (lf 3244363))) (node (node (lf 963853893275631750) (lf 7895981168451274506268) (lf 1071978769453793374) (lf 963853893275631750)) (node (lf 1414164371814629418) (lf 98963160776756) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007367) (lf 7114276940) (lf 15504007367) (lf 15504007367)) (node (lf 1026904287253135384) (lf 5682263784414951669772) (lf 1026904287253135384) (lf 1026904287253135384))) (node (node (lf 2886000675) (lf 85767947386908) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 963870384271835190) (lf 15369543813) (lf 15369543813)) (node (lf 1859763) (lf 8456585306) (lf 1859763) (lf 1859763)) (node (lf 9329000506) (lf 101165002129428) (lf 9329000506) (lf 9329000506))) (node (node (lf 828759099600830600) (lf 819749698637578284) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 53331750395977) (lf 131948912263226) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211529) (lf 137999044313114) (lf 3211529) (lf 3211529)) (node (lf 126452897759334) (lf 999900282413105174) (lf 126452897759334) (lf 126452897759334)))))))
set_option maxRecDepth 524288 in
private def p29445 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c4288844d1ae519c66bd844da38e11ec7014391844645348c88e0f02ca39aa111c3f70899047e8c88dfd1bde1d0c2df85bd0aee15bc285811f0446018c1c882170432283433885610136470452f85250e7238da52fcd730a7e1abc2f68629238e380c23c8e44941b08642e085bd1c3a09341028c831ae604bc70081f306a51ce6022807c8ce346fc6d843918446047c3a1856f0aee142c8c88dfd1bde16fc2de83911c0605fc8e386250c4e17942f486390c6208242928e0f23821584708855123990e462df811f04461d0c2b785770a1637f46f785bd072215848dd86710e72154470e8e4702fe471c31385e90c6204bc10485391af11ce60318d7518360f4c04991c88ce347547344391823e088c3a1856f0aee142c6fe8def238246ec722817f238e189c2f486310412081c1c88539025e35e21c8ce45228e471a111c11f0e8615bc2bb850b232237f46f785c1234a054c338821b0446024c1c846719ba605646ea43918e72297c5068a79120e149409683d31c1d088e52f8a0d14f229fc29c91c8823f1d0c8c8811f025638140ac8e1a8257019c11f82110446469208fc5c10b7a047c11f832b065e0af41a9411f87221d0c2b785770a1646446fe8def0b8216fc71e8e05023e027c338812b03ea08b4717817903a218942f286391392376c10f82529393018c01d80788257387409589c30a72272270ecc1f0a723062338c0510b8219c4030811902a119c62e0803b007a055208fcdfd1ca20e443a1856f0aee142c0288def0b7e16f42b08e550aa235d460d8cd923920e840438e4f023e38721c8c7430ade15dc28591911bfa37bc2e085bf0b7a0e7c8eb91a51c560e446ed8e3d1c0a39442f88dc9078a158472a85511aea306c0968153138917c6014800300b607442fe80070bca19c41c74391a3220e7c3a1856f0aee142c6fe8def072247442f891db80d247661f583d2a3af0e7c3a1856f0aee142c8c88def1bfa0f248eb83910be247061f591c08be317c470691bb1cc917c68ec91c70c56000c2f88dcf0cea47128ecce0323763912001c6250c5617942f885fd0cea000a8ebc7430446018c2b785770a1646446fe8def1c7a39446e491d70136476404991c11ca60d6c1c786710cea17942f885fd0c56016c00081d0a3b346447028051012a0fbc72bc1651cad475e2df85bd0ac2475a111c063047e08441978223057a07fa8ebce051caa47562a88d75025e306a001c00300b5474e11f8e4aa3934644195832f06620abc12a86390bca18940e991c8a3a30e7c1e28390a39f18ac3488674872315bc2bb850b0b7e16f42b083912396471c31285e50c7247342a88e1102ca39b28e6cdb11836081412951cb9c0605947244391872215446d88d751836081412986390bca18948e391c9825e380a1c8ce471cce471c31585f10cea0e3c1c8835b086639a41fa84a2a38f05fc0e851c586b60e3a8e1c21700f9470603183d2a37f081460d51bd8b8216f42bd856f05ae0d4c19451bb8a4a30640978d72889b11342514e1d808201826f7cdef2322381c0ac8e1c9bdf37bc0ad8e1c8e87090c8cc47398e861cec29e8738a37301bc1278607236f1b4c31d51b5a36a384c0b48de4a36b05840b28dfa8007000c1c751b380c601f28d8c53d13cd46be70281611bd946b60f38e4a9c6738cc6e383a31c6946ae0c68214a3534514127407b80c601ea8cfd19f0c49469e3688624a33317042de832f23320caa8d2c5c10b7e08c411a8067047e061c10a51a38da219c28d0c0650265467e36885fca33b1b4c307519b8db21af28ccc2e306a538ae0338e2aa32f17c431551958db61aa636a86a89c5708fc1084dfd9c5605640ad8e151bfa46460329190a32705fc0e75191817204da8c7c1ef06a51ae6043832e8beb17d435c518d86a60caa8c5c1bf2295458e0328136a253161c8944651848e0caa2fcc5f90ca106468b18652831f063c0c88582a3130e0c25c850aa30f45bc8c2c5fb0dad460e2c485aaa303161c2e8515fa2be194a8bfc27322fb16bc148917b8d8a190636a86408be71b1c2f98663066917ee2fd86c30b5d45e62ca8389087545de13f82a6a2eb030c14851738b0e16ba8b8d13d004d197e2fd865ea2df164c2e8516d82ea0cda8b5c5fb0cbe0cda8b4c337056e459e32f86498db21922321c643066e17cc33151658dae458e36c863ea2c309c414851138a760e248894a4581ea0ada482ca69090a291230bc487120917de2fb8616a2bf1b64361515d8be6193415b46878db21a1a8add1590b0509ae364864284bb09ac12e8094a2b3008401184cea2af16648aac0f50879454e11e820e8cd70ddc004866b0da2178a8a8c5cd0aa6453e36b86d90d65105e36386c90d2510362068089082d453603483f306ca0f5a8a5c2ed22930c1c152514784a6451631286d10c71450e18485c8a28313fc2838582a27f02340488026a27b06240c58582a27701541f98394a2730f14030513787f602521e8c23b0a950d7e034835f07a10ef6027809f077a01821e8c3eb07a144d60e381b5004d44ce18885c8a2630c2c2e4512f8b5a135c896c6c50d331b5434c512b8b0e142c29a91298b5a173c36191278db21b5a892c58b0b5d448e2c685aea24310942138026a23f09342ab511d84ee0c5417f511b831a08f40ed511987fe445288bc401080a343a88ac3890751) (q (ReplayFast.packedGroup 6 0x297c182827704e637348c886d706322a6c6d881df141a0b6c5a24a9b8af615bc6e88a0d22960b5454d4dd18b8215ec5638b4505be0a926e6c2171c0a019c10982110022061c04382371c02381c10f807d1ba5297e52f8dcd03e638226e7c1e505a5373670082191c0e2c6e0fc8e0894bf0c4c52f8321062a32346e485c10b7a2c6a6e4c5c10b7a0d326e3c6470cd21b3c8914a5fa3220c4c36b831914bd370e2c3853e9b6346442e0857b0ade16f46d84a5fa32217042bd856f0b7a297c6d8c2d5069a2d1252fd1910b8216f452f8b45163707e41a74a5f8af615bc23c46d78af615bc5d782d508f3079c16d43038b8215ec180830304fa09dc13980cb175e2c6c16f82a708f2382c4e48a5e8197032c58986d71b8a38240fb81f11c0e08647004b139c1618968c881339be2056c71040cb9626382c71091911be204346cf80590bfa17fc36886d30c4a183c8c98e410196377410e821b1c62077472c40cb80ca2c646f180cb027204ca58cc0651631367e0328029005637746f18b198166051c09a4b1393921b5c52fc32b1c12283617182ed15351b5e4e4844d0dae0caa4e4c2470472047a36bd19108f217042bd856f1bde099c12c833f065e0a9c16b81d91632151458986398a7637f2317c27706420c022fdc6d90dae46022f8c273060217ec32945e59c0a1494707444d889a17922f6c3f101291796125811f0b8216f41a986508aef0af4197447d812e272223cc0b322c51136226824703050ace02882b2889b092c08f435f9c4a056c6fb42b3857a03f2129c44d1bca05646f342519c3605640ad8e05232237b2111c6d10c5d04be360862882571b04300411f8256047c3a191bd03e604ba0c1c4ef065504be1288223023e37f46f781fd025e45346fb8e371b9e05e401681830566094c29b85e4856718f42f686010c71060e10b82191c56394a097c1fd0446047c6fe8def0e8616fc2de85770ade142c23c812f1c6e38d46e384f506be158471c8551074a3364001851b0a4207440e98d9f1b6e060c159912e86bf371c71a91c106be375c71985f0825f37f408f822308f21d0c0bc847d1b9e04bc01685e583a218942f285fd0c7301640868e2488fb37f408f822308f2181c12885bf0b7a11f427a85370a7a373431c91db0ac118e631c88f488fb05e43a1856f0aee142c0e886250bca17f423e8dcd005a016431cc10d1c4511f631285e50c7201a423e91d91bfa37bc2df85bd0ac237442a88253239a085c7158dc888fb18942f285fd005a000c02c83a5021a476c71344799bee37a46e18df502f213d40e88003074a0e8c6fc835f1be509463a1856f044611e4194857b023e0b5c1288a0d08fa394a506c0690656024c11f83d70046458c8d7447d847e0caa23cc11f0e8611e423e8a0d1bd911f623c811f0e8611f2506c23f237a13be171832e88fb15ec2b7847d05ae474c197447d85c60cbc11f84ee88f31d0c08f91bd04a3047c3a182511bd6056c70c42519bde07cc08f847d043237a40ad8a0c844737f423c852504a2088c0958def02b611f410c8a0d83e6385a303c2f705d20ca22f4c28f0a7f45ec2d6447984a211e471584ef82b6386a23cc2230b8216fc23c81f3045911e68d2806304a208fc10a802122c611360ad81611bfd0946111812b1bfa047c6f782511bda019c11f82150042379c8b181591bc909462e085bf040214940bf81f31bd208b410c873904122a0c29d8631236e094a111c743023e46f2105c02b00b104ae3a18e190e86047c0ad8dea823f1d0c095811e825f391427a8e64823f047c8c88dfd0e8616fc2de844d044609440978e4500d2082c29b853d0a7e47642b043918da6181a105c7431bde37f41c887431bde16fc2de847904a618e42f2820b14c235ec8d291c10ac111e610c8e2d03e638fa1c8c5510a76391c8e091a51bb2086c541412f9bfa1d0c8c8811f0446094422683911bfa13d40bf8def1cca13bc23c8dfd0a6e14f42f491c1234a299c0978a148bd316fc2de85610a7f360c0978c2889df37f427a8def0b7e16f410d8ddf23821584733855109de14f41028c2889df35ec0978c2084a3380c70784f5229a3832111c44d2322047c6f787431bfa16fc2de852504a2380c27a8e0d0446384c23e82170432086c7008dd303e6011427784f30ac235ec6de84950896354a279c0630a7d13be2e085bd0a7609341a98c8c88fb05fc23cc2090c5e18c42f285e90c72189c8c982af06520cc412742519bfa113408f8def0e860c4c12881651c92088c72184ed0a4a11e42e085bf08fa066410c822d14c1082e317812f041509466fe844d0a4a047c6f7831309de0594128821908f211f66bf853b1af6147428b8d7d1ad6135c8c082fda24e1a5a128c4ef09e605fc29285c10b7e082431786310bca17a431c862723260abc194833104a214ec5418d7f184a08b40dd847d05fa06646d484d70ada466c34b444da322047c6fe87431c7a381427a8a0d1ca1047e8c88743023e11340958e05141b088c72b412b80ce08fc108812b0b8216fc2de81f503fa08b411f918c889b047c11191911bfa37bc3a1844d072214948e5873982fe471c338c2090c4e1b4c318444d8446464410b8219043611342a8867102ca057c6ff46719bc238ec7368063008a14fe04d807c889b088c8c883910a4a14fc35785ed0c5211348e38e48889b) (ReplayFast.packedGroup 6 0x84a1cbc055072d03f602880fc82070144081410580a20412030c04f00c101e6031807880ff018c03f410180a2040207fc05101fd04d60328134873301541cc439b80aa0e6a1cac0550729046e08d86709baf0d9489d4dd580a6446a6e8cdd120de056481c4dd38056183e10585ff0da6183c0664dd182c605748104dc9808601ea6e2c30904592c4e589813d02763c2a589cf3d02823e1a49fc333049d18c68db86308e8700ec04b807a873b018c8e1435180aa0e721a4c3510b8a0d2231cc53b1ae518ae8c98205235111368c9821b0899184e10f803300dd08c600482310c5517960279138877b01041de435f87ee142a15dc03b012e46ca129c0a107de0252122c925063a24fa09bc179039d04ce12c809480fb18e40998243065e0b2403e824504a62c4c1fa8136848b04cc3a1863880fb18e40998243065e0aec19585c10b7a0d4c12286390266090c19782c9047a04dc03e8b1307f637f2122c6390266090c19782c9047a46d412285e4826704cc31c8dc5023d0946358861280fb372403e82510a4a0d7a6e2c63902663712589d1911626056c0b48e289627379c0af8dfa826718e46e4857b0ade08e4195832f067e04cc16b46399b922c4c6e88dc90c7137468c8816702ba379a6e7c6910c56074209bc5c1026d17966e485e4826f01948d08137002a02cc04a809902ad37361c68b1ba34617f252fca5f1635372e17482d29b93372c6e4811f1b9237146e5cdc904720cac19f81591c3d37260b181591c4119f6369867c846f019c11b80949b8b091c8cc450585920cba1ebc06907ad09161fd824487a701a41fa83d2848b09142824db183f2398a6cfc02900e504ae0958632967b17f402d45e580fa179470a4b2981ce10c235fc6d50d7e15b2226c06f089a18aa52fca5f062a0c746014b1b967a31b41908bbc963304940a84a9b805a0162282c5050a99297e5c683191651272611c832e8c6b1a4431a480d81621b1a39dc09308291b1e028844901fd19b6360866c8ce302c4159423d80ce08f232fc2490671195611c832a8ca70c6419a463b8b8216fc11a8233046e0852314c6db0aef1b5432a44798c6a1136348860a8493060c331423d831a08f410a42318d2217ba0f8c3b90821077e8b5865283071b243634133a3223822065c273052101f603e80cb03e211348c88133232217042de81830aee08c42e0857b0ade16fc16d82d503ae46ac0ef82e3045a18a20c1c2310b8215ec2b785bf066218a412482db05aa075c8d5818284930cc423c8249184915de1a785768c7305746ff4629941e2a0c18c8a248c4b05fc33891928aef11e45e142318b8216fc033806304621cea226cdff03e2057470541f1819611320c1c1df0459032e03e857b0ade032c4e481f10aee4644407818306560b5c12f826703b22a042a2863914f115de03e81f101962724312825f04ce38ac5408e0503ca380c39c84eb0aed189603e80cb0c0f272419541f181962724541825f0655032e065857b0ade07c4705860704be11e40fc8dce8c0f07c470580cb0af615bc5418319064228944fc82e31b9d11e623c83150642323223ccbaf06322d120f8c1f903e1095619a865f0ca507c68c880cb0af615bc16a81f104be2a0c12a89f883e315ec2b782d5019607c45a28c8d04ab0c8472d41f18af615bc16a80cb1cb60c6418a8bae819715ec2b78c25141e097c12b8bc306562c6c8c881f905aa095203ec57b0ade032c612807d03e2272423c9191101e060c19582d704ce07646108c190aef151431c447983e201f40658e091bfe272430381f70aee189443f41f180fa032c0f88b1a84930c7459841dd83ba0b4a0f8cc250af615bc8c881f905aa2cc46e48249178501f60658c250af615bc226807d232218a40f88e590c7611e45e1463b8b8216f41a741f18b8216f40f8834f178518068bd828e83e318a48c88c250af615bc0f88479863a11e459841f1842e2a6c8c88df11c9a36c410c821b1c8238c46ee817f03e22c641068dcb1bc618cc6cf810b0d82180402c4629a32230942e0857b0ade16f41a582d5178609565988249863a396a03ece091c0e032c3bf8217101a021c1248e010432087c7028dd30426004403e424981961134703880d0efe085c0ef8a5f1c06024c7058e07184a3814124817f041a18cc31886c10da618a431d9193238e0c7427582550a9e150a406c0cb0efe085c1088e05043207cc70046259bca04346e2444d93924662065c57b0ade032c312880d2322203c22682d703ca37ba406c6251c111b5e2c884930ba1189606583039392060a065c80d019639640fc880d1cb5032e312880d1c1646446f882171536393436b83030ca61b6431f82190436377458c8de3014a032c506c273051d18964068625141936c60ef81e31c62086472c4625855e203c3124a9b80ca36c252fc18704252836157880d1c16203e4e4832e901b085c2e085bd0626297c50682af06420c54407880d191a2a6c7028213042200840c682371c060d2c15882f701fa379254dc80f042e464454d8db184262eb60109162953737b415891ad1c79283652f83130606194c36c86c3042e17042bd856f0b7a2a6c18c8a0d1b9a01948c882d5168a0d2c12c82111c952a6e52f83130dae46446e64a0d941a0b8c1758c8d22e6322a506cbaf168a0be48b98bac860715ec2b783030626))) (q (q (ReplayFast.packedGroup 6 0x3c1e13880c70521371e1388dc705253c0e031806502a93b4e19091289d571b143208a0c9d4308143b6c0670eda3a8409e81411ef93a863b6806300ce3c0c09d8f329cdb08142944a458b322912735c205079a43147f682b1214539a625e8205079a14aa733c30b1ca113f627e85829ccb17d42a94e63840a0c14294879d8d1e19623b6c06300ce01947939017028a3dba3abc79d0eda0c643ab479d862a0c843ce4e4f897a135a726ce4d1c9d041600d810508ae03f272cc58d1cb139367268f8102823cda72dd15d0db9393e727901a8bf317e415b4e59856e395e2d785f98bf21b3a72ac30b02a51a8e2c6827705221a8c15b4e538b1a09dc18a91689ca3018c03281529c1b0c247064e4f9ee605147954e4d827604f4783477589221dd20cac5630ace10ea0c9c193032a160a279c4f3062201ea725c1790bc53926835813d206d391e0bc81a49c8b0f641f28f589c87163c2e74e4187f20e6a71fc03f00c117ee2fd86c29c7b12f48974e3b89ba38e689685ac9c6f12f426d4e358aaa38ce2fa86ca9c632c6c8914e2f897613045ce4e2d805238a61ee8070817f02fc8b14e27873e103a712c5e70bfd388e02680269c43132c2d185829c3f022404385488c63093c31882069c3b02e40824445888a38061fb839a87e70fcc7004e1b9ed611147b3422784fe0c3c1534099844e02648d9426b84d6198a70cc2050a72431a70bc321230d38561fd83d09c2712ec26b4e1189f2383e34186969c1b097c1a94e0b836e0a92704c0e105de0a9a703c5d90b91381605981349c0714e42e74e0186ca0e5a2eac5d50b9137fe323828e9bf715fc2744df98d8a45ca6fbc2ef055937d618381bf055937ce2ed85c89be309c418e82b69bdf0c1c2e44ded84fe0aa26f5c307054d37a632b826b0195379e2ee826706a5379636285ae9bc703942184ddb8992131c0134dd98b5e2c6e12483369627039c155480d84e60c12369c1830d551b4612f834a8d6312f429543b386ba0ecc1ca4673808e01ea1c7c67302c20e3a339c6731f6e05a481d467382ce058c0b58fbc871f05940b1900a85b30e4433941f7871e2c6c02d412b817e04d201ac03507ca01ca08dc12b02361b4a0f5c0472365046e0f581f705b24084087810d20623de47dc811b02ba40e216cc12b03d607dc16c86b1101a1b4408d90f702be418a406c6b1020e203436846b183f23e84087906288f3133c2c141f782561ac409581eb013a07dc083803d1bb507de6ec81ed013a07dc6f18b1308f1378e083803b1bb70f2403044799e9e11e48474dd186d20d9c2c146d9861e0a92369c1f921750ede1db839a8d6307e4770469d83f63b820f5c1eb217607e4095433f82f22a6c8cf81ce847309fc15241eb8d3a04ac3588dd10da640c411c833f03d6409436c8a9a8da71b4c0ac90628da708e419f86d30bfa2a6c02c802f0056376a6f0c0510129377602191b29bb707ac84d842f1f1d0d161a285c88d6304ac6ee8ddb03f63b8419f82390d620c9a6efc00b00f51b460ac86d09bbb04ac16c8ddb9d5637660fb903085b3058c16c42258132011411291b28d3b04ac0fc90a884a708e4129420982f6082434e81a88d4f0d541c6412b82561a9c8664d9f81620412353c12b0d4e42ea364c247226d184630886088d4f04ac364903088f3087423c460f84e60bfa095c12b205a056482d460b87da0e521a0c3ed081d088e2af855b0b9104ae0fe8dd1025640ac76982231f2e046c0b08fec844740ac053802b20aa04ec087860e841b021c195417f86821722095c6a703fa374430586c91d5604ac0bf8313021e082c2fe91a70446073c8e3820d0b2e09dc18086570c9a056c15b46d98da617f236ac025070104ae7bc811b1f72043409581f32049182e30590208d4f1a9c81446c982b2182a358c2bd02c23a82305c6a702fe1ac43648f3d043600a410486350c16367c244806e8da705fc8d381cf055e0c9a364d0631ba21ac436486d50da63e1a36ac10702163f3483182bd020611240b2907c8d93374436490630da7046c368c1611f991b26358812b20820114353817f1ba23e1c053820b005617f42ff91a7044646740e78209055e085c06681390d7201e2360d13d039104ae10c812a8d7b0d6426a422f816203f2115c22f0b8e08aa358c6b11d791aee09c807a8d6307f483146ad804202ec15381c88d4f056482646a580860202095c17b005a0824095805888f300cc0bd806f08f208221b1c667066d0d861b183610b0508a6022822923651a8e324863e8d3b187c319469b8066087c8dc42d982b241ba168c2d10aea0b6234ad1cf071d17c62c685f08d231b2435246898d921a22326c6c90c99185636486148d031b2434d467b8daa1a0231bc6d50c6d17ae36085ea8c3f1b0430f46118d821842210c6d10841178e36885e28cd31b4433d46678cd2199a32dc6690cb5191e33486468d171a5434546798d2a19e2347c6bb0d591a3635d86a68cef1aec33b46858d761a722b6c6d90ad91a0e36c86a28cbb197434146238d22188a30cc6b10c3117be36985ee8bcf1b4c2f3461d8da618722b6c6bd0ad9122e346848a8bdf1a3c24544218d0a1082004c5ef001117ae2f580088bcf179c00445e38bc60022338c06722a50206031808087ab01a41ea41db80a6076a10ac0670429083e033820e8423019c108421380ce) (ReplayFast.packedGroup 6 0x17dc3978ef3024a1be408b81129de7016470d87f11d0a1cbc1cf8053009e3b2427a8ee720de3b8c1d091109c371cbc21780590e5e3a1470d839f012202140278ef31dba0e847868ee29de701643978e851c36446c3fa8051009e049437c8ef31d3a16c436685f7022f056c08b4ef3a2361cbc09280590df23a1470d87f50a2216c436685f7022e0244042839f082a0e847ca4e1b885e0e8c1d2839f0122021402a80510a22105470d900f024a1be40868f9a9d0b3bcc3978e8500b201540288fab024a3eb67fc815b20c13eae7d687ef0a2e1be41cf8091010a10547d78fab0fe53eb637c839f0122021402a80511f5a10547d783a7238d3ebe02a80512026043483c4fada2361fd428887f10b1212ec2d586c50d3240943df4ef7833e1cd618887349de73a1402c8055009e3bcc77b87ef06e61efa77bc055009e0e7c04880850a2e10543f98ef71f5710043df4e85885e1cbe02c839f00aa0064005872f1f563eb47428faf226f1efc1c084010a2e1fca7d7c72f00aa013c7438fab1f5a01447b38f85021a3a141cf801900160e0423186f10802145c3824fab80aa1cbc7d784b100b21cbc1fe839f0122021420a85110fe2446c3fa85890b561b2c36186770d0e0ea41b684310832108c8bc87d08e5f45741cf8fab22760e943974fab873e45741d183a51f5612c43974fb1844610427d5c45100a23ec47b58fab226e463604880850032002c20883810a1a118c84d515d809e014473c815b1cf918562d5856d0d8501661cf8091010a013c252856500b218542078e888c2b129430a5111885e3b72349c5b10e0d185602c911b0aca444425786930c2a045c0c1804f0b621c1c0928eb4a2230e7c048808500b2103c2b28f9580a2013c0ad8ea280b315941cf805100b210bc7ca83a31f3644ec7d4c15b201d3e6e217913b20e93e5604880552276127c8884f91890e1ca2786c51108293ab6320829480b315941cf8091010a015402c840f1f5901667568565073e006400583a322763ea402c83808e5f01447b4815b1f1101660298f9509a2139c7c8802d02f21cbc10b81a90c3e187431e85ff03f23e6c127805902ea3e22397c085001646cc786872f043e07e47cd472f890a1cba756c565073e02440428ead081e3e8a80fc42f1ec33fdc086905e9d5b10bc02a839f0aca44ec70dd0ef1bbf0e8c8744611873e44ea0a6c14d00f1159602a804f1d5a159476f9187231a159402780510186049c756804f00aa159476f80511ff2042c8ae45659d5a01540288565203e40522b2ce1b1d5a159404880550c22126c7d746bb810a377a308c3ff1d5a46e48de8107010a0154005802b014a407c83d86111ec21aec6e94611828a184280fce1b23413cbe797901f02823cea797c14502763cba2b2c125237910ee2b58565087546f670d839f223611c270dd1b9074e3ab402a8051237a386c21791c7a01a04348394e1ba37a46e475680512386043c0868e1aa38701540288fcb2383042c7c251bd88ae45728ddc5870b9946e602a8ead009e12b475d51b78032002c29683809d5b0e9475651b586324602756c09100a2013c24f8ea5235e058475651af802a458a8d6c08f06760cb28d5c29f0616037417d4f338c820a3a73dc4bb09a939ce79985b09cdf39cc73e8e6f027a39ea739ce731cea05047534e73828a04ec73951a989c60e028d2c04f00a23a640ad8eb4a3430244250461180e2184406641f7a30e3b7a003c007000207da8cfc4a11d81466e184826306a545761ff86f09d0b015474283a5074e3e9a742c055009e3a1c1d08e84a25b0144027915ca23716ec88d809108aa1194250912d23331ea423f87a4a25b44b402783a51dc946362178f9ea30f0e941d390e4a2d70e9487851698a6217228a3c6f9080a1c126ffcdff1c25446e048911b228d45767bf915d1d060144027916782123a628aec0511efe013c75a4f7f9efe04340878f649eff3dfc0858fc4a2a73a8c0848e88a28f16ec232913b21f5450e0869066a2770244042840ea273088c20a5137821604347c54e8b80a2013c7528ec102123a2a896c05521e1446e22a84a0a19b0c748b790c7866a431633386e0a1771ea437781750f151a2e086810f1ed1193e345864ea1470154028804f1ff23b7c0869060a1371c0437783890de537ee29881c51bf60a92847c05300a209fc16b507d80a2013c7fe8ee3021a4192837c091010a3d62001c00303a141ae0b0816322d1416e8b383368cff05e40e8403b8076025c030466d87b20f3c1bb866d0cfd0e5e89f8396a0ab0fe41cb450584861412826c089010e1532735c17516372c6c2d8470380a6014437a86eb0dd21c0c3788e6b0dc9410602880ff0036025281dc6c50d32135281cc08f002e083c029873f0ed220243e487e91cd61e0a81bc423205b16942c1502b8bbe450a814c4bd09a940961b984d4a04337f412385449bbb171c0a98ddd02a1405e14180d705553fb629b84c10a4d3ef618e83369f73011c0404fa18696092c2aa4f97a1d63b9c1d190f29f1f1a0435b4f87897a135c6ffcdff0d413e0603180670a6207141194f7d836e08aa7bcc1b705593d1610f8f449ee710042a94f71865e0d2a7b7c5190a653d662ac84148e37399c795871b09021c5a79ed1270b9d3cde7bf8f71027a3c12799c6c50c82032a795c48909061ef2785c6850c89)) (q (ReplayFast.packedGroup 6 0x1732018c39f0aca001402c8019001600c408484ab0df20e0422886f1213610042868704806300141d2839f0aca01640528609009e00c473a85bb03f23acc02780531d62021400c800b070246cc03d84d109ce085c09c8eaf006e05e40d4861b0c42187c8d382510c7a073c067824f055e0a2c19882fa8063001402c80a50c1200c41cf801900160e0426883a500a6013c75884e703f23abc7598179043e06a4397861a8acb118c22b85648f7f17cc2d845659d023a243df8e8d02d21592746ce81000a013c04887d1086e467a3dfc0051d023a34744839f0032002c25587d107121fc43df8401070214343f947bf9d023a2425587be9d130e7c744804f02b63afa746ce8d1d02056c3814e819d023a361cf8e8988c644ea740c00500b21824083815b1cf30e9401580a500a6413c0f9904302f22a6c2fe872fa34e392c1c381d08c1318248d244f38e5e0244042800b081e10442798df29c4f07240ff4dd3a1fe43dc29290be8d3710dc37946098c12014400283a520ca056c7fe4609873e0244042840f00a212c43048fc502be3ffa304c15b02d2419a097c21f02f21a6c03783310c12187c0978e47039e0a2c15782fa80df087c03746f58dc6120c37a47d7849a0ce235dc085001646ca002c05900aa00143eb80151ba604e471380590fae001435d8dd380aa01447e580a50186470c6e9400580b21f5c015805500a601440878e791d02056c0ae8ff91fc6404c255820b0bfa17fc2dd91a7233a033400280a9039e39643fa84630e0d12ae25284aa9d0301640a2813900aa0214028800b02b601ec78f4e7f89561c7273ec015029604d273cc15b00a201540af901509621842713c1351e5d1ffe25a85c88d7704e435d44ab895615923ebc04f00aa3aec027805500a2056c74f47378afa10c2399c42308611c0e02a804f024b3ae475f83a11d750166092834700b11136028804f1d3a0e8475143339c66154a0a6c4510e6504961cf8091010a0154029805100fa1cdc19983a7089a429c7c98fe32166412c0868fb1024a014c02a8ef503e605340fc86e521123d0c10f90a4889b0ccc017873700b21f5c38187ff096a057c03e808f00aa005400580171f0a418409285bb0b920a7c77a80eb029a07e409c91ab1e76416410782af089a414a3ffc0910e060214713470386660e9c39b870300b11f5e19983a70e6e01641cf8091010a0654381c05500a205a48094073843e01ca199c7370e06016402a90e51f4e1f5c3ff907300aa43942dd910f1f4e0494028900d091a043438384b70bbe176c0fc86ed0e121c148698551066644a23ffc055221e0494028900d1d0a12ac08686f88faf1c0c39b805500a24034839810d07fa43947d38125075216ec3eac6770e0e1df636585b08e6f016438183a300a21cdc0af8fc88e6f05a402c4703873e10bc3be805901220214028804f0e06118c22b840f1cfe39e473e8ef71d111c0e1cf8019001610bc1c080590efa024404280510e060e9428b84110e6d1c0e77d85bb073e1c0c238804f085e1df402c848d00a239e421b87d70bb61f5425b47d78f760e7c0488085009e10443eb84011d111c0e005839f00320e042718efb0b76013c217807d08561df402c848d0122023c042805500a21144227840f0b42169438182fb068a145c2a58e7f1d123a0474687ff0aa2200273fc051074a1cde0b48f688e070164246805500a20e7c00c800b0856113c2d285a10b0a15d40488085085e1144207838109ce3bec2dd877d011e005c15591ad060e0c3410785170a960f5c38190390b561b142bb87370ffe0e943458f888fff014c0278e7f09ea3a321a3c051009e057c0b48e90868b0d1c1a2477d885e01540288f6702b63e1239bc7370f2a1df43ff87631f2b081488e4f5d8a7613da786c53b063a390a77dc05900a210bc0b48f649d0f3a0c7cf83a51f451f5602780531cfe01547438019001615641c08e8d0a1a13d43ea4ef7895610dc3e84ef5802a002c186831101d5386e78584dc8e5f024404291b7082117ee2fd91728dfb14bc2e4414d810a002c0a6453f8b1a045e29f916080b3016402781170dfa12c47608051009e056c75246fd822e1cbc0278e1b0dfa3bec1d0842f1de91bf637e80589c37045c027805500b23be437ec09109cb1144251411780b21cbc1cf805500a2045c1d383a308a2118c23084e52026056c83c44e580fa015402884b1096a43c480a907b021a1c1c379858b0b561b1436186410d0e10ec27285c9053e0a4437344e5812202140cac55b0821045e02c846300b21cbc70d84b100aa045c217918721d1045e39780591c3612c42598ef7022e01f42288461085e1bcc383858b032a172414f86e722fe1baa0cac70700a23ea42c583a50b561b1436186990d0e065426a86fd09ca023c042800b002e14b429886f10e0a46cc372820f08023d74864821d21393bde02a842f1d093bce83283a520c13a1683983a520e9386e70d842f20ed386e028842f02b6404208bc42f00aa014408b83a5238d045e77b84b12022043483b40598e5e0164028911b00fa1fd47428e1b0fe20e242c487d10b561b1434c8117074a0e8c7798457203e1be2779c39f00a210bc09286f91de63bde807810d20e93bce0488085002a002c20a82230a2e0a7c3f7874b01d612ec77b84d8822f016488d87f51c361fc42c485ab0d9a) (ReplayFast.packedGroup 6 0x39fc7d4513b88c622da89cc4c1203d44de2d08582a2230db4887c0c3086143de87b898b090a26d287bc489090e343a864c31d22463a9c36184a9217f449c8b7509ba13612142438982a14b4294622848912bd4296242848712b1426e6838489135942268448d11091226da844c485090e263283acd8d090a3462839d07315c2122448d5073890a121c48a491d95c6122448e506f809a41660248430a0ab14f47d491951c8517ce2f985ac9c7338e4814505388fe2692821c53d0b1e173230ac2710c2940ee24985cca03f0e2480f85aea0731a0c361501f8d961a3427b501184e2165c2b6500f898214f4704500d84ce0d2a785cf0b05293fce8638e969fcb168c16b4fdd833e180630091229fb7147c56d4f819f022b2a7e1d1b113d13efe1fe85350ac13eee02280809f63067c7d7c271051d3eae0cf82949f53130429e85269f4f00143ac4f9b84c208b27c9c24b04593e0629e8ac480f7026c03d4f698b16317a1b1c3630dc13d9e0dd822c8c0309c430047d586121f527aec5b10d8a1904065829104e22cc24b9c12d12e539c673885ae9ceb39d48944f43a2f616c2790c5ab22e6162c2c68b7e9df705cc4164ef782de3a9a77ac2e305a11aae1848e068d031aac34090289d7b0c547184eb3800a1ee2757c0050f6d1e2e002878a9d5b05cc753c31d1c613a8e2eb85c88cbf197c2d74e978b260c742e74e938982162430a41918322183a747c31922e6457c3074dc39b86032a255c58909563fb2746ce790dfb1bf436e4e89a2ca173a740c6010b6139fe2c384aa9cfb1ad42a94e798b1e14ec2e64cd98a7214f466c4d8f8a7214f46c74e758a7214f458a4e719d5a1b12723c53d2251385e24a85fa9c23176c25b4017802e023c10a4e09871213da6fdc539014937d618c8c148fab097c11a4735873a3372397c53922511c0e34786df0b9d1bf60c191728de314ec72146e5800a1d1a35dc587225d1ab600287108d3714e47694693864218bc338c6290b9d19b658a853d163d18f62b582908c3f164c70b461d81621ab2308c58f1eb901ce1ab866c806700cc0394609805a391a2f2c5dd233515961838e088a8b0c748b7454385da37d2286c30d1f0113ce02281c8896b13d400144b3810e0224107802507ad12be125834e89571b4c2d7444d8b020b5a003c09b00fd000e003800288730fec24f44178b2a162c2c88db8881f384c26b84bd1a350f061ce8cdb0a6e33821cec53b0a72335a1c3c4cd004d02962c380a4870b0d7430543478bba158219fc50320a90c9e04f85e4831b063433840c18182458a127c30d1bf5082e18885db0df906562a180930a89053629d85cf0dba193434882b50ad213e2097c4bb1c2614ec708406f80820f0403040598b1212ec81d85ac806313d40e8400580a2013c0188005025e01647488051073e024404283a5081e3f3a02cc12f006218240028059029a0e7c08783a500560144048808500a60064005840f049e3f941c084d109ce07e47ed8ff302f22a6c2ff83910c3a01bc0d4839d1e410536027803100a205340978005032a093c75184ab073e00640059136832b01f41cf8091010a44e20a6c609025e01440278031000a01641cf8091010a05347488195081e3a8a0cac04f006201443048059095607cc74981f91d2e06547388e7d0d763a3c188813b0e3906562558059028a087c39a8e7e829b0144061802b074a18440f98fdb1f9e1a2c54d85fd0bfe0e4420b91a700a2014c7f2817903a20e1c0378f211cfa3eec0538e4a80df0514037412f806218240028059073e0534105812f096a01f40488085032a1722097c3a3005612c41cf808f00a60144097810f02ba057c8058fe703e60cec1938fdd055e0cfa097c05100fa023c02980151f923f047e884f30b7607e40f9816502d63c447e18fbf1f663f1c19d8327026a0abc09c833f020e04ba105c051009e00c40a684b1068d05360188005073e0064005824f23520144018804f041601f400a84390b92053418881351d220564747414d8062082c0028051009e18242dd805908c607e474b80531d2a07cc7498179006e1aec738821f0e7e1b941c2814c8873013c02884b3068f0d1c752438587120e142c581d10b56189c36186cd0bce1a1c2fb80ab022a057c21e420b800a00c4028860900b2030c1d285bb1f9e1a2c231820b0e0d105e0fc8ff2841700c40288005074a014c7f280590056182410585fd03e6469c7ed8179067e07442c6838709e216ac2f186c5015602a435f424f80a211341d183a5201d00c600280550062105c1d1824f02b63a12127c56500b2105c08580050062030c1cf84390e66093a21cc417000a0e8c01884b102b605a483b441780b2001430485650062105c084843908a21c0c048804f003212c476084370f9e46bc753847b07ae3af221cc5bb073e10e42384417806215940028059073e105c127843981861cca127c24f08e1105e2b28609082e16ec38344178aca00c4002805901860e7c02a805308a21bcc84d8437087210c42d585730afa1b0c28591270a6a1734384403182b618242dd856500b200c4286836d082e1f541d7441780b2001430480310a1a0e7c73c841708a2463220bc0590c121594018850d0b7612bc20b8692895f1be40b484ae8a1b0e7c0618091010a013c0858ebf081e12c40b48e8a849f1a6c88d40a5a30a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea2977c277062a0ad2976d21f0332080411652eb8b0610b415552e984960d2a39bc5310e6e13a2973c193042908c60bc8231026d04be2c7812e81b70c3c06d5251860e4942972c5df096d41ae0ac906a8d2b13d434a8030a5c700f403052e18d321372705c30d1c1548f612e923d0b8e158296fc19909b94b7613992db818e45f296cc93725af12245b552d5892245ba07cc0f905ad190e13983190c854b4e1858de6a5a30c6455241e383c60b6a967c57f0ae20b52955c30b02ad4a9618c885ca50b0dfc9554d67850e458a6a1cd43254a359a86bd0d7192510a6214836a882f105c9425167a09a1582069c1c701a53dfe13f8e209d130c647448a0c9d073dfc75a91671d054b361e69054a597086419a50b7a16e2fe42408be0a16f11fc2428bdea11708643074a1f9432121450f4f45a16e3d1484552c9863a0c644f552c787de1282962c31515414b0e1899128a11b432c7a5821f2119061e0c38212a58302e407e423f847e08520c2c43108a215cc2c084272242118c0c292bf81fe0b5a321c643051d034e18780d2a567091c2a6528fa5662a226f8c5931be1435e61583151769435618c8336a05b09fc8164ed99db243541d190d69de73bcc75a45f98b0e17e48b95135840a4a3a069d135255e034a953c5a3255a160a94bd297254d034e06982a6a57b0c6459152bb862a309295cc35d255d4ade16b92b5817a160a959cdbf040a30aa958c0d3004d4abe1408283004d4aae187837b25554ab614292aca513014c0479288a55b0a1c01352ab81ce3e02954cfff02b6419a953cbc506422d22952c4931a713e0680b82ab0502009a563cf81158d4a8e07382ac8fdb1fdc3f6848f0fb5364620d849522f1174e2e98e431aee12446c840db81b60ab2950c319063a2c9a94fc40122294a7618c82fea5370c5444248b99172231424a88baa5332334461c48f11854a5e18e831916694a5667283ff1a554a4e32686dc816f167c94840b5816a02dc2c14b7d8b0e2df2948c28705a54a3e506831903214a367559172a5170c64378528980a20cac168528780ea054a942c5891aa14a0e29c9281863a44a293fc6db0d3240a270dce1b051d49f66178b3701ea221a93dcb45112203d462c5279993e120465e527795a212045665275897a4092939cd2b24e312046c1526f8b0e162c6ad526d8b0e16345d9526b9c3a0542799c19f1e6549a624a91baa4cf12045744aff89022bfa932c09b03d5498e29b8a7ea4c3232c24088b4a4bf021c196525d9afa1204692525b833207fa92cc1d505ad495e1ae8398a4ab12f42935155892a4552929d1f70b5549461768de6a49f177c2998dee895f1cbc8e58313095d49362c68e38a497067c740ce810ad21df2924d2330549491e18e8334a2ab106c8aa4e098a6e3822922ca85033e2c7273ec6991cf92df62c8859316f9490e178834ca48343142e7523f8112128a911c47f244545361e9914ca47b177412e8352a47712145b15239a366054a91bc5a10b060e1e2658386a337466c013477d8efa135a806c5dd20191bf637e86d6a2bb45742185235849a447c2568338a46706bc0de8026a4630bdc6f3522f88523882916c4811a2d1df6342877c8d031a0490f46158b1a185279ecf3d0d653fce18e85391fe5431e12690c6a40f2e0418e8d689b1f363c9038d9aa42f067c90b522b82520542914c6790d3d489e17e8e4ea44b039c1535223890a2902910c491092634da45cc491092622e2381c703243f12f42944f87833e3e1a90ec24d223e199419a521ba2da09ac1485219890a326a90bc2711bfd48566e88350a42714cc2e451fb8b1647ea332c5f50cc948460ba883ea39714e48e74e7fa39639fa0aac04702a9483e29c8e96a41b163c656520b849a1552904c6830d65481e29b8d92a40b14ec2aa52038b860d4a900c5390b261732319c17b0bd618cc10351ff8a72154a0a6c593029947f6138858d056947ee2608537203d47e600286eea3ef161c2c68589175147d607f82d0a3e713240d884e8a3e300148cc51ef898214dc29451ed8b1a162c549519fa33e10c28f4d1e9160a123c57c51e9892612445775195a3d246528f5d1b302ad47a6242847f15bd479e044849aa3cb121462751e38b1a162c59d514da29a03f422751e1880a447a8efc48508fe2d8a8eec24d066947662408d64a37714e48dd51d7890a33a28eac0dd02ad45d620c856b22e9474e29685d49ccb1b2c2008e64898b13242628396a3a312548dd51cf9c6a45ca8e6c53b0aa5472e8b986c3224e11cc8214333866645ca8e4c2190aa9471e24a85cca2eb45d421851138802444a8e1ca5b1487120452151bd970212045b251b99a4e12244e75151880a163c29d849322a146de0cf85871e6546c607a82f91ffd44be2c3858d175d3d0e7a182949e6745cc89786c50ad23cca6b1cd63090a11fc67f4d639ac612046855053a0a626c28d5d1ad235546be2428c9ea35b121c82951ab9a1612244d8425b84b607fa8d4c48508fe33ea8d2c31d0dad46862438a3295d72c0c2408aea9a1f4684240847f1a1d46866b384851a05467e06e8470a337168c26685829a8712542488d42a32b2b842408afaa31b344423f9185890a3412688cd11090235a2622d185188a1204630518588fe1214621517b9a0e12046af516586da10c28aec36d1c713ea602583809cff) (ReplayFast.packedGroup 6 0x1c123b9d1250d86124c324858b01ea0ae475287e120291d8e80984d88777136489286c3224e024425087630776404a3b1c4d90122128480991250d86449c002805500a6014424986d721e242ac1898e4b05a21bb697987628777014c24983bb0dad16de3dd84d888bb117437687d888bb16dc22e80910942136437687d10e93014474587491f1604347b547498216043c7e846ed8fda446a2dbc4d90b6e1d243e845b788ba030c07784d900aa014c028911b102a1d4c2c885b70ed21e0c065863f224e1b5c2e683130a6a0b6c2bf850b1006410c40445b78ea609c407a87f10b3b164472d86d688df04a43e7445d88ba16dc26c911b08de1fda22ec4d90e0e1fd488d43bb9c6642aa1c5c48709b10afe86290d481df03bc3bb82bf08ba167404884330942446c1dd84d900aa41ec0ba85b70e0d03be3bb82bf08ba167404884330942446c1dd84d900a63abc07784670e0e05d482840ef857e117488d8eaf08ce1ddc15f845d0b3a024421984a1223620541dd875309b20144027870702ea3b047e890670216204407a80ef05f63e2c36d85a3085e19044019077052a0e2c01782308b3b0afc22e911b0dd9117615f84d908ba1bb42ce8749800a1fca376c7d908a63aba22ec2bf09b210cc22e87d08b6f119c757445d89b210cc3bb82bf077600143f7846f0b3e1364249876b086601443fa817501ea16dc7e243bb89b21e6488d859d0f36124c3c742bf8eee0eec3c582bf08a61e3a15fc77707760afc26c84930f35111e18a87ce8777136415f84a909b216142d786cf0cce0cdc24283bb088e1d6c2d286ed0fb5111e26c82bf09261f321ddc2bf09b2111c25385850b5e1b3c3338337000a15cc1578271062a45f406184310ede16a43bb846705f60eec8324447857e13642d48777088e1b943aa874509b2023c249831d065a1d2422e86e705f605d482e44478b4a38943a442bf888e13643bb80910ee610cc97084a10f2216142d786cf0cce014497a833725520afc0ad900aa5eb014c028831305d20b42970c005088e4b842338758a5c34b842c285af0d86449c00284470a8a119c3dc52e1888e1ddc3c3c4670f151dce223877725c21dcc22e878a8ee71dcc22392e10b0a16bc3619127000a1e1c22e87588f0f151422e87b88ee71ddc2d287db0f1e17ec376c3190ee5111e26c877701220154029804f0f0e1bb400292f5088e16943c784a10fc5111e97a87870eee17ec00285a905f64bdc22384532175111e2239066a5ef1e3c18e875ca2873ffc8a18ee4a5eb1e1c376877709b20014048843309420154029804f0fc61e4623f87908fc705d4828907b1d821f8672580028ddb1e1c3bb86ed0bf60c6437547878b521ddc3f087db05f61e1c89687088f0f030c2c285af0d8a19043c387548fb716943ed47e18eee1364048805500a6014402784330fc2168c402879b09421d543848175000a3f44828907b1d8203bc1c5810b167a3d0a3f0c4330eee16a426c809105f61e6c250870902ea419a3dbd0e309ea436a3bbc4d90eee404a3c3c0cb0f0d1dde3bb84d90f6e1f8423f80050a2a1e923f0c0a508fe1f8429e87e2a5e714543ac52f181ba049a38ac487090a1c52970c00508ce1e8a961c27125b51f3e13983008eef13643bb87ce8f7712143dd5013890a1f327f8c4870e153f8e25385529fc3119c3724f638a6a0292725c4f5014938ce02882b11ffd38962498754902316142e885cd056213d43b485a310051fb626c87cf8fda124c24887ce8fef00143f747f58e12124c37947b78eee136400287b722361fce23287ef8f46124c3dc47b78eee1fbc17180050f6e14542d347f186421e0a3f7c0050f6e1ddc3ec84d90122023c028851f1022128440a87d11ffe119c38380f50ed2168c401854b0a7643fa3e8c81509261f623d4c30b02691dde00284532331136600287a909b2114c3e8475f9c6616b226cc4d90fe61fc23a5c05300a21be62bf857105ad136626c875f25e21fd42c580050b5a1ea4362851b0d321fbc70981990eee1be43a5479384e615b23bbc08f00a6014416f827f05a2452c19546f9a5e21fd42d686c50d3212ec26a836d0d861ddc31ec64104e645d42b644d989b203d431e86f88e3b00bc712463d800a119c3d444d9800a1ea4233863d09b209dc3bb44d98fe61fc43c9838b0e3a13c431e81cd25e21be43fa858b0b561b342fb86c50d3200143d486bf0832107c3fb80050f522cf4712802f09b2146c3f74b3d805a392c59e47f78226030c74a47f3800a14543d4463d800a1ea431e85150fe11e4e97887f50b1616ac36186870d961a3400287a900aa01447fc843f03f20f0c28f85671fe2404c3f9855109ed18f63af86f925e21fd42c585ab0d861a1c36286410e3a0154028804f0fee3d8c16f874b0f263a7c7e5843f021e18f23c9c75f25e21fd438e87f71ec60b8c3c984f522520c643bb4f6380aa014c0288ff905a213d49614e578d8a0db4970471d80a601447ef871d25e21fd42c582e905e61d7c72b874a8e3b0144029871d1fbd3a561df84308e3b0144029843325e21fd437c8471073e013c74a858b0e3a043c7e0471d80a6014437c80551fc6013c74a8f63085e3f841aa802f25e61d2c17680e70f261c740b78fc0a5e7014402780531d2a4bc43fa8e7122fa05f413a8e259c4a016a72bc2711cae0ae2978c00508ca)) (q (ReplayFast.packedGroup 6 0x2cba4f6d20d13da28041908a2aa41b4b244ff831514293f5e42f929b112d217e42f886e9e334a5c86b4841897613ea41fc83f08fe2102789cf13043a086478c4f139e26086c7eb51a59ec23b728afc36708611886128862090bf4a9442f5157952a27d40cf8b8ea26f027c971511b863a4af25fbcbf716fe0c5462f510f96c2122449650b5999e121465250778b224832828c899090a22727a4cb4d091224a2793c423226d1f7633386528edb0b846f6473d849a0952393c06300ca053c393873d0ed91f0e891915f22391dfe102806900c6019c032806d1e923c9c1e6812d0efd1f063e184810fbd1ef63ee87c108fe1ef23eec481090a1f726fcc30f01ce3c0a2a2cdf90a8940761028254a03341740868ff49e5f042c7ce4dc59e5e3712403c08b06551e0600f800d07011b4618486d08e7b1cf440382050f01404e01280230511402e0db80da8bab14bc2ea4237860e405a00bc233046a005c11b4fe78b1638e25fccfe717f2121c4a34fe7890611fc4a44fe1890a12244a44fd1861a06dc1164fb78632490486a46898b2203d418e83350d12198a7d0ce1309f206640e581fe9f2707642914f8f8a16148a0c0c17903020a3a7c5c569051d0f461e889b68a5b14b46c648b991724a6446c4f7784e608141824f6fa44e380a7b5c2ed20193ce617c86d09e670c5488e833504023e4a796c4bd1e5a16b205ac0b5004d3cb636286c31e5338e4784c36d0c791b5600886d48527443c1494e8b88be0e0272dc48112f9392e190827705fd38ce29c8528935b202490f495f9c66257c4d64033891200ca11cc2df047138ce0a289ac990f0a9c2e085829783321c5e083211685090612082149c4b0fb41cd4255a23a0c5412a46898c9a1a2415b856b8ad610fa6fcd0c51f7905066fc814102763ce26fccf2d028a40726e2cf091f0a04f47bb49ad9e6a04ec794495f828240623afc75f0aad0a8618382a106a5246e01080ea92031204480490389022322445c193041d0ec60ae8fb6870b0ec41c24805801e2012411c27706012056137830090230b24160834889c31384026480982f60864318480580460e02401c381004a008c14483608fef24bc240892a8feb26bc415817512c51fce4bd8971092225ba3f8c0b901fd1fbe24987ef02ea05cc41147ef911605c44ad47ed8fda31dc44b817112d11fb63f689b702de23623f6c17502e620ca3f1c22b0fc300ec0ff47db8a5e37123e8c0b102011f3607082ac8f770c2c918404d809a07223cdc0e7044d17362c4853d0b991e6629d8ed28f0f14e473e8e4e8f0714ec70982fd0d320c4c35a8fa08d43154c7c784d48a5b30141908b8e87a3257c1e887830a5a26d428e89b30b86171c4d786a104be153c7b746a185f20d2c18986f10dbe1a8428c89ac8a5b1e0c4d783d10a5a26cc4d8878713011e568948773239d1e1e8b986c50d961aa42fa8fed07b64732296c52f0a5a240c4d689b10a7a1e1c6fc47838a221e0a3c7c7731c051e1e354921f040a25223c1c9b30a2626d42c3850f135a45cc36286cb0d5217d44d889810eef14e471c925507b2154a3b9c31325d11dae18981cb05a51d9e20091cc8e8b0c1c3a246a18a7612ec342868d0bea13543088553074214844b843d192be0f4436286cb0d861a642fa91270d42144c17c85d9135e14644d6851d136614ec3788e130aaa0c4c125834b06121daa350c6a112911d4620089808d431a844d689b5064644a428b89b30a76143c4d746a192be26d42c383d10d86449c36585f50d4226cc3a889031e66246c17687670b9e1554189824b06911d9e35089b30a7226c23a8c95f0d4226cc1e886cb0612097c3a889b08ec70b8c1a447518a721bb2350c3d10d8a1a6428f851112e226bc25d902513010f463a889b322e626d428982f90a3214844d789ad12e212ec29d86a1049607ec2aa86b50d6e1a6434884d50c220db41c183a307423e5c77183f107a11a868b989b50a2626bc28c89ad0976176417c87630ed61d9c26b83070d42252448d864714191dae481819f12360c1c1a947518a3a1d423b3c51305f217644d7834b06260bf428e89b285fb1bc417e8e128ec7097c1849173136a0be43aac5d906a51d468b989b485cb0b941a4474f85ba45da3a2c2dd04711bb625e86850d1e4bb426b45b78612098c2ee834e89db164c72d916e871b0d6c1c6445d8496496a21ac051009e4bc21ddc58b22fd03be07784d900aa014c028845d0b6e4494361912707761d5424986d7014a0c4c29a84350e8a0b6c2bf850b0e9e410c3a844358776136422e85b70eaa3f843738493224a1b0c34387730ad6455a1ddc5b708ba024425084d9077613b4376843505d21d8c3b5443588ba16dc07783bb09da1bb426c91250d86449c2d48091094211c480984931cf210d428f87668ddb13642d4809109421bb417182e908e21ddc28a88048eef001402a8053009e124c28a87950fc61c02376c0050dd910d689286c3224e162c02a805300a2124c36b80a506260b6c137843509ea059c80a476380a6014424980a50ec63f9c0ad90508ec7015402884f520f6056c80a44ed88ba16dc1dd84d9224a1b0c89382710ec646943bb8772886b01540298051216a3f9c27684350ad91dde17b87868ee7117426c85b7092644943619127000a16a404884a100aa014402784710ee614543808e790a3e) (ReplayFast.packedGroup 6 0x444c57d4fb392ae04b46184f53a0ce3d4c09e903496ff162c5bf4f79a24210c2797c6990d5240a41ef8fec87a3121424483d09367102c2b043b1871237120b1c16302c2056c0b3901a82c70ec40ac81631f8d0ec61d88fb2924f3cbc76d46a7861a3de2114c22902ad0b664d98989090e343201ac6a705b200d2122c245124e2552889cb0d092a2bc2755c491091e32d2293c3d90a4d212675585aa8da7460c36991ee816b013c01e80b4907b0b24121483b90922134422883d222620ea992c1f50559028605084149b6f36dc992536185be089a9afc2ed25a54d762c08425084e48cc589436386c61bc29adc02307ad4d2e24089a8a64f49fc2854fbf871216542e285c70d2e1a7c3418679264e3efc88a5347a68e11449a55353862a077c9a45351862a45b29a3d35326a239cc9a35357890e4d5a9a7c483269d4d6688d8bdaa6a71144188830d20e54d46228830d062241cc22b935126a60c449abc47f090a25fa9aac48513094d4e243935188a20c449a888c50906209a9a8c31108a2031c4cf934f890226029a6c941018e21ca9a3c31108a22fe24aec063045525669a3895d090225629a3c4830912310a122c927048906b60d681b9004d249e9a389690642249a7f0cfe112854b169628ab690831624420534b88aa0c4487b4b1d963a23ca4d9c485091226ca9a4c31510454d1e18c8315127945be0b990d4a197437c865855121c525260ba816f129118a6317862922dd4d160f2823d045526c640284308bdb05e401985ec82e305c463889b102de234a9a1c13b21a9490618c85faa44f489c920534186321f3a99fc5750af6160497346d786421b5a794c4bd1e512dfe2c6858716fd16665be859917694c066a18d84a5db101497652b79abe0dcc67c503b82ea0922805c59120753ce61848f389e030c3478044e185e6402a0c5c18b09c11f6e13187da882f16a420b43c5878a4c028b8c287256d457e2c5901ea2ab16448aa461d801e187220bc587082d131626384c486bb0d748af50ef994e330c2498cb6859f01248b842c7804603f416382cf1ba10d0e19e83430b9111362b9844c83ef07dc8774efb81ca03541c341719df605c40ba89649df73bec4484249a1aa09248b9522987fa155a88cd22922314cf62979132a6770c54999533981ea4bda99bc30b2621167607a832104ee167299ac2e725354cce13b8a449c6b38d42d6533187f61522997c0c324553bd61d0932695ff076477a4ae795fe2b9a996c53b0b1e3c4a995c4bb20494ca60b7912504924352993c4bb09ed3d9e298830904be3d9a868c58900b20db48c186c50c7a1b0a6ffc19f1bfd086e8608f55043643426dbd3271b6e14f46dd53278a7214ec6d953259b72370429b8dbea033406476d4613a0d240040868ee68067189c1c880330c2539f629c8e7d20513c5e2ef8dee9e273cf42a946a18a761a8210fc21f1e263c5a809d0131ba14c8e23092989e173c2c7095321a08a3f7c0868ec8a63f07fc121c24303b546868d088faa63b1184519531b8576049a97ec31325f94c6613b86be9f4312ec36d86dd0d321a447d044a98bf612a458d4f8b833e1a643208f8b09ad4c5e18c91730bf61b3c254866721a94c5618c86d6a62703040a7425d84ba1774305531184ca0d4a95cc0051d5e44a43dc5243a5c2133c8ac801101d5386e1398e1a9fd3176418392428bd316242f44fd580aa4ae210fc06b1e263f5410f8fe89e8b01ac10d8f44a4ff37441ca5201a4fe4802987c539243d4c365e78175176d3bfe18a8321187d37366e68efea617054c02181508f3b08148f745298a521e7417f519b84fe3dfc8cd41c59bb607149355309861a07147c0407b808601ea983cdd107313d8e7b1850aa60b4a8459d4b3f967e121459c53039a863672980c123226d036e17980daa5ff100c2a94df7862a05bc718474f860e37da170c3070e8a01243a740df84fe0b8406f82a8a5fb080417f52fb82de2c6a97cc31102a14bd62c392f4a5ef16c408885f70d994bd66b492f38b0e162c2288d3aa5e30c340db8238a5db100467c41dd860e09fc3a282dd03ba0d2a974c99f091233e2970c023002603aa96fca8514de100c5254b1d93a2031c58e52c9891e356a95ecd652442360a95ac48307a14aa646b848511694a96102838921714a6e2ef830b06994a66519847f14611a8625d86a0a52f14dc2a9526b8a6213a2589c30f162548f629c8f728bf30c8413b80f50bf13f5e1028e4a9f230db496f4f0fa4d6049a782c43106da1372780c1c301d20aaa711cf9109b121c604d807890bf217c7eb831d064221c2305c30b069d0486183874e8173182c05c8e2308923c3a05cc0b9024203fa77fc3a500b5181631186049dfb177491e4e2382be3c022a3c5030a8d0cfe1ae833e8477028411d40b98172182e77e815b1e0117b615881ce817302e477f81591e010ee61dc860a847708ec2f64de980260182353c3a10d4d02ee05d92b48a030d84711412182423c1227ecde90f9d0ed628084fc867f0ed419f4075862201d40ab525b890633ea2e9c5cf0b0e174a918c9c1090635c279bc52f04c23f42420d183207221024afc95f1e6d37d66fa8c7ea1af48c49208bc100b2435a5e0cbc1183e0c545d452419742320418a8c16a4634a5c5978059244f489c5a08321177d489e18e831916592cbe5e0831d0632))) (q (q (ReplayFast.packedGroup 6 0x42c2002c4c11c11000e002800300160bb4356400b800a1ab40478003002a0c2c0738050800b000c00a830b00fa021402785df0b92002c00280e704520ab2002c00b009e3abc00283bb0e8d002e00182ed0dca0014171875904e23abc2c6808f00fa0054185804f0bbe172400580ee809f005475780030616023c03e800b009e0bb41718345000a1b943ac858d04e203be8be80c3012302640ab404f9d5e023c00182670cbe092c02787050dde451c2ab86b7030645cc384404f800a023c048800304ce028426c87b520fa100c3cf4015802a114426c84531c1d005632f804f0226002c00a80eb225a197c027827901dd044e32f81130de909e622f91f8822709e400182e31cae001402780ef0226117c3ac4113800a044c96186ad0dc909e600580150cbe013c0758085011e000c12f80790e0e1cfc3948753018e09e405c404f811e000c18382ed009e01460f782ac809f000c047804f03de1d12027c65f0016000c1768085011e097c03c8051009e1c1c39f87290fb21da407a8f1b04f301b43e4405386aa0dda027ce570b5e1b2c36186cd0bea19242fb870b0cbe1bd400182ed060e014c027411388be1c42029c0030bbe001406190a3069a117c21783130f461d3c52280f506aa09ec13c871d0225013e00182ed00a6014402784d908b64c848518487011e000c133824b0e4a155427a85150e4111762ef8352811f117422f808e88bb023c1df84d90006117417687b10e291176356808fa3e21174757845108c6023c0018053009e00148fc86e50f46126c3ac82e303fe1ee43b781992519126e89286c30c92162c00280030bbe09c49618a450e220c4c305408f8006177c047830702420bb47b8445d9d5e47c422e81990006177c00a800b0936118c15080ea89370014061800301ce10d437282e31b8e1d6222ec0c30006014c02781ff05c60bb400287590dca16348bf876e88b7038423844358bbe0f0e185835287171e4415542ef81ce1e92088c3a320f101561028680805704a49a4400388ba116c17784350cbe000c38085890b5e1b142bb838b00560c3c16f86e901ce1baa017c537241500ae356874a80071d2c22f82ef09b205d4001838b005e04440158055009e470475d402b89b20bbc0ba802f01de0e2c088802b0006024421b849b0e9100ae015800308b6117417782df1d661d72017c4530e9500ae001838b000a0bbc02a8053009e1b8c26c817520963ac40858f7b0056413c2179049005e0d546e684330223039c077402b87861d2a001c05300a2000c2788fc080070444015800500aa014427880031f951b8e22f874a89e305b4177411185de1d2c0888051009e3a42015c74b05de00ac088c1750eb500ae02a80511f96116c2c485af0d9a17dc088811509e200ac061845b0b5e1b0c1c581390e960014356828b077e10c402d84190bfe15b48ce80a9019d116e3a5845b08be136423f87e888b71d2c22d845c87171d2c229874b08be1194711874b0d5a117416f845f09b23fc41c582ef0e96117c26c865f0e321b8c07a81751ca61c3a1c5c74b08be0e2a3d2cb130f231604218474b800a1e7c24087a4886b11743a587911d5e0bd421a445b85ea116a3c8c75b08a61d2c22e84a501de121417a87c88f1706dc589475b88be13623a5c5150eb616a400282ef0e964ae418c876e8eb7001427585110eb61e2c3a5475b8f6a1454400474b8a2a1ee238fc31525964472379c31104591b9e2c485371c69197e00284670cbd11ae2988f3288bb117422f845d08a61d2c26c846b0e3e1c1c17786f301de449414586c50dce15dc374875b01ce0c3c375c15102524d24375475b88d61d2c26c84870dc51c2e38584890eb51d2e233845c8dcf014402982d106261d2c226807d0dce40b437986fd0e1111ae235845d0d5b114c22f80ee88d7117438f82ef01220144027912d2146114c22f80e709b205d47e2846b0fb210dc250914288d7014426c81751f8a013c02993211d663fc4168908f062616146ec445d8e3e0bbc0298051009e0014757879106da11ac22e87b101c21ab48fc816f26423f143d687591d670ac4718445d85de1b9438f8eaf000a0eec26c8eb321761eb422e87589d6711ac06e8e0f890e1ab21ddc46b0186001422887a307761dba3d8c0e7061e1ebe2188581054d1eb6029805105a20c4c58d479185de11ac3c88463085e037426c905f02e61ab23c8c46b23f210bc3a7c051009e469232fc463233111ae028804f024e3a0c8fc445d8b1a16bc362864100a6013c138828f08ba197a22dc45b08d603ba38fd2890a3a146438f852105de013c3a78593000a1ed43d6878b1d2e1b7c2fa85550496144c7d087ae8f1714e43d8474f8a423aca38fc5211f4d159625d838909aa383c308443588c2115407742ef85de117c3c542ef8f2213620aac04b02a9006617b83070aca1d3c38d91770b020a0c0cc846308d2115c00c9233086a13647118e570b561c7c1774e578b1616343ae471f8d8a1a6478242ef890e1c7a00cc2f70d4e0bbc234846321ee0bdc35382ef08ae0c1c8bb80190b16163488740198e9e06f417b86a705de006423181990e36406c84d85ab1cae3de27c7c1e11f1d460e244894aa22712145e442ef860e0384177917708ae38760a881571c3a4c6a80dc2810ac93f1e29b85278a4e154a4dbc99f132212544db4afba3d2) (ReplayFast.packedGroup 6 0x37943208f070f462b6a325cbdb12f609dc2318451114e32d4522864b0aee208c0968cc28f470c1c7b546a386ee3d22327c377159a3d244b7864f0d451c960968cb68d4745cc2fd86a30d8a1b3c2bb866710461fcc0968c3122de32da327cf49159a45cc36285770c9e208c65c8fb28c9f118c32746ef890e333a351cbb712823ab45e7464f976e250477b887286ef193c13c8377216a45cc36191270e4a1c8419086ef0f464b5435187a5864245cc362857715a24a347ee860f03322f4451846a3864245cc361912725aa1b142c38cbd097a1a8c98c47a3a2e6161c3628cc9097a4c6435187a315a51a8e20c80e722b90dde3278279169e0ddc56a91730d8619242c685fb102a09dc0b482b686ef118c5ed87a506260c2c453935f15b6327413b80f5148a1a8c32580c306ed2d3e327827916be1e9418985fb08a22d3c24a8b5097a308043ed4ad586261e961338dda8c9f2b3432787a5102a2b5465c8c330c3e12446184bcda1de124424a8ca896ab37e43754ad58c9e205456687a508c632e444385f908a230ba40acbc909022f323d2cbdb19aa30fc3d28ccf22463af436281750aee229c41180dd0252054497c830f147a3f7456d47a597b6118c45382771cb203d464e47a38c8215dc7d88a0d1c9628cc0cc82010a5e0c447cd464f959a2d7c5918b370c9e2d4c81d86fd10c2115c5a7464f88a2326a13cc27916ba339c6608bd904ee0c8423f8ccd08a2118c65988a501ea1254276435597b2339c660835508fe118c6664355987a2d744528355196611446668175092215121aac32122aa193c999427986aa09e43d187a504ee2f442c6897b15b645f424380c7199e118c45347a58f462d7c54789291b861e94063846310c11e8e5918aa50b1a09c48be87a30be3118c9a6435584f20d5440a85f115aa2d545e8c321198a17ec362857702ca18ba5aacad515b6331492586c3147a192412f8ca5090a333c2318ddb08a2229c189933319692b565af8b5b15aa0c4c54791b713de097c6ed872495ab2d7c894853916b117c61858cd516aa2b5419085f1265e370a40acbd117ae2c8c5528bdb236e280c6ec825f0626376c390435584f22b341aa8cc50d8a1b0c2bb86491c1220542c682771046058415b4815998a1b142bb8b5f151e46dc6e187cf13de030c3adc12925f10d162fd815f1c6109e640a83451b8e1d6c13c832112df25ec2448ca484f30064707858d0b5617ec3628577104611d413c896e9c1f25ec4538cc5090e1b0c6678649266632762288cb48eb72b3440a858d068a371c2d586c5193a32e43ad4c9d8aee208c4bd8c3f027e38c240acf49068b20546e38c9d0b1a039c18785ab0d8a1b0c2bb8649068a48ac31743458032229c7078313068a42d2707d333196a114485a4c9d902a371c073830f159a16342d586c50aee48ac41148159b8e2d6c40a8c9d06260d143924c9d8e4a114464e4815959a2d7c8b986cf0cce1b142bb8b3701ce0c3c329824d02a227bc09488150f15371e3b78b2317b638246e38313068a1c82704cbdb16462b346e3cdc717991f5612f87e10fa9376e2ef860a9bb345cc36191270b1a380c5ea4dcd85da1a9a6e3d1730d86449c2fd92d5092a2f3c2288bca99a31ce48fe4cb99d7a057c30f47dd849a1f724b9c973197133162d691730b1a2d7a64ecb5f16ba2d4470b8b4e959b2b3459b8acd1dfe2eda64dcb5f16ba2cdc5918b51169e12549204acda6b20c5488d8b5e946b064c1094979900a000a4b8c48919291ee613c87b892d712ec8684801903e122444c47e9890e22723f1c205243d1f6699d911d145e0814657401981c200623e4c4230dc51ee64b7848112d51ed619a860f049608043f147ad883611d421e47a59252121c5a947a39282121c5e7479f840a1ac20e1c1c30912121c64c41c392e212144b541b3861a10c41c58427084a070c0d980268edf25043b4c48917911d764bc848319811d6e4ab8759891230b23a9c157008e02623a7cf1b1fb208747f543e584e63e1a1f0c3e107b30f941ee83d91e990f9687383e51e9d0f867a890f507c243a23a5d1631ca91d26651848119811d1e65f848119411cfe1b68729a2ea185213dc27b19351c965a9848516991c868898bce8e3b30b42428c328e330c540ba905b26651c560aa83808e2332842428cca81df03bc663470f99461214666470b95a61214566435597a2334c6688c3516aa0d5456a4709813a0182383c7f102a11c1696081508e03039c9b046f58afa160499346efa4323312099c2650265000e0018f78859f000c16746eb80064d720d6c00303591ba60018efa8dcb000c98441c5800607121c3c003070d1b8e00192368d93000c8cd425d80060972280c0030a0108ee001823a8d5b000c95346818006376a099c003026519960018efc830b000c0c240d38006034a32fc003255d17ce001928489e3000c7c044d980064ab224dc003246511be00186c884a7000c129409580060252013c003004d116e0019120877709dc835934886ef15dc237815086ab0c542c6827322fa17c42f980c30252093497c8a34868b0bb494d427b890232e213cc4890906325a114c5a108e1044e35a920a81df121464e40bb80064922047c7d70cca482a01ac4370069021600180e32561014673285aa809f02c407f4015817603fa001c6e3000614848f8400b8746)) (q (ReplayFast.packedGroup 6 0x446c5054a21991a1b3c33386c30c92446c4264769a2e61b1435485870e5e14e48e5922713da487c71e824d040a2022042c45101091d865988a2b13f11b8e8b986c3224e161c91387690e5e3992227cfd50dc5021622b85150b52108c2d087610d360c3c6fc80e70f62021415382ad06da132c1c9826f0332054409492c1089e12347c781e10a6a3d8c83a9049207638ec2b18e63225d1d861768a211bf242948928760944316a417685e1144201f41879212944316c436285770d32108c8298a211dfe01f47934eff8972132c26684d514624592510ceff1e1e41ac65c8a20a2df0b7c0708ded035e037c22d82e8809706f402582aca2bb1214637402b80563bea8a3cc450b1a16ac3628577224a0c3c0a8912d805642da892c58d0b561b142bb8bf91d7a05649a441d184ee4c6420f81d0a24328c424d82aca0a70a5c829843094572d141268652909b28ac50a884d2676296288dc24d066a491c95d511386321cba719c58d0b561b143548e3d097a1cbc8e58e33064220223c7c5390d6a1b6c3c785548ad703d42b58a448ed3489c3b440bb85da0c1c2c08427084a02ea34dc93121122fe434d91aaa21f1b2481490e98e46269424089868e47120c2448cfe8e1b1f047958723249a1c323b0c70d090e1d8240cce9126920c5475e813f11fe4ccc40c505386da234e2d886c50d3224c484d90a5205246b482988d31bee301a305c087065e182a72ad2ab01663952873c0dd25f143464678c6f2676301285dcb91090a2da2858d1a922f5205640a88cea14703140e8508f8a72402a787c94b090e3012261c30b05ee3c3a0e8c64901ea0ae40bc81d10c4e179c261841d0ad9422e5c4848116d93de62e185c50459071e7bc8b94836b039c1778431038e06d283ecbab13f60814599466d8cda2b9a7d8c5f91a6d3d2e49c89cb1212259c7ca89508d931b24244925a9dfb34ac24489d2978311fc4c04b2f9dfa2b8a22ec30904be1172596c487133113c62c5858d16f50df65ca8c73077630221bcc0e703660df41bc81b709e100d686f90db1fea43647a5803521c12c9e59386470d9e16bc2c6858917352c9e5068faf16592aa65978bc0940f2fc45038fb1164d27865738abd155227847ca8a9296ef16245bb507985da416a835cda91741381670282a6a0b7039c18787b1054e413e1be83790cbd412e2428b24a09329342428a70a07730342428bec916f22dc67b933b17d9021607181bd035e02127a6cae7033e18045068b3081c70c3c36c82ad01c6197a042c30f010a197c153425d810e0224197825c92633d34498502d97723f5c625493192561214498501b840a2cb2729c53d25012dde2c5858d16ed358624084851ac120ae729882a9fe324d42448b6886ef145c1bb41b5836a116a7eece4b2319387617b8e1c888f16a41bb413b9d7a04ec2234fcb99e634ac8aa8d009207240c4594fc19f82262424089a69f8312242418d009def12244598ef71a553ece626848912cd3e9e4fd8b47153a2ccc6f18bb294e736945cf8a7318263a4463e4fa1a47e12da7cdcb6d091224e27c0cae9091224827bdc37b050228c27bcc48516d93dc60df87cc9c3b0c2c22b80dd1c393dae48a848112313d3e244848316c53d36243848916c93c165b88489127938c65108c8097072d9c2408b82977f38c47824a21944231ec7eb8bbe9e932d045c78ba110ca40ec5964e319c6232e40ba887a9e0b31bc65c8c049dff24cc2438b8e9dfb120457e4efb99a63012759cb8f1d6312145b34eaf926612245b34ead9b2a31cc5ca8a6d1d2230221a2c31d068936a66408da914ee305c748c2050f85399665c8c1095832b042428aba9caf16a4238426d811209b2022c0450092055a584cb09090a2b924caccef09122652729c489115d388e231919e9c2f177c8984e0f837e08e219dc25f086905fe19d817e998b0c3c6f948d187f612da3fac483091233f20b9c7f502de05cc46849af998a26ba6c9c48f1b25382648f848915c9378e8b986cf0cce1b142bb8319251a422c3294dd9890235e2669c48517c526be66989ae9b8f064c1164cd5890a33ba669c4891a1133162439354997b003c8d94cb786164752653c423089d327698591b31ca9326e15e82d6961b2bb42428b0c97a300f421849b7818e26da15ec27f057a03fc05882a6946303a45184bcf9ffa043477147a58f4a31ba5a8c48712d92d3e1f6927e95ab12548da4ad38906232216ec2dd0f3528ee1be8de29463035c01346c9934212044c142e98b46076417480f901be1b224bdc96112e7120c63140f9850e03e2135ca0d04d6194a4b7c4811a31226e2428d1490e703540134815890a22b23f9c48519d91e962428c468ed331ec7018c80824309fc090876901620b5a3d1d171257d037e0de80de8ed3126c3a2475d8b0e10d494d824b062616ac2fd86cb091a17d491492e48e4b327c24489768ddf46bc66446a38a724bfa22ec2f708b9193e1898dda84f323ec2448a2c83230ddc3ae835504f217741bb8b5d17b2339c1908cd326be2b6466f864b14763ec410281908c9714bc03e913286ab0d541bbc27906ee193c351864b22e61b142bb86ef0ed20c84411812d12e61e9400c889b0bf2329c22884870e491da63b486ef9282187c3f98463103e17e4228896c8c971a8c13c864f06ee25ec377864b062625ec2c68463114e) (ReplayFast.packedGroup 6 0x8cc12b8214802f021400b92f1036e03e4371808525e2005c35380e9036e03e428785150b5214440c8807b01b6092c09040db9c1606dc0ff803b00c23df4043933e80f7021497880170d4e06dc07c9345047a07946e4807b1fa2170c7d08142802f021428792f1036e036c00b41d19ac640a485840db88a2050c2d882ef0d8a0db434c8c451ac640a406d406b8e46261a00bc08525e2143c28885a9061a079c28a819103a21e2c30e8085036e0c3428792f10a2214540f3901703a20aac21685a903221e2c090870d06fa3c04238838709e2009c03580870126372400b84110c76170c97584b70a0e12341b583cb0cf62dfc1be85ad0d86192419486370dd60fa42a8848907ce091488144f1832e08047e0837d16fe16b436186490d8a1aa434c910f0d920dcc38b930f09e101ae042830d036e405c28792f10a2214540f381d11e020e1c155842d0b5206443c581210e1a0df423881f9004e08547e88f7d0b7e170c035807b25d612dc283848d06d60f2c1f4867b9dfa0d147d943e996fe0df42d686c30c921b1433d86370aa21bac24483e9048a0dcc2fd862e8dd72dfc2d686c30c921c5c6fd84f08c6f029402884f1916e31420e8c5a908e206442ba857f052e13c41b686eb0c6e14d4285835d017e1c52090cb7f0b560df4367866702420af47d991cb03a22f0a371c451028518de2d886c50d321b8c31b9029244e44a46d646378c6e2eaa371cb7f00a21c5c8148d190dc62d9a38bcb7f1a4e2f9c0e88b6a8e1b0db446986eb86da11445bf85ad0d8a1a64887461d8e1a1f0479583730e2d13c62c0829708610216287808487af1604213842509360aa21beceaf1e0a0f5c244837d16710f5e496893712560dcc7f3437d8912218c5b093291649048619c812106690dd68168a18857b25a42448c508287422449890a51d4e32e4864894910f10216288808481b741d406d8f4882430dd442f411ba0d6036e9138bbe810b046c00c80db0236021413f85a305e60764169860701c21c9c8b740db8236006408d80850242118c27882f314e616ac36286990aee050c7a580db1f221ec20a1c48706f9048622b811b810a046c2d1827f03b20b7c16b8143060e1d1430e827f0b460b7c0ec82d305ae0c1c15e845104fe168c16f81d905a60b5c18382bd0e021d140cc8313211246ac2c391291c7a14d43fc81208287046c13f85a305be076416982d7062602143038143057a03fc3d1830f003602f493785ab0d8a1a6477f82e198fa237c97d89bc828714540a1422191ea32446ad933b1851046e1eb811b010a49b42d485ab0d8a15dc17082210186039c1b3848917d23e6c56984831f622a1c6ad8c291b7a4ce413b8205027f04fc182422185da08846f542e18e360b84243836720f211c21ebc11b05da021493684510b561b142bb82e1090a121c1b387b101f20db40cc8e3b1a290d9e4a889cb127224247eb89d28237021493685ad0d8a1a6408d8a7306ce37e407386eb08620db481483d717550d9e93685ad0d8a15dc7a58367168e21ac5998bb30ca30c6497d4637a4da0f5e6de81d118410d9e77b8fb28237021493685ad0d8a15dc22882e108fe046a170ca6d1b2a2e546cd8fd71811061e464847f11a9046e6bd8c6917122ffc7488a62823337e482d847081f30c3c9514085810a046c00c827f0b460b7c0ec82d305ae03e43b68655023207fa07cc2df0b46076413f82d3100e0b7c13f85a303b20b4c30380f901be0ba424d838706ce1944285411b810a09fc2d182df03b20b4c16b83130a2a18dc1eb83070e8a0af430e818722521cbc2fd853522c6048403487e508e6046a090c2e105be07642d18121070e135e1c9850a87af18dc13f85a305be076416982d70626181c0a180150fe203fc2be84b9099602c451a832b1bda024c0cc91730e5e17ec362869907ae135c08d84731ad5050e13f85a305be076416986070caa08341958143011617e231bc27f0b460b7c0ec82d305ae18dc18382bd0e021144844463784fe168c16f81d905a60b5c30383130caa0834195808b028606642fc8015057a12e4187877d0c5f238c64092fb138117e613f85a305be076416b80fb245e126a0a1c2df1bda4b8c0ff40858a2a16a40c88085028600642fc876908c62dfc2d586cf0cce1b0c8938a0b16622e4c5a2931516f117e600c8b7f08c616ac36585f50bf203848a345f9973227fc8f08b4a8287021428a84eb145616a40c88b7f0b561b142bb81430c6e0c1c17685df0eba1d8431785f925b118be4a7848917cd17e6190862f0bf611d446385f91a691d863978773239518de5bf85ab0d9e199c3b4876116fe16ac367866703a22f0c88d8a0e83a316ac36186870d8a15dc65c862f18b249ec3d68c6682872dfc0e88143175e2e8471c837316e1050e17685ab0d8619240a18c2511e2355c13b8a4506264a6c8dc414385da0c1c2d586c50aee18dc0a18e3d0332452c110c57b249d050e2ef8d4b11c629dc60b80f504ee081472c830506264a6c1a589c10496050c11041d196fe16ac367866720d607445d7886f13fe2d2c71c8e3d049a0db40cc83350fae0bbc1bac16f048907462d586cf0cce1b0c32486c5109a288471c8e3d097a0db41ba819905de395c44b8bc703a2317a72bce910fae25540b788849457021428a8e569417282c6388c590dae2f0a505ccb92192))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cec60c45e38d0e19244b2882d1386265c1c4856b063a273a1becbc112fd045608a837d088d04fe9958b6a822b038c0678115088e18342f1897316ee16ac362869924ea22242d586c50d3240a41b69275097a15dc5dc9319083210c4061827714323104102813f267118365bb85ab0d8a1b0c32485e3091215dc40c887506364bea2f1cb770bc6255c4b0896312b612f42fbd01f0a7a25a22f1cb770b561b142f184470b561b1434c85f7105249d441045f78b561b0c34386490d8a1a642fb932b0e2917de4be85f387120c6c2b545e38d3225d44dc9275130904ee09d85f50d1a14dc002920b11fd04ee2d586c50aee3d2a08ac0cf16ee16ac3628699022a30e4641860d18f504565bb85ab022a1b1434c813b16ee16ac36186870b5237dc0b78191183230445f98059071203d499c836d087e030c20c84308277239445085e311b90456362869912ee270c4dd932b130d038e07185170e4e033c5bb85ab0d8a1a642d48191022a04ec2f984f1091217dc42e886512d6219a2fbcb7725ba2c922f9c90f126a24cc4b5892482772b9c49b886925ba2cc208ac5a901c6064439382fb019e2ddc2d586c30c9217cc3728115033238f45938aaf15e62b0c99d8856822b16ac3628577022a14fc2ca84d710f604ec44641158b56122413086cd0bee1b2c34686eb09821ca40e581ff00ae00ec115820115761f0c427816f25f60ac408a472989f60e2456e443b8a5e10ea375cac50dd62162372c6e509ae1c56414899312c24cec4a546e5922e244c40d933b122117ce2d586c30c921b14320869915ce1c5429f86e50be6178a393c0e30b521c5e37184708e1b31e493a8c488dc714bc186843b80fa37ca071c5a901c60bec38681bb019e2ddc2d586c30d0e1b2c34686e30e2e3fc43918b5b168e2a7449c8b7b10d60e2497d92db02d610ea38bc5ab0d86192436286410e2e1c9c3948f0715a51ca64cc8967105e4cec4a847279592248442d8df715651c5e0dd85ab0d861b2c34687230e2e180429f8995051a20aa391c4c10da614dc373820109f2092c11581cb0fc11c5e56288590dd6247a371cb770b561b2c3468ae70dc62d6449b8ba3175621a45bc838925b62ebc2b486108dc714fc06186e30dca1cdc1b687170e4623b42ca89ca8e471b2c33b929f0e491c5e4588595130d038e38681bb01c614361bd837f085e1432071c30d202e038c074838a8e2b26ec46e8f0715cd1c362d480cf0a451bae6fb8ab08dcb270c06388e489a718041b684d30e511b8e4cb80c7117d19ee5cf8b9b173a00145ba463ba05249d45b6861516d118de63c8c7d000a315230ac5371dea4a5a306d32b1895178e99588b08b33176c4d941b58b16166200cc307003102160428df90369151e2ec8f3887f30fe42a3450d8a1a1b922cac58d258507161258f4481c714340e240058b2a0012069c0d301c5033e28a80ce87cf1a6492584bd205227cc4f5836d0b1618f2170c5b10d861924925863b144908563e8870482fb20d47ca884e819f144428785a90322085417080cf02fa0f9c5cf8b750b162d9c028853917410f9e00b82150b52064417080cf02fa16c436184eb0b1a18042f183e7111a0a3462a43e789d60f9c36786670d861b142bb8f950c1a21ec146c0370519183645e8d4902da1f5a1f3c84307ce29422f1c6010b1a16a40c8817d0b62178c44683e718a9178e30081990b1a16a40c8817d0b621b3c33386c30c921b142bb82fb0bc64bbc18a81cb0f69178e43d8bf107cf00dc361828d84e2428a0bec5b10d8a190434c86c3097a40a4727927509ae0db414691750ada162c5b040cf85c216a40c882150a7e033c5cf8b4117420c7c39740cf8b621b14739853f0d3249d459240a981861b0c3628699027212f48148e4f06de0db401c8431083215b40be80a9019e178c30642e1802e08541f38ac915860b8454643e78b5206441f380170b621b0c3248a9710ae2bcc21ed33b155d0f9e2d886c50d32085493a801707ce0856287801715ce16c43618649042a31ec6a38b9d11ba09c418d8a44842b005c10a85a90322185457385b10d861924362869905f613ac9258e8103460674146836f0c6e10f431dc84713f2295499d8a0e8c6f16c4361864923c649ec4488b45057203146e7800886df0dbc25f84d4887b0c4406185b10d861a1c36586770d8a15dc34c861d10d22de45d58b6b0b160dcc2009025075e159c087810b163605ac21e462f890235fa30ec15702a200ec09492c126923a0c43f461595ce16c436286410d3214fc1488b9d0ad240945b542158a2a08522a8c401223d13c654b92751521135e2d886c50c821a6425e873f20510b867198aca842b144426b821509ae143c2d4835509e2489c317872f05c1085600b82150aa117ce063899712ca4cec4a742158b621b0c343821489af005c28785a906aa135c57345519eba2b9a278c4bd0b621b1434c864124ea40a41b691750c2a3d3c49544d7a3da16ac3628699123a49d41f48914842b08540638483118d0fa62418ade87cf2ba455d8a9125062bb200cc2ed1ee200621e5c7d102020a0c6f540859bf217ca00bc085002e095e179830d036e1f3210ac9cf105a24dc4cb91551349050e0b78fbc824322c4244882c802f021400b851501b7097c6e682ed061a03a406d823d24063f4207cc5a10afe135c32f407b846a) (ReplayFast.packedGroup 6 0x72c55c8c39142e30dc26b8c350a2e30ec3ce8bb68397033c07180f7015204545bb85ab0396088422382e10a2e1b2c2fa828c85c31b0c32486c50aee3a443ec8838851b280c0178bd684432ddc2d586c30c921b142bb88a10fb22f520e5c28d19ad04560428446815303dc07180cf16ee16ac36180a9075a04542f981cb0442145c2d586cb0d1a0e2400286c30d0e192444980f50ad605ac2204221875a13045bb901f158e13045bb85ab0d86404420d84d718c5072e36286a90aee286c2f18c551776145c3ce8c5a822b16ac362869916aa039c042843106da40a463c8c550982407c29e8c80815302a428b82e1022a130407b80cf16ee16ac36186490d961a340e5800522be14f411041cb96ee16ac36585f50d8a15dc0e5853700a2482c51f41cb94ae3e545fa40a98b52159c17d82e1022a130407b80e3019e2ddc2d586cf0cce1b0c32486cb0d1a19dc36286410bee0e2427d81cb015210f47d7813b03320db41d5805703fe092c18d8334887b10f442b40a98b561b142bb84d7015205f40b693388bef1b142bb86410bc629445798f95140d178e26b89e08acf0b8408a84c101ee038c0678b770b561b142bb869916aa039c042843106da40a4128915f0a7a36a2128ca511f2a2fc208ac2e101ee038c0678b770b56094429f85170b561b2c2fa86c30ace178c08a88e7108a447c20088ae8bc71b2c2fa8b1513ce447c2008ae48acf1b2c2fa8a531a9e447c2008cee8a7f16ac36186490d8a15dc1a2837709ae05f499d8ab086ef236c08a8b0e84a31b0c32486c50d322d54073808508620db4814825085c303dc07180cf16ee16ac36186490d8a15dc2d4837705f62b9c17085f70a7e145c361864911ba351c99d8c108a7f1b2c2fa853f07121b9407a884711621544476453f94aa354c2a88cf086ef2d54073830f08620db42fb808502a201640949349182102160df808481ef038c0678b770b561b0c32486cb0d1a16a418880f706ee30e461b8c2f24fa221c260856705f62ae41389011057210740e685e30a5e098428b853f186a1a5437645e3888e30ec0dd87228acf06dc042844686ef03dc07180cf16ee16ac36185a90ace0ddc18886cf0cce1b2c34686c50aee2ddc2d48447037614c40428f3305f60a343918bd6851b2b5c44f828d1959159e3249127019e16a466b8caf114203d42b3871715ce37c4670456799ba3c3467040f781c6033c5bb85ab0d8a1a6436185a901ee0eb42b385e30a2e183426086370712407c29f853d112d18de62a9275188118365bb85ab0d8617ce2f98ac48bc716a40678b770b56038c07b83ad0ace0bec365868d0bc609c43068e930c6e001420d8c688c6f1bac62d460d819e2ddc2d586cb0d1a038c07b83ad0b52159c2f186c30be7223c08a8c568acf1b2c34686c50d3237e407381b70e2e06cc042836d205218da1d6cb770b561b0c3438649112249ec62c8567190503de07183110b520eb407b453f8d0e192407a843f0ad6106c52f43ad887611c21a2caf509ae351207bc5a9019e2ddc2d586c50d321b2c34685f50d86192434380e301ee0eb417d86410c1a17cc29f8faf03321c8c1a288f48be718342d480cf16ee16ac36286990d961a342fa86c30c921a1c07180f7075a0bec5bb85ab0d861a1c32485f30dd60d146ad46eb898216ac36585f50d1a14dc94b872309ee01440cc81bb074238ec676460d819e03dc30688e7250623aa306c60d019e16a45bb85ab0d8a1a64365868d0bea1b0c324868701c603dc1d682fb051a2c543758ae4851b1b1432086c31f5e0a348b046eb96ee16ac362869924ea0c4436186490d9617d42008557049609440dd85310411183606780f71a9e4a0c6a843ad96aa039c0db8717086202141b6902904a20eb400283891826237c18a856a875b352467685371ee5094646d8d452676303a07bc0e30622033c5bb85ab0d8a19042d480f70a5e098438b82fb15ce3ebc0cc8209845a08d46ea87e081ef038c09c80cf16ee16ac36186490d9619dc36285770c821a642d4860d05f62b9c7d79161006e17dc10483890dca03d407b80cd116223b412884010c062a6c1d646e58d861a1c3628641087e45d492b86cd82063fe2104c21719e24cac104911d17e5183636186490d9619dc0678b5501ce06dc218808506da17dc02c8d131a8e4a7c6d245f79a9a183447245e3957a2b140028ac88a7f216c002885282771b1432086c322ea404208ac601051a14fa071c0cf022a038c09d8b770b561b2c34692d709122d345b08b69000a145c7cd413b81c6033c4968935126e24a4260915f0a7a24f2071c5e3022a038c0678b770b5604ec2fb8759019e2ddc28b85ab0d961a342448fb31892001462045f78d9617d424485170bee1b34516802f19411b3636284890d861924365868d0aee20642fb8be9000a2f722fbc8af02de17da09dc5e301c6033c5bb85ab0d8a15dc09d895711f63e544a045e38d9a178c3728c388d9b178c4bb45f78d9e199c68e87d7148d04ee2f180cf16ee04ec4b1895b098217da09dc0e3022a178c0678b770b561b3428b85ab02761b2a366c6c50aee241c7ca894c8bc7033c5bb85ab0d861a1c32486cd0bc63164448927b0acf0e242b58441087e159c80f85cb1919178e0678b770b561b0c2f186e5819e2ddc2d586c50aee12241dd8be68d9b35344728c830c1b)) (q (ReplayFast.packedGroup 6 0x5f60be834500120dd4228858d0b561b142bb83bf250641247ca903a877f3ab486484851a550eb63368e97163d0eae202929682fb0024228834506ea16342d586c50aee045400484530a1e16340be848518e6363c0288c3286eb16a400481150a6201f41a2913308a217821a2c517022905f61ba8c5082370bec28f80a8822b00242288115002e05f408d82b9a112394c4d7411b82fa448c3628699057200241bc845106da40a408d42b980120ae4103858d0b561b1434c800906f211441b681d0857316342d586cb0bea1a3436286990012005c814836d06f2114422982b9088e0b6430a89ae857300240be858d0b561b1434c902906da11441bc86cf0cce15dc0db830d0a5e3ccc5fc425193a6394c4e2417d8b1a00240be84510f4905f62d586c50d320024814836d06f204ea08ac115001209442c685ab0d9e199c362857702fa114415c88431f2a21ea15cc2b9180a489c8b642b99d220c548b68a6882fb16342d586c50aee135c0be8451057227947ca8aac857339ac86492c484a316342d586c50aee38c42c685ab0d8a1a64814836d084615dc3208431018645844ed8aa3040a392c565420788a2426a08ac009022a081c12882b9115a114424288ce8573002408a820704a216a417d82b90a2211441a28175090a3af45f143459b164a0c6c642b98b520ae4291431b880a341a15cd347015206643008ae3090a114458342518b1a16ac36286410d3240a42698451088e49d44288ae102ea3af4553420788a6002209dc451214904560048453022a16342d58511088e04ec55d84d7188d04ee36585f50d8a1a6493a8c7d1ee614e464041158b1a16ac3628699022a1c3461b4115a68e16342d586cb0d1a1b1434c85a905f604546238e4f03321c8c0548c4c822b4d1c2c685ab0d961a3436286990b520bec08a81990b1a38f4228915c822b1c8c0548447265631f2054c2610a5e0822015c02f147d0026004851b0151002601580090152117c5c980f7890a2daa004c009005602a422f8930819f3d3c3fb4009801200ac05480cf16ee16ac362869908be0de41b680f3a0523aca004c0a908be0022071c5371fda0f6c2a9400981c600ac05480cf16ee16ac36585f50d8a1b0c759800907ce2a644eb851f005e2a72004c2170056033c85d80cf16ee16ac362869920520db47278039097a00ac354864101e606744b591751d2609d48258b6506e20f7c00486b10c6a081a079c02b0152033c5bb85ab0d9617d436286a91522147c7e38a9c81c700ac05480cf16ee2d0c5a28e2f0b561b1434c8b4120521b2c2fa86a916862ce47e3851f168d00ae054851b01e6033c5bb85ab0d8a1a64071802b01ee045409d8378822b00ac07b80e3022a1e9209dc36d20521e9208ac4d7158103de01580e301e602a40678b770b561b0c32486c50c8231ec6418c5901ee289418d83791e9903de25d8c590f2e49ec1cf86490b520c4407b821505f62b9c1389011079217a415c841f083a2cf474c402b81c603cc05480cf16ee16ac36285770d3204541a28251005614fc1df84c10d8619243628577027605f499d8377955a11fc555402b81ce0c3c1bc836d205200ac0a8425184a240a42f1836d06f10d1608a80e301e602a40678b770622394407b83bf068a16ac1bb84c1027646521bbc5ab0d860ddc26b8b08868b16ac3628699068a0db48148ced090a34f21a2c5ab068a130409d8af1090a2b721bccb5516510c6e1b680591a26121486842e1862a39aa08ac0e31ac503de188837881e702a4079845f214903ce05480cf01e62ddc2d586c30c92117c07b81150443209c2428820827f04fc2448483115104fe4128481104103ce22f80f3132212144be41158912121c45540f7a6762fe2079c489090e33aa071c45f0153038c0678b770b561b2c2fa868d0b5202a40798b3716ae2d64223808505f603dc4f7802f0a2e2d6a07bc1bb0a2e1c8c5ad40f38152038c0678b770b561b2c34680f7027e045407982211676001428b8b468443033c07180a901ee04fc08a80f30a2e02a409f8115019e2ddc2d586cb0d1a16a42fa80e301ee0bec079822105c200147d342e193e600bc28b8b7a844313045bb81bb0a2e1c8c5bd915f0a7a2eca079c5a905f62ddc2d5822105c22ddc2d583ab07121b1436183e710ca0c6c92b80f30d990c6e1c485ab0d861a1c362864122ea0c6a1d5cb75249627ca170c4c10d961a34362869915262a5c4eb83891c9e0dbc0cd81a109f62a2c0e786270bce107c13e86be844316a417d8b770b561b2c2fa868d0d8a1a64110828d05c20db492b902916ea0e2472e820b08e10b8636186870d8a19048ba82e107120c6e8bc8169087d0b8634c8b7524ea2d82146c69909e108865bb863b0cf5045609f80a901c6033c5bb85ab0d9617d433b8b4516f2045411089f9051a145c5d5428da41614ec5d742218eca072c28b836d17564a7c5b5411596ee04542d5413f8152033c5bb85ab0d8a1a6409f8ba316ee16ac36585f50a2e2e945b48f730a722ea20e5c531037649ac39b91f3098e0394439413f97462e6c93a8b6881ef038c0678b770b561b2c34686770d8a1aa434c85a916aa039c042843106da03dc717811520522dd433d91150e2e27dc5b383db203614aa08ac6c50d3204fc5ce40f7973640a45d140a981c6033c5bb85ab0d8a1aa407b80a9022a) (ReplayFast.packedGroup 6 0x336c65684951975181630286088cf70c1c17887548cdb099c28883ca8cd31ecc3d087710e5a1c4c3bf87a689af135c832463ba10e3d0410e90a08a5743847ff82b12155002e005852a8c6f1b2c34682e08c6b1ae420846338fd2207a292cf471eb614947af46218a661ffa30ec5a31b95185e7628ec707423b0a295c52b1d9d17ce123832e8acf2f348778eab199d14ae76583a11d99002e00583a7074a42ba005c00b216513ee76a83a11dad0f061e08566886f3b4410e8ec287974c7c1a543b9830e0bb405d43859c7e018407482ac869b177c98840bb83ba177c18380bb03f60d4a05dc01901b607742ef830700fa14ac1fe84fb1c4a0ee41c285030a0e10947bf835d1ba202ec21b83cb053a0d3418985f7036a184c29c8d5d176a17cc54441b5918223dc0da860d8a723c4a2fbc8f31ab22a145d885f381ea1d3a27dc5df00fa37bc11bc5df060e13ec1a981ef046e45242c0857f05021c6c89085e3a3b60daa295c1dd0bbe01f46f7801901b613ec0fb8dd70a66150c8c5850f085a15d47208a351b6e13c477383a721d502ee2ef830700c602ec21880e900f34c4403c44fb89c614ca0fbc1f709f6377c77144f1a1fa43d429290bc886f019c05d8a3483bb0064238418788c2061c2308513032a00640ee852b078210dc5a88ca8886f0bc41e590011fd213c427090ff073610dc879452b999633944518b5b196216745eb4187830e144c0ca801903ba3fa428984e107360c1c17885d906a607bc0fd82ad085e3e5c29c90888a1b14342954187830e2cb46a041879fd2006406d851305e207747158019079613841cd85e3030d132e2bf84cb099a17a651882a68bc717a407a8feb1ff20e242f145e996662e9495289fa8bc746fc53d456b8b22403a2b3ccd919c914fe1ff8d288a5735046cd84952579143691092c9257913ee8c383a11db913c625084e181260cba26bc3a720bd134e8b590fa8883139c7bd9148883f107c21fc9cd090635f20eec59f04fe1d142ec82f1060e07740f08c9a887b11141b5441f88c246aa127c50d049d106e216858288331cd467043e98d02136481b4345a07216b2170c7b905c20f241df83e7068a403c241898c87cf33a4241897c87b7358467e847f1a110f2624084891356263c80789a2877f1fd44c243bb819a0eb61be83ab890e120c67c43758756001467543459a0a325c8078cfc86730ce42448900867323f42418a4081a70ce424480d286732f7c241894285c3162c97984831cb50ae68c18be2851b122c33483ce84af38841c386ac84a3162c89c4173a6824d0c065400982e60022119c1991d010026004817c806f0c8437840098012118c01b8d628413019c0318232835304ac70241718112372208dc6330d6100de0048463006d034e2408946806f00240b880370236034c01b8171002e0ae2069c58d0b5a1b142bb80d3061e44b458c411b82e200dc00480e1023606a412b8f0f1d22185c53441a98b1a16b436284bd1c720db42188bf908324c6208dc58d02e200dc08d82510012138401b411b9c72046c71e40cd89121204242899e815b0a347b5403782e64654004846302e208240048107015a16342d686c50aee00dc243848907762f8201bc4d1006e3f82056c20902e2002408384d1027242dc01bc6010b1a16b4362864122c200dc13886c30c9215dc748831526921f0c15b80ad02f606a431080cc851b12241f442098012118c10490b084a33bec74889048413135c8ca417388c600220b8c00908c6311208dc19906da0bba08ac97112d903de240885081a71ec46fc837b01a503ce07280d50d010026004811501e603dc2288b9281e705cc08a89310012114408a811b06f20db404285b10d8a1a64079411b82e605c408d811500122cfc22985b10d9e199c36585f504122a8454a931715150826104825113ea2cac6f18b9884a3094443091e1106d09460ba8e6b0fae4832104d07d16663a3c5d9417da3be46f20b8c00908a2145c0b8411b823605ce2288008823700249a38115023616c436585f50b520bec0b881bb0a62143c28d82090496071c373855716ae2e441ff8b6882e3002408a8eb3084616c436286410d3240a41b6843108a6030c2239275051a2d94065904a8237114428885a90a2e16c43628699268e046c0cc8e4f1e9104ee397816b237504560048451022a0b8409d81711d7a094209dc2e1022a16342d586c50aee1a64004813b002e05f209dc13b05c204542c685ab0d9e199c36285770c82002457381731f5d04ee17081150b1a16ac36285770672005c04280e702761d6c9a4433980124d1c17081150b1a16ac36286410b520bec57391610186114c2c685ab0d8a15dc30e42e1822a00242288c71090a312a128c94f090e301a0bec08508a205f446e8d8905c230420bec37901ce0c3c1b681511cf604a49a48c1882e711440b9871f180e12145f3417394d6211c9a88a0e82770de41b68c1100b2306208ac115002e05f4004813b08a20ae208ac17d022a002409d8173068a143c2c685ab0d9e199c36191270d8a16a417d819504a24a0c22887ed0fae498c8344173822a05f409d81730011094632083ad04a212241ba41738b1a16ac365868d268e16a40dd850f023614c4367866705f611441df845304121c8c125817306710efe22882d886eb45844c480c7116504ee0be813b0011))) (q (q (ReplayFast.packedGroup 6 0xd942a480091e32437c865822913a100d6217845124be48fc156908d00690ab60698959062a033a153c41103ed09b60ca80091e3236dc871417181220a84228846102e20ab415387af033206fc141836d049f0404194824f1e32060e0c19260849f2dfc71d86c882e3024423084510542002419487d11e3240641764105820a12dc1e9843c820b38942f14091854202440418807070a0414046849f02e240648a187570ef21dd43c441718df611fc37b409181221a9c7058281146215ec0db85810aea14ac2a182a106520a0c127842f05621154080826d060e12740b888b910be442c88283a71ddd05c6353824f085e0ac422a8e0b05420a0c080826d03ee0bc4289817107350c1e2a1840c85e30ca480c824503ee0d941f083aa85630a8423883550a460e4c22041c788aa43da048c1c7012108a61838e451c923d5a0e3c51d0542076a048c1c703ea02420edc00921ed071e04881af037a17a401182a1038e142404881bf03b615bc11485230b66484a114c59b0451076e2178091053a0a840df81af037a071c13685e908b60ca40ed852308aa086c03e90191ba207dc96388b91dde44141d19108843709142418487240e42920edc4cb03d9071e2f4802301f902461529017055a03a4150800901220e1407e81c70a3243da0e3c03b0af616042ba8a3502560a8470f809d013e0a0417883291c3e021c0ed852308aa479c2868329048a27b455481c7043e3d4c10d863b0b9614dc1588bae85e30bc42ab450da196143487042f183d203e2048c2ad085e0a942c085750502405c890857f05420ca400480910a1e1464206819508e236dc178855d159a08dc86f455d8652184c42f80bb22190bc622582f081230ab4150822f012209b61948acd203218ca048c2ad054a10bc140826d03fe024429181db08aa021c0498415073607da048c091088109b6150842f081a07dc2ae852308aa0e6c049826c8abb10bc0fb83930aaf144c2384543836e1444054452b870a00ec04e8087007d135e26b8eb48a133a0c040822190be0ca409a8e4d044104f6194813d048a036a278c51d08e1071e286852b038d110620681f6887336dc87f44379a5a12244ea442987c210664c583078906340a176c831091222d20b4c16920690a86150845f00310a8617682a100320c1c153871b0b02413c21842a18032147c07382a087f307bc1a442a18032119417682a1062643dc1f9c2d921121cbc6b142a18692092c02541b5836a23ca0f6c07d0b0502d66a193032602123c6ae40798a2a0b6487b817d21122fe43cc83da809746ac16c90f72396422200cc0190af616f4025830705da452c15381ed054100661768018807f4b9c1154019809600640fa87448033494400c804b060e1c6c8c581bf0a8615d42bf8281016a048c01e806106f6099490184e8803301e400c804b03da00fc03086b9069101e603c84550e3645240258307055a00f403c81e903f6148c07c85f306910f66034806307c21e82025c04b060e0bb4912828300960c1c07383b9a2c605420c1c9271fe9012e025845100f1012e03e804a812314240ff404b80f2115402583071c1e494429192f1060e383c3a2819900f217e433480171026202c40b87fb222e1e1a025c04b08aa01e2025c09103de01e421183b907b20fcc048825f04ca01fc12c871b0496494420682ed060e0cc48a4857500960fe444584190e220f042aa86b70306494c11b90fc883310643668db709e2424c8608f55043a4b7a20cd2530d9617d416c8557080a4ad497643d985da02441dc925100f2108c00c871b060e07bc29182ad2292110407485750afe197c178c2f108510ee638d82ed00f20c1c1dc839309963c9c141828122410ee604881ef060e0bb4928840d055a10bc28786b08123494417680790772150c2918307055a06f438d81e1060e0a9c00c865f050603f404843b9a4a20bb41dc8281053a07fc1ec824306910f6692883b905da03a438d865f00f210342878393032210bc0fb43d58746427a1dcc0d701d21c6c03c918b0f92148a1b5c5a1070e142a025c04b1fa90d1e0fb81c285e3453401183d483bb10dc73b40db83ba036c1d183a7220d07768818ee9074a44020a0c46f068d04f66e28e6f0746050405c81dd027a3dd2108c3a7074a434a0eecf8307463e12048c57501f20e4c21c8ca680f301e40ee85d9060e0bc407382a70af637bc3d8804b012219ea0eec07905da077421a929b0f3627220cbc211032d08de6718ca30806333203cc2ed00f1061e45188990806227206dceeb07423bb203cc019060e01e41c28265069a19ec23840bb8d5a235420088aa80f30c1c06d81870bbe10643a29149055a1c6c2bd82811e2e01e47bd866d0a6501e60c380bb00f2177c1e984b680f302ec372841903fe09640c391490af63c5c2ae83070bbe036c15680e900f2160438d82810bd2084c2bf836b0a660fe42878e0121d213c46e983d90d2a0ee420b86370b5502ee372841903fe061c8a4857b1e2e157423080db0e8a08dc71280170a1e064405d843e8dcb061c18385df03ca0d4a366c3e11a4910660c3830708311ac60fb8190883f2304465849511ed10662ef918e830f0064238851d030d036e00c80da830f006423885a9030e107a1e0c3c1083117a632f85e88d5b0ffc20288b287730ee420f4695994a325c24a8c948c13) (ReplayFast.packedGroup 6 0xb609582a1001200d417a8db706523c640ca82f3007e014c0db9097042e0e7c14581e703fa42b4778802d0c0a016a029c00900a504d64048554811f04d4436808f13f904d618e8f0d06c61b7c0b785f52416212a047c16f011d014e1cf828b00a623cc6478bb1184e117c6cc84530e323562029cf1900a630ac6dc8daf1512324c5da84bb049a48742cb8255066a080c33086990aee4c647098e7b10460d640d083e3015e19aa029cf19027a04d40b881a70b1e14ec37884bb05fa1b6c36e86df1e261a6434885f51cf613e427b920b00720f8c0bc8053034a188c33741a7974e29f413b824d0ca643343308577060211d46bb4171983a284c29d86f1229e482a09ac29d182a04d453a413d990a31fc5a48a29178a14ec37882fd04ee1b6c36f85770bea472417f41358fba1b82095c515007d04066c084811a5103e60048c8b169228a47eb8bc4812300245448c2b1b82324c5da928f0e79020622f90f680f3254c2448bea807f00d417a8523006a07f401f830f006a07cc0738081055501569168d6e807f01e401a82f305ea0a840fc81f303ce05c4194821b1e3201f409e836d085600fc29a83b51c3e0a0409582410ce63df4726843f12a626fc02a890a807f04f403e845108560db478c8355100a1b543c08101026a03e401f830d1f72084c0d3821f067100fe78c8329055615d42bf850b07060ecc7ea8093008e00fc726934b012104f61948f1900fa11441aa84310716109c2e28101087e091428180db03b60ff409e8b7d044109162be85730dea142c1fb83ed096d086e150800882e300d40f9807905420bd41798297053e114421787d106520d540048f1900fa086c06d83fd03b604f40b88b7d0c1a10fa110c13d0c1a05c210dc4ff0a0e4baa0b8c17111e5076e8018e9b074640120d4c93b09122dba0d3c33924c2033c7e0895901ea487420083e6827b357447b80f5176903e647788f311c223dc436841f240101e601a82f500f2148a040c30f05e101e601a82f505420e1401a81f303ce0a8417a82f303b62d542388079202e039c1778df9162615ec13785750afe343c2d886c50aee05440948301207644ac040844e80f3039c23887051e32039c589857505de37e403c80f90103011c0ab40798a6a0cfc653848d014a0ac481d848518a20c545b8403580f200d418782a108c611a40ed407980f2147c040836d034e01e415083290a3a145c40290d7027a06a20dac501055104f62288101060d020603c851d01020a8401a8329061e086c004806500c63c64726872a810310bc06b81a908a204040d3803508c2169c15085c7061e01e422f82a30a2e0d540748329061a17042e280091e3206d42288081085a036c51a8871203204f20dad13703f6459c03041a9854200d403c851d070901060208060834f144403c413d9096238445a8373043901e603c846505420ca409e826c8307002454480091b7e30ac6498f95176904f628a80788103111471284b680f301e4230808105420ca413640818542144c040850f06a9020604081f5054200d403c8513061a04f404082a3035e06fc0de8463000611444028035054606f40d7800306da06fc0cc830f0542093a09ec009011602340d34081806a01e428985c50542020409e804108a2118c1de8fa100c104f60048f19065210bc22882a908c60a0c0808182810300d403c85130b8a0a8422881a9027a03a4070808105da018209ec7910551020622880091e320c34194830f01d203843e8808107fa406409e40818012020421441a980f2114401a82a10a26002478c830d06520c3c0348dd708c606a40da821b87ae10c20dac451020611f40048f19065203a489b80611c3e12cc04e90cb0bed06a622880db07fa0fac09e901926b6040209ec1b511dd01e61508035061e0c3403c81bf054606bc0de82990352170409e838106c216d4291413d9f7610342188003084a109c2118135011a19a41a881f5027906a61508009061e144c87b4079854200d4186830f0726144c0d482a90b020a0c0ca840d065210c422a84691f72495c0808135093a088474181fb0a1a0914566807907622aa20d4c3930a2606541508329043606a410d83ab05420e4c2898195081a0ca4217829b004a0e641dc429b806a10bc10d80e907560a8406b829b0726144c0ca840d065217042da83650773036c0fd849d0a19086e01a82a1061e086a1d5c45507270a8401a8385861e076a1b2cdd1227e4852196ce11247e458c6ee42eda26e3e8210ed0c3212a08747ab4035806a0bb49124307a0ba056c7fa41a78a92069a176c03505da0bc614183b885db039c01a41ab81260cb20d3c0670652202c3a08785102e204c78c8e188003069c00081aa8563303463b831517310ab604380890a950a9615d815680f32fdc982832125422eea01ac03508c601e214ecc151b5631fc6d7928b1b4108de0048db71b72321474b8ba680db34b403689d48453445c11b4079806a01e423490f680f300d407087cd037e066422b8b7f0f5e0db471d909a806b00d428f803508ca117c03c41a98782438a0b8cbb101ea3562048cd2919ea2dbc5258d2d189e0934344403582e200d40fa82a4806b05c41c2809108a2027c01a805fa47e384201ac171264a05c41c2809f054200ec041805f0cbe06a404884510206027414e8089085e497c2308087006a)) (q (ReplayFast.packedGroup 6 0x3c8436585f509021ee424489a5247a26aa048c45f0121034629b91ef04a2155456e8a3f16c208643004091a3ee1144047c7b9011e01ac1df91fb07cd023e244848100a2268c29b89a4810b2d8c56f8595115102064a8848917d100c60bc8033006100be5268c511a4200bc693407998864744620406d940a122447c401786c2000e89e8478800301b422a800300da1684150800105be09fc0ec82d3002e201c001827f0542168416f81d905a63f9430380fb01d21f2200bc2a1000601b42d0800104fe0b7c0ec82d30c0e4bc400b82271bda17e439587410f0a3a84405406d8006144c00182a100da000413f85a303b21874403860706560ba40498247011d01b603680790232050c036c46300020a8400185a304fe01e40ec82d31fca181c28787a3257e013c266801b001e047201aced9042213ea001c07900061c0401a40538106018201fc4010635000e001801708a2071a001c079006a00fc2cf800304fe035c07092bf03c201e401a803f0b3e000c070827f01ae4afc0ea80e90a3a08e42e0852106ca07a42178461081a0d1a01fc01701020a8400b803f037e000c0708079006a4bc4074816f035e116c06b849b033209fc06890f700a6176c217806d03c24afa036c5710209014e029812f0d321ad46db8090807f021428f800301c211c4150801700f200d4978816f000603a4042851701a2037c07092610472171c352803f00c203e40ea81d70222476c2ac806c81a3014c3dc8373083101b60c6833901a62564036821d107a3d840ee406d81a20c6403685248223171c2e28183024903e6001842d01c203a403c80350472171c01f80610b8a035c13f92f1257e15c409681051461037e217800281a336fc64583191845021603c8003002e02140888d0e810b00d411c85c701d2035c00b92f102de1a0409f400380f200d413f82a122ee37b42e081af037e06f4001859f03c20b4c40380f8800701e401a8ded22ee021400b92f102de06fc0de81af0b8209fc00180f906da161428f86c90f72066409786970d06037c0f780d11f7e0f2468f418391a21532029c18300a50216150801700f200d46f681bf12b236dc0ca852308be119c05a849d24c2021484241839bea36ba0b8c4050ea105be405872b0f0a1d043e5877f0fd5050e00b90f6827f10bc274413d883212249a5412f89b638dc25d8db282431a2c8a9411d88be25e206fccf5090234e2068cdb31aaa3efc73d4017802e4bc400040bb8176061a00bc0170002383c2e381bf04fe0b7c6f682a1025e13a48f98571098e048406f80d1004e201c08e82d48243005c0df800105be383c2e3812f23e613a428d85171bda09fc36c84c701d2035c090412f802e06fc00082df085e37b2090ca31098a44fc041866900c20a9a00bc0170a220482096c25b032d00fe134803e8243000403c812108a2115c3cd82a108a6422484d91ab214a070c2c38e3906e62fe409f865106f9048615080790002105c097812d0b561b2c34686c50d321e6c00b851f0d920b840908725028604f4625414389124cac4e1413d9a4e33c44c3932917cd04b63cd9089235604b429e83da825f000403c80e11bda06643cd8463213638f48d5412d882e16a42d586c3224e2fe48c689590632174a092c5c503ca1582025c2fd0ed604ba00bc017000201e43cd82a10b5204947e0895906720934228804a824b16a420b85ab0d963f044ac83390d1a17d4126911f0096117c3dc82e1080201aa088c45f0a4503e61eb8003190e45640da409186723f049058958811f145437a407985be0006000851700f102160ba816f136901e61508079006a0bd40048f1880f3021400086e304360a8401a82f500f230ac6d78a89030636fc69686590d1e39a46c240798002021403c808f00020c3c042845f08a2039c1bc8157100a4994196408f80fa331203cc03505ea086c0d48091011e00d417a821b010a01e407c89cd024a242a07cc16f066e4d4c331812d0c9a4ccc2288d388123023c10d803505e60bd4441884b10da09dc2c988ef1fae195c2bb864d0cc20adc0ad8336811f021400086e3054200d417a821b16922f1464982f3112a021407c86570c9a4ccc2288c5c810b0a8401a82f500123c6400082f3012202146ce808f04023cdc9474085854200d417a80091e32000417980851b2e302c5cb88d70b2609dc0928a6f1e6e08040888e4a824b09dc2c98fd70223195c32680f1056d0216150803505ea00240424091854200d417a800923ca31d2047cc2b11ee2ed40ba81df22390216242847f1a05016e9038c6080a7369c68b8da11b5e4b346b7403fa09a1662016c1251d0a0e9c0884001806a0bcc17a82a1005a06fc00480011b7623cc6478bb11b82164c613850f1b6e3a5c7db86db0dc205bc2bb866713a23f5c187846b15090006016851b005a0214150803505ea002421b828b005a13441508329037e00d417a80091e32050c0ca8db7212e0bcc02982170002186c8d38531007e016c37886db0aee1aa40fc81e71fa242b410091ef026e4474611403f80122d2461e8593007d014e0048f19012204f404786f10dc2199c19a824d00a5050e287802c827b00246458b4901f214e42c986708257337c65183cd1981023e0048ba7046e29f418e90c680b7002411b90c511d22e9c0a189c680a729f4485853b011d00fe7898401189d) (ReplayFast.packedGroup 6 0x42248b986c50d9e41cc8528bf90c8215dc333831902e612a44c0416f819a05bc576898d17da09cc0cb858b08a233da0cbd17d018e44ea0b7c0cd00d645cc36786670d8a15dc32086c30b0e0694241819702de05cc5ef416f88c605ba0d2c987122a3ca44a1419795762ee46e180c708c622220b7caa70ca2214208dc275023503360b7848901a603340cb8e390b16161c84484511339065e4e7818d863209240af85fa82df01ac24482bd12ca161c71c80cd86e6033422f87b880d701ac19883d1075902a62009025011f168c0ec853523120ea2035c46300d60214364406d83b22bfc94880fe80d701b403580850b5202a422f808e815305bc054924b149a122448640a980d61d1405441878a76457a0b7c06b0e8a02b2047c2e30bbe0c2412f86d1069a023c7c981fe811f097c3a180610456004411f406d810a1b240c3806b0e8a1144288808f08be105c036816f1bc901b68db8279031a291c4b5806c831b45cc3628699236e12249958906830f01ac3a28451011e117c0548af90b1603862d5851102de1b12047c2e30bc901ae23180850d92023c04280e108a2117c000806a81c7000405640e181c649b42d586c50d3219040c39029031a117c070418d91662db47838988830f23b44e58f071755038e0008f8081c30dcc22340a9a2e61b1419c8f8b0159023e288808501c61f6c184851f08ba02a40c3853523ee117418482670b56023c18985b6811f1b142bb86410d321b2c100852f000244a404780e10dda183c6124187861214bc13385df069e047c0bf412d88ae04b20c1c47f269d050e00086c0825b11a471140e3810a04b428f81430002038a0b7c6990305050e84d91f70b561b1434c816f028504b6042845f00021b248fb85ab0d8a1a64096818383063e2c0a1418395da2c5c9958ada82e31b54144416fa3ee16ac362800102dd050e53f8143147905be7c5907282874cac52640e18002038458b412d86721b248db80ac81c7426c19c91b720e503860008aed26563f6a047c8e313822c447838ba080ff14e42934007800e024403f40858a1e00ba03cc1f707b100be042802f216e04bc6228319231900be22f808f0a2e0214017853106220824070836d08a2105c2d686c50d961b0c35486770d1a17d4893868701c601e4096819702e104b66ab8ce11b6a4a7c6934079810a105c2d686cb0d1a1b0c893868701c6105c2d686c3224e1b2c2fa808f062214c4042812d2376472c29c824b045a080436986091ee601e40b78cee825b16b436186870d9617d40a140e3882e061c938818301c6120465f8d75201e34da071cd531af62b54644402f811e145c04284a50272000422884170b5a1b1436586a90d1a17d40c6802f082e16b436186870d9617d434686c50d52050c6fd853901c604b491e860881c7038c26084ab09ee0d6c088c473051900be088802f032f038c6ec4143a4f2050c7b984810c7106369398187090232fc69b8d75201e35ea0c3ccf31a56348c650900f1a39060e5fa8c1b17ae36445ff408f811e021428b90a521120c7c1f9408f88be023a0b8ccf71a420014652416f97ca2b5467e41439a3633fc6c88cf0827f2c7c47a92dd185104b65238be515ca378c62440f38afa03cc21840d795ce27a43ce8ab6810b146c042825f01ae143c2d886c50d5246346b183db216e14f42608e6d02090376072815681af037404280d7024b099408cc11d22c632f408c411d8616327206ec50f025902462ef84b708a248fa042c50f010a04b418580910a6208b411a823d05c607fc01d80dd05ca05445d6823e812304b42d48085023a04942e185bd0f7a0244274857d098e10c48cf80e501aa0fa2048c0910b7a0dfc1bd84d909be40dc2384091861603740ab82bb01210496092812d010a0474185834b062604be6b1918d1c8e0f6a096c12d0002023c28b85b10d9617d483982d92356070c8448bf90a72161c2a980bb25ba05c2047c451082e145c0478fc0825b145c198846308ae105c2d586cb0d861a342fa912705b246ac0e1908907a214e41ba8cef20163422091c123054904961718084823b0b8c21a41199caa1d2a048c2e303fe20440934085812205f404880850a2e00242ef830b211604742408118823b2dac2578b7082332e1c2578b8c822f2a442428a948123024408b80091ece08042c685ad0d8a15dc7ee90b6822f02440428009061600042c691950b5a045c3628d63216e030c2bb810524563dda082d22323850346576855115b5024606885310122002207cc25f023d0346082858d01f216ac36585f50d8a1aa4000845f08a2044408c8ca501a2143c69041198d9617d436286a90902038c2878d78822318bc6934105810a03e4004830b0bbe12bc231858d0b561b0c343845108be49e40828cff1162455467841058902014429d850f1ae503e628b92730a2e16342d584630d861a1c365868d1206114422f8fcb090235ec69b8cbf0a1e403c6ba40e98a1e2c5a070d26b01e61cda04ec09d0469037e56d840115d9021606f8009010a145c06b82d881bf0024042850f1ece035c10091ab0da626ba06bc531012301f481540858a2e021416c869b010b0004042809115d22db44c4859508c622ca048c08524da16ac362857709120d9a042c50f012101ae79086c3224e035c03583e7010a2634934897e810b120c231808481af)))) (q (q (q (ReplayFast.packedGroup 6 0x144c6598caf0332021465584bd196a161c8b986c50d9638e435485f50a2232c403f8c9480a70034029412f8cce191c32d817281ff16b48b980fe824b339c61e831917b103fe2c48cda81af4b4455c40bd8ae215fc0f192ce816f1ba421840b581c20022059cee11dca11ec75440a385ee3832049d27f169e0902037cf891d7e042c7e7406b87360e640448de8809b11c4289806b08e2086c017804d08e201bc10680b6809b00bc035847101261474051804d085e103405a404d8b3e0134188870705ae359c0a8404d809a02f2051c02f00d611c4049851d016610bc24e840d014607dc2b3804f809e450a05ec1ff0caa02da059c02f00d611c405980938736024c19580b68167147405e406b89e201ac0ea802f03b211c40f480b301ae03540728027081a167c051842f048e07dc26b8dd1058e0b0c0ae901881af0c4438380d6816707a420681d901fe4b841cc80b281ff02f41cc82c701af3a0c05140bd881a127405180bd0ace3b947d280bf821e419a05ec49d1de63a1c3f680bd15f622e43f789b6817b134c772406b83b2148c2cf81e900d61604983840d03b210ac05ac1f7048d02ce7d483468147127420680bb117243ea036c3f10a9501ae0ec85230b3e0eec0358533081a075c0ea820f03c207940f4849d048e01b40728027085e07dc2dc8dd1058e17241618149071d01b629181950a6610c492b85b90b9201b40a5822080db053c03687f11d0501b620680bb046e433c0e28f5080d70a1c8ad402f800e146c003851705c601ac003814100da143c017841705c606640e081ef09ce10d40c280c307f216ac18986c50c821aa414a8ae71cea04fc06b8b1680d701ac003406d85c6001c0358141043a08d4003406b8a3211c2003c04908be001a024c0070a2a01b400380a305c6025474a804901660eea024c2e304ca097c16887f10162012418580e52471012629090f701d6012403540a383ca01b204ac573042501b63b18313000e1484171851f00d902469258b0c80db04bc0ca849d016a10e202fc0cd21ed001e02f82e3000e04940ec806d089a01bc04f809080db177c07f800f00c2027c7d0405f80da0b8c00385a3024a177c706851103b202fc02f833d0266025437c80a30c4212da051c3fb06bd025607f80bd009e26c202fc2e30bbe38342d181b703b20d4c21a81ff03320724279800f009203fc3d48e8312be20c440e8833251a206a003c06d024a02fc00381fb000e0b8c192821f0a46025404f805e800f0c9417182450bbe383410f84350a46025420580070145093e066813c80db0b8c05f824f0b4601b2127c2e3069209161338522824b11c405fc46105c6167c2898245002a0b5c24e80bf0249091e24e81950782159c87f406f80c201bc5e8424585c617640f283c3077509061fb84b6847317640b441418a6206ec7b3823d0fa904fe09f89d2812b025420481411c2108de41d8838846b146409e422ba39a129c73c4229a62610c2026c59f08aa06dc10d81c9009a4162113d2e106b9005600a915901fd088624e840d100a10bc07f8e83017622e484081592079087e2e185c706a502ce185825f04ca087c0609163016628ec8f5415581ca0554218421f84be09946ee8342816f02dc8fa421d8bbe4cdc08c421b8b3e084e2be85810f4508461b991192655071e14380b1038d081e79e920a840728f40cf8ada83bf426484e83a50c2d077675b904720da12d483841db8452366429f8ce2838f07647f241bf8092072206ec5871ed101de03b80dc837b08fc11e82d280cf019c4ae41b780420a140ea92be836b08b411e81fe835f19042bb810482230d5c08840e1800203820d4c5dd2679069e039925482d3097c08b4125824a05a47da412582c205947ff411786160bdc1a9410581964cbc3e740e1822e46340828125042e0384242847f16c6069c5ef412581c212145488aa7024a187a0d3d1730d86192436285770b0e0c8479681b481c3045c07091730d86192489386c50aee041410b81a7035e06a45b2813b036e2f820d4c0e1022e04140d381af035245cc36186490d8a15dc10b8b93180e06de19081b592d6334430741afa3b234320d3c11701c245cc3619127020a085c585813b16162a548b986c30c921b142bb8587155a0c8413b81a6835345cc36585f50d8a1aa42c38776824b12442428ade820b045c8ca924b0209045e22f812504be03840d28ddb09c2139408b4125834a04940d28ddb065e021c08c411789c218d497240e1834a177432580e1022e06a42c68b0d035e492c7968a14835306a455041178a3e13440708447036e045c2888ed322e61b142bb8587036a46dc796896b14f106d65738fd71f85045e8b986c50c82045c0da8a0c836f45cc362869906ee46dc5079275140906d6268811722ae12148db89f081c3069413385dd1bb6038499e811f823e138428892b281c306d422f845116fe03820dac1a504ce376c18985dd225217ec29a848d023e4b942ad9130835f492c54141a9a49627fa0d3ce4b0f321ce415a41a5800202b40cbc233019b0004066808524620334042819700d6311c571898322e6069c15c4197819a02149188197010a03340d284891326162c2d686c3224e264c4a58ad51341069e36286cf0c8215dc3338172834b03340428206832f01ac04280cd12f505be0ec84ce819b000403580cd02de) (ReplayFast.packedGroup 6 0xa1613085e084d309a48ca4283810e1cea113c22707290a060fc81f684f3162c52c42758002074a092c125025509b67e48eb902163e0a134ca0d216d09767278ae6826b37e409a425b9f16198435a923484ab000417d425384aa1b0c893825b1102094c43b8885110621fc24b91ba84b7145c43d887f04aa1b1434c851f02c249d443a4255910a45cc441425388a242da128c2eb00021154232804c848f03e4355421384261bc2122c51d0e8d077628c827a82c322840b0846120a101ce98c847700e505860ee81610e8e145c40088a504f6229c8b9924b0d9620e4188852f04c21444376853d113d0586452816104f6229c8b984bd0b0e14e436286cb1c721aa42fa85271131058640088a509a2229c8b9853923961b2c3619129049617d4893831302c222746ed8887241e0802052c539225205ac052424182ea04520f8c3ed03e101de188807684570c44943422181060972100c27b0442146411a87490402145c0a4822a84031d248b986c50c8208040428199251a17c414a42018a2e0524120850f0a2e1d1c10080fe848305243a3830b0bbe0b8c115850f07821e52100c6c50c8208ec5ed8bb714060934100850f17a508ee09f8a0c846b08d43874237827e4a3211ac517029208ac28791730d9617d436286a90e8e0f040528553094e42dc6638cc90f3a28ca115c74717b628f4670850f040a1b4c66d422184f62d7c1108b5d010a06649468b2284432d34242846116a5087e1858e06843b3984026421b85c61b4210cc849216d084e25d853b0db61b7436f86990d2217d473d86110742154a103c5970a760c74103420f8642058a09dc1d302762b9a106ce7b0d2e449c378816b1cf105c64028170840314ec8e741ef88be10420f2c46508be343a0f1c1990199077600080f781ee2152095ccdf0256415467341d7949214f452341238a72048a0eace3915cd074e9338b00838b14e419941b3835e1b120c8c589068a13e2009c025002607220c2c319225104b6233812c81d700040754177800200bc0814167a08a0564813904502b646447ef4163840a14e417f85290cb6158c3708e0282c314e47f191ba80e7165c29b84bd06421e3c82a85cf0c1a1a6436e86df09aa1a442fa861500e503e6289851d0a8e065407c4147835e1b6a09ac0e70365048e70186df0bea1c0c09a8f6e81b30b8c70640a19aee120468f40718b2214e48e3406380022b9a02ec0111235015e7e9810f1ed900a612f80290616048a014c05d05ee099c1328029073e015c0fb825f03d632da02bc3ef00ae4a6c050402985ee0994133802907de015c94d841280af399c129402980ae00a417b81fb1d69015e01482f700ae07ec76f805d9cce018a02bc02905ee0964133933100ba015c0ae81fb1db501760fd8ee709ea0794764405785ee015c01491c50cea465c038815b03f6017474c4071855e056c0e981fb1d320b24764406387ee04ca02ec44901b1015e014818505ee1a72014c18505ee099412c80570052018c0ae815900ba40c486e80651bc211bc1fb90f9089243b425a80d9059242a202ec10700ba180c30c83310272018c0bb84a502ba17f48d391a30052097c038838d08661272038c4a500ae0bdc22480d9055e12841fb90db059238ac85391932171018e17b818520c6041c17b805d0bfe0e4409c80711c5a051c0b083fb0266018c79a416185ee41a20a3c139020e0bdc02e85ff072201c4716814720c23cd41fb80630265051e17b84b503ca411206ccd9f098501c617b906480530bdc02b8127030a041c09c826500ba17fc1c88163005201c40328147026611bc0c883f720c60364716906481b33cec25a81e51e6101c6014810700ba17fc1c88185027201c406c816702c207520b3d0231c5a3c9206cc2f720c501c617b8057024e036412f8265236500a617b815b02b23ed4083805d0272056c0b185ff07220bdc02b8127030a09940328147026611bc1fb8ffb00523c8c78f84b503ca3c52014c02900e20f747fe4163820e01742ff839105ee015c093818502724a6c24f83f707f6058c0a3816702b6057478e90071c5a40220b3c1c502ce3f340eacfcf1c5a3c420e2c05703ca07720c8d07f1e7e00a47149082830b01a41fa8132804f009c26c925882e708ec468414f8626151a0a0c271063a486a097c45500fd045615f931480ff01fc0a040ab827e180203fc0ab1956145c0558cab0a3204546588cb5196601fc65691730d86449c36585f50a7644a41899077025e30bc71a822b0496376c654412f825e32d20a4c1bb010904be5e5807f20ee02ac65582730632052474485cf03321b6c37085770cce04bc94e865312da08041258219145e14c4379414980fe32b429e8cae815701fc6568cb520ee2f2c0a480ab029e32c2055c31904e612ec3788363265a1b6c37084ad0d3219042bb86bf025e1354065934101560d641f184770842122a0a7ccb5179605240c6851d196505265e5827300fe134465a9077195a30bc0a48cb3032216b494691b70d8a066451782e30aee0c240a78cb1201a4bf43ed414f8a760c8c8944149829e147465882f9029232ba0a7cbcb00fe32b41848a2f0297067c50686450d0a384a0a4c07f195a32d42ec90770f1e3cbc64a41139f16044a0a0c001159d04fe0cc808480ff144c659807f027e143c655413f995e12f435d8cb480ff)) (q (ReplayFast.packedGroup 6 0x1a64670902906da12f40008e8104061904361802322ea01fc2c5879317b505be3a4816f09a202ac100416f8a2e1d1c0008ae7014a2b6a076c0ed046a09ea076c749016a0004377870b01da1d1c28880ef12d61c82076c7490b621b1434c902906da12f4000870b0d9617d436184d1002603b4005807f0b1618f439040ed81da28cc3518a2c82d73294240808882af30b42408c3082ab00ec9718156820b0c6408240cf815a18040674153a16e4ccc69e41418b621b14320813b83c6283208bc0e1213500a60148116821b3be480a810d20f504de14a8a0d129a031c43e412b99de1204699412788c2335469f412585f2000a090c58f0a7612ec342868d1c2604dc27c40ff8a763a340b5912881fb1604137829281f709348e58ae681a3034456540ed84f6004c51e40eb940600045ec827b17b646dc55240e795b60c8455240e59d06049c93040db81aa1d1c92582e301ca08cc06d40e59472029451e40db8676033206ac51101fe1b0c893800101aa2b6c5738ad72086114403f849515a1035606a80db0bb6067c066864b146e25ac50140d59d02000456d917301aa1b1206dc0010332144406a86c501fd035634c864104ba393c5068bd48193124424a8b72818b28749088a5a813b145c5fd40979602298c9258d6c812326842448cfa81130224661845f012d02260448d8508d20272044c0891b0602442888d78812302246c185b10d8a1a6428b8d7126563412044c09d01220abc0008b05018a143c6b8808906e63412062cd7900022c142d886cf0cce031463680c914ce05246b8896b180502460008b050b522e340488601027e35c2064c24d0fae05743df40c5813a000458285b10d8a19040628199010a35c40cf8a6708ba4632062c00101922c1204ec097013a361400092f30b5e1b143208b05018a35c404281990193283460140c580022c1446680d5018a032404e8d8525e616bc36286991a0a3a04995927506de06746bc85eb0a221abc6c1854100a1035604e8d8500024bcc2d786c50d322c14738917d033215a40428d71204a341205ec40d1ff902762308097a30a35a2048c0b51b0902265c684691b0a492c533800b1a763f9c6bf405d80020172037c219232901862c9869280bf1b142d8405d8016001a00ac469005d004e0008091000246dc8ca400f83fe063c1e5400380be01f4288851704ce17740838de71c1a0d24185800300ba490c0df81ff04860b2c161841a800701f40838e83001e0b2416282cd03fe005400984430005003e07e8021001e1414713405f8a3a041c28f81f50a22099c02f803d00764aac127405f80a60c9c030808906924acc3324035851a008e011934702a2114403e80e701861154005805f065206a401a85311a1e03842d886c3224e01bc73990b680df04ec588405fa68e017c01a85c304be0d3a01ac07d00464d1c211815501ce035401a809704be01ba04bc71b070d00d6229807d035210bc22a871b006901be00593470846168479382890312371a02fc42f08a24d1c22984570046108c0aa805f01ce030c22a800b04aa002478c90d91db601bc1d383a321be436c115834080df058461e8ce7199a2d740a08ad880bf018404b8152806b072c2914023804603548b14023806a008c8b140439136362a01ac453084610c422a845108ae002c03b83810a2e06ec206853125824d1c042809d03b64aa400bc12100dd002e229800b03e6108c2d280350086002c02f807d002e40dc22a800306d212e40cc934703ea0784291822305a607dc189827b0efa04ac050407b8b7a036202fc00b0372108c01a807d1c421694005845700864d1c1c08431052e0b3c72880ea8017115c229800a805b08fc7bc400b80fa002c2118431006a00b471080430702011c9a3845108aa055c02f402da68e00d4005804308aa148c2978261045a01f42d28423206e064c26783610861002e0218455001614bc29181d9005a010c0058423006a16fc710845108aa3ea403d90370a5e0ed405e803d03fa014c0e3836a817b103405e828103f201e437481c2817b019c374805e805b010c0058455005901ee21180350086002c2df8455228200b629785228017010c01a85a5084601f481b802d0016063c0b7400b8016169401a82db00fa40dc37c802d268e11440218455084617240bf85e1017a064c03d40bd8a22133a016c03500fa40dc00593470b4a00942e4802d0df20b6c0bf823f00f719547bc402d80fa00d4005903708a211549a385c9047a02f47bc400b885e4d1c14680e5013a01ec0fc80fb08a20a34072842308964d1c04e807b05660b0407682090186010c22a803500fa04d4157821704ae44cc291855f05c600b468785b10d8a19040058161261a032c8ca400b8016077c30b83a707a900b6016816125ee0494050407b81f64d1c104804308aa00d4211807d04ae148c13081b4808701f42289347008611548b482e30a2e1782021c51b006a01f481b84c90a624d1c21181bb01b60dfc218804300f5036e01a807d206e131c9a38531037608241f4845101f6115c04e845522d2036c05ec0bd0509036e29881bb036900d622a8287084610c4061827f08a209bc14c400b805a036c01a800b026e451449f428788a20eec1439163085e4be214ccd0f0b621b1432082912329027601d809d00c10a5e06a828d88a20eea05ec3430179) (ReplayFast.packedGroup 6 0x2ff48e580610b621b1432080eb141a0a2c04b8a09049a02ba077c13f00c103ae04b80610122000455f8ae713c6035612691cb0111025e04b80011601025e030828b012e04fc03085b10d8a190406a40e7a2e61b0c89386c50aee038e9a081652369036e00a845f232903565068bfe815f024455f8a0d1779024605780912162035412f80af01222fec0008afd00c20224024830b1bb60c4c0d9917281ab02bc0488bfb00022bf4030808900920c2c52e80d51ad50246030804906160384171809106760d3408c40918002465485b80af00c216c436286990d8602242c38d630122074206bc2e500b902be057806100920524268800101120c2c28b8b0114c635ec03980d5a2e61b142bb8dc3265e3dda057c061011200040578085033242dc9469194815f0184044804900020c2c2ef84af15ce08dc5fe409f86e6012a030c089013e079400a80af0d06035403080a081ab01240118d390ad635f2030c1e51a0601846b7801506e614446c084011cfa35f2057c0151a0601846b786970d664cac05085111b0248f46be409f813e012c687409f9a0601846b7837300022c0c532819f1c363002030cd7d00c2145c6c0406180c2143c05080491a06343c011845f011234e400a800524121d9a030c04914ca145c6c08c01011235f40008b0304e6058c107831306322e2c63582e32536343a024c0610092027c2318824813f1224024806108c622a2024c0610092012e22f80148093027c09e804901c6031c03084a525ea078c73840498092027c4d480011232143c0cb89a08093027c057898f1352268c02482af0712018425292f50b5e1b2c34686c50c821a6400089190096268425d9025108206040e785ef0c4d012e28b89a7000a2692024c0011232012c02440af88a2018204fc46100c1024625e8f0880e702745ff4061a6ae4ba2025c0ab125d01260d280908073027c1f88f58802b012400a4037800200ba00ac0d50a2603bc0b5803701b6012c00a80d50002277428e80eb0e8e09ec1238ab901ae01ca01bc0e701d6035413d851d09760c842c787470a7600dc17e814d265a018436d81cd263208341ac80af0072044a06dc0d501b6039c2348161025e0c84076c27101ea125c27640e780960354991876f02461d1c29d84eb0e420c4400a80d501ce3a8a06dc0ed0096035406d8a0313de051c50b812108c24682090c01501aa048410f41478096036c501831900e60802090c53b0a9e13ac06a85c120424a640a39335142d036e29d854f09d6005406d87b906221724073c1951bf9036e06a85d7038603542ec85d70b8a1c840a3871c80e714ec7218363265a1b6c36f8121095a1a643168e7b0cba0f8c203404b81b6048c3a3807301aa08046ff819f04de09cc591859f05d6012a06dc00124ed01fe230919480e701cc075827b097600042c780d501b61d1c29d921701ce2a9422a8e4305fa4cb413b806100fe1b6c0d0819b0d7e02bc20e86991cf6044e1f1866a81b7000406a846902c2049490b8ab880e703541038244802b0124000870b002a055c2e380d50b7e036c13d91d30e8e170c8b48113029e12140b48a3914661164231820100fe01cc0b041698226171c2df80db04f603548e98747049a08047f984610ddd053e08985c70b8616fc06d827b22d203548e98747193e28b41268ff30401044e2e380d50b7e036c13d91d30e8e170c8b48a3d19c20934089901d17b5044e10080db81aa09140b48113147a005461f80d504b6036a089c015022630b40898169145a067c64f91351791051e18c81472515044e06a824502de12140b480d50a2605fc0a7853b0225053e0a780d482ff4c7406a416f890a005406a8461186505a602486ef009242d4024816902de32642e380d50b7e17543a3845500fe423c23486e102c2199c0ba90d50e4105be0b484d1009212143d585c701aa16fc2ea87470516115403f846902c201cc5a982eb009901ce07a807282d300540ab4073a41e4a4c6f84015802a49e2024c46101a90056076854f01aa005428983c0802b035417c801501d609ea00ac049002a00640398a8f02d20f944f7407380e605a62e18e0c80e7012413b84bd0032171c2e1816f02d2165c0b5820f0f061e3c03089dd034601ca0b7c51301a905a613b8cdb041e28da0a7c461198d012602480ec8247147406a4049809205aa075c51901a9012606a81dd002a012400c833101aa144c5ab8ad70b2609c47c38123029e28da024c4d10a9e0cc406a80490626151c29940498b1e048a00ac01501aa0b9c00c87b908aa14c42e185bf02d20cec3de8048802b035400c85bf08aa03ac396801481d703ac06a851305ce115483b851904f603b41ce80190b8e170c0b78783033e2b9c552878f0d521f8a0b7c0d50a3209ec289801919ae2f4c1f28ad681db091406a40eb81aa077400c8adb19c22f6c1f28a3c81b7118466740d58e920004076816f04f616c4362869901b6097456d8ae7205200e42d886c50d321b0c89386cb0bea1aa4228807f031203543a340db8e9205bc13d80b50b621b0c89386cb0bea1b1435485770c821a640768e81034605fc0cb80eb00460c4403f80d501b61d1c0c48c39020a2f520c4d0290a7247fc03881a681d71d240b7827b02fe161c92585b10d8a1a643618a39205212f41b6863d01d505fe13d8e810332033413d85b10d8a))) (q (q (ReplayFast.packedGroup 6 0x9d401f80010b621b2c2fa85550d8a3e2c354869906622b9c12e87e3135900fe028801300b2492c01f405180be287c02f8a1900b2017c00089db140202d42d886c50d9619dc34c8a2712d6114404f845f1446037426a8015011e014202fc05900be00fc2d886c50aee1b3c33380a9142a09cc18b833702b20c02055c4bf0d7a1e4a054c5b10d86449c054831f230102a62d886cf0cce0c7c0af833680bf000482490b701ce465202cc51100b202a4024405980be004c7c58058815302ac24080a9149a28140eb8184815301649258a010a2225ac51140598002118c28880f7017a02a455d8059158902f65768b1700b3027c02c40a98152117c2c3801506e60752054caa702da092201fc0010b621b2c2fa81d3007e27a422f80d0807f00fc2d886c503a61b2c2fa86770d32161c07f845f002a02f40c68abb158a014404f80a8811f100404740bd93b22a8c2a88aa6815f00042d886c50c82078c134403f89a2117c01f40ab88fe290a052c45f0bbe036412f8ddb09c2177c06c825f1bb61ae412f8ddb06760294181820a814b008c20884a325c902760398c40812330ac5908daf15120f946df4089833e3c2a03fcaf7018e266a022c4c1055e1b4c29b86e702f601140c8407594f22a0407f8a82808b18ac31840098002002403f8199019d002601f8149007e00040048075008a2b9c2d886cb0bea022406f929701d1022600091cb0e5e092c3279194808b00fc055807f001206647a180c302fa0c2c02285df255646cc112860a80eb01d4000807f0332074c93685ad0d8a19045068b3300ea00040e980ab007d01fe042803e80eb145c01f407389020122031d06f028500fe01f800880b71254024403f81c201244b7803f008603848b9805b00921b0c3438451090233b48aa88ac80b703845c1404381c242c201fc03f1c3a018a01fc05b022e016c070907500b603842c3803f0f7601242d786c30d0e012c5c788cf22aa008c69e403f80b60384021801500b6038401f81c51a2607142428d8880b7018c03991730d8a177c184805b01c201fc061807504be376c18984e10bf644a40d7848d182212dc29e84110a22303a03fc06300e6177c184805b01c2370c60884af1826098c105811f0b6d01ce031805b01c200540398dad1a3203845d0858d0b5a1b1418484010ebe092c6ed8313035e305a039c07d0415018e02d80e1019a06643008eae80b700640708b2e809711fc024c05b00961154024830b00e6027408380910096018c10a807f003200540448b811a5e03d40528401024a3592052c09d00c6012c048801905f2049405e40898112018c24e809d00fe024400c801500960ffc05280af09260be4092840d21f502be02585191a61029603f8091002a0ffc044809d009600641b980a50a26049409386a11a6d029603f8091002a012c0448063093a01cc2498211014a144c5c240a580920c2c039809d020e012c10a91b0813b012c234809c80ff012c230807e812f07dc00a407f80961154234807316c62f7c67c88a919d2167404440738096144c039806307b501ce025805b05ce147428c8001009201cc6b687e716022ffc03f80f904720cec128407f8296298a039c04b08aa016c02585190bb202440008015011201cc5778bef1a6209cc1098dff0626086c5274073811214ec0258519012200548a8807308c24adc2b240738096016c28e85190a26000402487df1abe4cd42369021000d016e02d80a518a6012c28e8c6900e63194048801508c231848a8808880e7144c025406186f60dfc26c405b8002016c03f804a80b7016c234804a80b7016c04e809700e605d4044819f0c8602bc0308bfe815f01cc02d825b012d01ce04b806300b6067c04480611aca093413590b680b702bc024802300c6012405783111ca201cc02580c500b6475c02d809d02ea022424985452475016e0318089013a0cc469780d51702016c07640d58096018c02480af0622394403980c580fa0942057c06301120cc452d80c5014a293c08a8a08814b1154025409d9152012c24284611189025e031807321610246232804a80e71464025406388c2012a030c51d009702240308073009646dc057404b80c6145c039804b012e0814030809118c600047478afc812f0274031407380c6153c0528073014a012404b831100c216c436285770c8202440578a0d033202140828c62815f029400080630a2e2bf2052c001009601842d886c50d3202940578adf24ea036a057c04b00c216c4362869920520db425e86c30b0e18f2052c04b00c216c4362869917be49d400a845f216d025e5048091143a0634030404b8096145c031404b9ad6018403185110b621b1434c809719fe35cc995804a812f025c030818d216d025e0488c6680c7018404b8149014a018c0008afc80c701840448587014a16c436585f50d8a1aa4031800116021ddc56f406380c6029602480970622085c03080910b621b1435485770c821a6436180890b0e02946348d7b1ada3a0425e902903460db46809175020a0dc41ef811b0ad902960578bfd00c2029404440af80c202242c380910092025c18885b10d9617d436286a90aee19040828c6318ce1ddc621409780c2024404b80eb015e035450e8a61011214e40c28a0881ab0184048924b18c603546b540af81de022404b80610b621b1432080eb141a) (ReplayFast.packedGroup 6 0xc2421d808f007d000e001805480f3000c0484077800601fa03ac003020101be00180e480cf000c930406180062baa02fc00301410176001924480b3000c09e405180062c72022c0031b6d010e0018d0e807f000c87b403580062bda017c00319e900b60018c4e8057000c694402780062ad2012c003153d008e0018a888043000c696401d800630aa009c00317d500460018a128017000c59a400980062c82003c00313a9001692e8003800e002c00280cd001206642d886c50c820004228845f08c6143c00a8021000608ec0138137052a0a3c0638569128a061c4aa40038b621b0c89380050006000401681d2801302bc002c005000f145c00540058092004400287c102921204001878d0f8e00d439840058092002c00e8085038206c422d81990292004c00485b10d8a19040008481000e00140f685a3004608ec01f8be71cfe2fb2011c0030002074c55d89df01f62bb2002c0850332052400980090b621b1432080030002018407e845103a62b9c0028aba803b02140a48001031603ca002c5b10d9617d434680150a1e0074002802a803b16c43628641000200fa009c0030b621b0c89386c50aee146c008800108be3bec0098c6f232a038c83a40138006004a005c049000616c436191270d8a15dc00880010902311c5f18ae301c63462001c00300160044858400b8006001e2d886c50c820004042819904d1000e005800108c6114403e802f1cce1144231845f001616c4362864105c6001c00080cd03320084001801d00fa00ba00ec0cd000200740068083011a014c0e48411044e139c03c400b8012117c004851b0085001e0088007001205242298b7f0016009405285af0d86449c3248815008a008c02890750dae3ac2028c0110fe50116008852d02a62e3a012c0070012114c5bf8001019a066422f806e8017001c2338008800f002c0cc80cd001606640038149004a2eb4873400b800e11742d886c50c82000413440078292002c0008011008a0664003877b0e9a4a343fe40078016000403d8006808b0b8c184825f0002019c00385bf0ade15ec11681b7037900d62d886cf0cce1f5c0ae91dc805b00b470484891246244c9458910805b2b945768aa725162aea013c5b10d8a190450680808047004466940218b52094c50680f68027004424290751df64c5c623401180e6004c268802301c216c436286990c82069416e807d00220084012819909ba393c207825d06da1f142d180fd00a1009612f807d00ce0174172802d0145008600881a5004616c4362869900261094213825f0042019c03b845a804306640d68e4f0f89004601180e1034a004c26880350ae60094010801d002201f402e82e3004e46448734035803a008c00981a500fa0384268805d08ce1b540964023834a02d40098311004616c436286990c8200d42c0826f04fe0164022902906da10c406180cb1576444c5764059954e2f9c1489111205100d602c80230b6200d400084a50d8a1aa434c8013062204e402290290a7237ec0889254806b1b0c89386c50d52004c01a8023014e017c62540599a4e16c436286991c9e06645898aed0b621b1434c902906da12f45f685b10d8a1b0c00980350c7a162c67b4051816e160a011c059002601d401180510a22023c6288c41189245cc36191271896012424a85cc811f01f40d44051802601d4011805909a21f1c6268d2b01c201f405280510626097c06b40758002034c0a080ac80b301d402c8bec80eb016403a8d2b0a2225ac690407580b200045764059a2e61b0c89386c50d32004c01a805900be12f48148e4f06da06640668135216e161c31e919480bf33c4685931517cd01668b986c3224e004c01a805919e22f9c24b91b480b345cc36191270d8a15dc3208699002640a4727836d0332033409a8059041614440248579086239fc0618be501962b9202ccbe901c6074a028ccf30dfa3432022c5b10d8a15dc3208be715ce312c0828d26807f2f945068ae4802700fc07080450026014400082e30b621b1432092d315ce04ec50740518002004c2d886c51f162b9a009c03f01c216c436286991c9e06643a2804505c6000c0288013019a1eec41f4051808a00fc13380e105c616c436286991c9e066421a80cc808b01442d886c50d321b0c000804503a62a1c2c38059097a40a41b6863d142101660288a81008b01440228a83011e283a022c0510b621b2c2fa804500be154c02c86c50c821a6436184bd205214e41b68a150196030c31e873304f1011601f805101c216c43628699066213ac709804500e9017e02c803f01c20b8c02885b10d8a190434c809f0196030c0478a7f15060764814836d0862017c23184510af20252047c059007e03842d886c50c8228340d1805101960b8c2bb86990d860abc2c380ab0152023c03a40a98b621b1435480a78a7237ec92a84730091027e01f80510b621b143548699066228545078e4f261e20248e5408f83b2059c312880d014e08c202fca710806293202cc03f01c20b8c000805113d203fc4f381d902ce276457380e10b621b1435482af06624c3c31591ca80a300fc07085b10d8a1aa42bb86991f16014402c800105c62b9c12e90290a7214dc0d0819b162e07640b38ab70cfe1e7c102862707be0d5c33e85e7079e09f4098830480b316c43628f8b04e901462d886c51f16)) (q (ReplayFast.packedGroup 6 0x12740248007009a398401e801c800f003400d801f0106022c04680530fa60e5c8208006801f04ac6c380351b46236c1208c0e801700240168103005601140148009004a00ac0088049093a002c8338495019200dc18e8013001e4172005c009005a00a40058011078a009401583bd0092127401d80151e363d947ff81450452009a00ac009005600b40058011078a012424e8023005201ac0848fa5002607a401c8043002a003c01f4011800a0024011802d0052002c035803b002607a40fd81f502ce0044010804702b6415c82f8f35207e010401882ad20d1011e016802900763fdc78d8fef1fb2010401882ad200100867fc90e520c210bc0848f9e802302847d6400b805a00a4004802500463a0c21791a50022001404b8091088a0e6c7208ee51dce13842e5800a8023004c004802300fe00b40148e83085e00940158283001e01b496380110c26172c01040258052012c0128023005634440288175008e10cc042804f002634445d9808f000a01fc8304047805600a40098009008d00be688840d005e0012023cd11008e356a028c02b008b004c022404f81ea3f12025c04b004600b4475404b804a008c0158ba900960024095404b814e3442023c08f008d00960158024808f1034002402580960092022c02d0052103405d8004808700ec05c81f503f607a47c68f990bda059a008c0111db500fe3db8166807b123c24a8d10801f003c05140038b3e000a01bc00f013900d60078c78806716ec0014025801e31da00ecd4b092234f2002c00308d2000c004846100920014012801c800b419401480331dc6041c0878bcf1f4610bc05880970d8e112c6eb87f1000900ce0018465020e00d40558fa3007a1c24867803b1ea23ff40f481f502ce42440bc803301e2073a01ac00308aa000c0838e5f08c2119402981030a320942017c08f252900b623480028057118400140298a42000a010c021017e3b92013c49509222642007c04900061184007818280331464001400f800617642dd830b08ca11a499b8155000614742328461081a000c013800908ca003c2dd85130b6a01f400c809720260e62013c00300fa11a40048e67006d003e001830b001e01f4703400f8006144c00485b50b7616fc185842f1e0610ac23284690bb24cdc01b8041004e1d4c00740278006002423485bf061610bc781803709c616d421584650032018c0dc8802801f000c2ec800e804b009446188d8804b125424888ba8047144c00140138a3a000a003c085092a0432001c003000e0122001c003002601cc01640138092004c0118009090200bc18c8024802701cc00940258b22009402d85d0804b1b6c37085770cce1f3c0ac90d4804700040304021809e3e9200ec49d21f5000e0018042800b0014024401781660254878902f08f643b200ac12b092a364a008d0d9013e436a005d05d1db64064087822f1f39002622a84510085001605490f48007118c0568009000a000c21a82e31bb64b9435c84e103dd0026001843505c6376c00292e50616203c111400588c20004001848d002a0b8c02c80051bb60c4c35c80810252002c00480250c52009a005c01109fa18fc00e90bf001500560018461086a0162008c0550521000e230800303f2096402c929b002a0cba001c45103f2000c132825f04ce000423080670bbe117c25b8411011a01ec0fd807d006e05dc27090190c26450c2e5850f00f1000e001846104b2099c0088045002e00840fc90fd0a3607ec2718ee7012243aa010c26504ce07e428d81fb09c607c477390eb013e43ca00bc4611b62385c02c40119c2a01b4972400388c2017c133824b0002000c25d8451002200240e98017006a1adc348861108be0212008c25f04ce092c0008461000a008401186451f56032c00840238d0a17d4709920500b900860448022802f002490281d2802b177c0148e6705c610d4099849900fa00da002c005018602b4230845f002a0c2c0a892ab007e030421882e3044207aa002c0c308c2001422f8059002b118422892ab0616118c01d81510fe201ba002c45105ee0b8c08185df002e12dc23080c305ee019c22f800108a2001421885730af216040248b4f002a024c0fe8086802b10c42c084510bbe12dc2b98579169e01242be83fd08c24aac03a809b08220fc40fc81e71bb6142c189805f265a001e2408020800b0b8c00b82f708c2019c2ef84b7018610ac1b683fd08be114403e80070aea169c28783b50006001481480490d3e19e400a84810216015c01585390041001e22f807d0002001c0b884e31c2e02b2003c46108560db40338001018611442c1836109be00140018e8b2052012402386972556449c028807700e2001a049c077092a001a043c10d010e3a940848ec0810f030c04f810f04d9005e17b8451002e0b8c08140178bbe030c17b846100ce12c422f8451010e10c42b985790b02024c0fe8017013209b404880a11d75026608781091d3a028474f4087818602b4955807d008e02942ef9131013246cc6ed808709dd02b62308058800f0024063800681573ff40849064815343ec23d9032814f1c6460f40a3a4be06ac20a4015875e0052050c3a10029027e1d18014812b0e9400a4091874e0052047c405002902161c480148103029408e4039878e00e203fc3ed076d01ee046817280ab09cc138800a807f) (ReplayFast.packedGroup 2 0x330056008c004802d0052004c206807d000a001c268800b000600040db849d009a0124032800d0036007c0348053072e005a003c0190052001c45e86ff11c6233c249800b0002127410e4007800e004c0174007801e002c0018001036e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29445 : (runProg 6 (evenMask 217) (s29445,get4 s29445 0) p29445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h3 h5 h15 h23 h28 h30 h46 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s29445 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4698,(R Z7256 u28 28),(R u1 Z6 1)⟩,⟨Z1023,(R Z5222 u93 93),Z1023,Z1023⟩,⟨Z2042,(R (R Z5564 u93 93) u109 109),Z2042,Z2042⟩,⟨Z3353,Z6240,Z3353,Z3353⟩⟩,⟨⟨(R Z298 u102 102),(R Z4823 u93 93),(R Z7480 u80 80),(R Z298 u102 102)⟩,⟨(R u121 Z1270 121),(R Z5307 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5642 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3672,Z6737,Z3672,Z3672⟩⟩,⟨⟨Z543,(R Z4929 u109 109),Z7769,Z543⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5394 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2644 116),(R (R Z5729 u102 102) u109 109),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4030,(R Z6886 u80 80),Z4030,Z4030⟩⟩,⟨⟨(R u1 Z825 1),(R Z5005 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1761 u102 102),(R Z5481 u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2963 121),(R Z5835 u109 109),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4412 u93 93),(R Z7073 u80 80),(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4740 u102 102),(R Z7301 u80 80),(R u65 Z31 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5241,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2105 u42 42),(R (R Z5581 u93 93) u117 117),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3493,(R Z6316 u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u71 Z370 71),(R Z4845 u117 117),(R Z7568 u28 28),(R u71 Z370 71)⟩,⟨Z1328,(R Z5326 u127 127),Z1328,Z1328⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5660 u102 102),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3783,Z6758,Z3783,Z3783⟩⟩,⟨⟨(R u108 Z582 108),Z4949,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1566,(R Z5417 u127 127),Z1566,Z1566⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z5746 u102 102) u127 127),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z4102,Z6912,Z4102,Z4102⟩⟩,⟨⟨Z883,(R Z5030 u109 109),Z883,Z883⟩,⟨Z1819,(R Z5498 u127 127),Z1819,Z1819⟩,⟨(R u121 Z3058 121),Z5855,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4472 u102 102),(R Z7131 u28 28),(R Z4472 u102 102),(R Z4472 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4777,(R Z7405 u80 80),(R u65 Z65 65)⟩,⟨(R u71 Z1171 71),(R (R Z5260 u102 102) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2214 u44 44),(R Z5599 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3564,Z6416,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z431 65),Z4874,(R Z7651 u28 28),(R u65 Z431 65)⟩,⟨Z1375,Z5345,Z1375,Z1375⟩,⟨(R u57 Z2518 57),(R Z5685 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3854,(R Z6790 u80 80),Z3854,Z3854⟩⟩,⟨⟨Z657,(R Z4967 u93 93),Z657,Z657⟩,⟨Z1639,Z5437,Z1639,Z1639⟩,⟨(R (R Z2851 u23 23) u39 39),Z5799,(R (R Z2851 u23 23) u39 39),(R (R Z2851 u23 23) u39 39)⟩,⟨Z4248,(R Z6961 u28 28),Z4248,Z4248⟩⟩,⟨⟨(R u84 Z906 84),(R Z5046 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u116 Z1860 116),(R Z5516 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z3199 126),(R Z5872 u127 127),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4528 u102 102),(R Z7189 u80 80),(R Z4528 u102 102),(R Z4528 u102 102)⟩⟩⟩,⟨⟨⟨Z189,Z4801,(R (R Z7446 u28 28) u80 80),Z189⟩,⟨(R u84 Z1221 84),(R (R Z5288 u109 109) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5625 u109 109),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3615,(R Z6560 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u106 Z482 106),Z4892,(R Z7738 u28 28),(R u106 Z482 106)⟩,⟨Z1423,(R Z5366 u102 102),Z1423,Z1423⟩,⟨Z2596,(R (R Z5704 u117 117) u127 127),Z2596,Z2596⟩,⟨Z3886,(R Z6842 u28 28),Z3886,Z3886⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z4985,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u65 Z1694 65),(R Z5455 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2928,(R Z5818 u109 109),Z2928,Z2928⟩,⟨Z4344,Z7019,Z4344,Z4344⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5199,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1931,(R (R Z5535 u93 93) u102 102),Z1931,Z1931⟩,⟨(R Z3315 u127 127),Z6092,(R Z3315 u127 127),(R Z3315 u127 127)⟩,⟨(R Z4630 u109 109),Z7219,(R Z4630 u109 109),(R Z4630 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4714 u117 117),Z7260,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z5227 u93 93) u109 109),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2064,(R Z5569 u93 93),Z2064,Z2064⟩,⟨Z3375,(R Z6256 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),(R Z4827 u102 102),Z7494,(R u71 Z322 71)⟩,⟨(R Z1282 u93 93),(R Z5312 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5647 u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3719,Z6743,Z3719,Z3719⟩⟩,⟨⟨Z547,Z4934,Z7779,Z547⟩,⟨(R u126 Z1541 126),Z5398,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2649 116),(R Z5733 u102 102),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4046 u127 127),Z6894,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5009 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z5485 u109 109),Z1773,Z1773⟩,⟨(R u57 Z3020 57),(R Z5839 u117 117),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4420 u93 93) u127 127),(R Z7077 u80 80),(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4745,Z7326,(R u1 Z36 1)⟩,⟨Z1121,Z5245,Z1121,Z1121⟩,⟨(R u121 Z2123 121),(R (R Z5585 u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3501,(R Z6340 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4851 u102 102) u109 109),(R Z7591 u28 28),(R u1 Z395 1)⟩,⟨(R Z1338 u122 122),(R Z5331 u93 93),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 Z2458 46),Z5673,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3803,(R Z6769 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z599,Z4954,Z599,Z599⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5423 u93 93) u109 109),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5750 u102 102),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4114,(R Z6922 u28 28),Z4114,Z4114⟩⟩,⟨⟨(R Z887 u20 20),(R Z5034 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5502 u127 127),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3071,(R (R Z5859 u117 117) u127 127),Z3071,Z3071⟩,⟨Z4486,Z7147,Z4486,Z4486⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4781,(R Z7415 u80 80),(R u65 Z69 65)⟩,⟨Z1177,(R (R Z5264 u102 102) u117 117),Z1177,Z1177⟩,⟨(R u108 Z2222 108),(R Z5603 u102 102),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3572,Z6440,Z3572,Z3572⟩⟩,⟨⟨Z454,(R Z4880 u109 109),Z7662,Z454⟩,⟨Z1384,Z5349,Z1384,Z1384⟩,⟨(R u121 Z2542 121),(R Z5689 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3861,(R Z6808 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z684,(R Z4972 u93 93),Z684,Z684⟩,⟨(R Z1653 u80 80),Z5441,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2875 u117 117) u127 127),Z5804,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4278,Z6976,Z4278,Z4278⟩⟩,⟨⟨Z915,(R Z5050 u127 127),Z915,Z915⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z5521 u93 93) u102 102),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z5984,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨(R Z4546 u102 102),(R Z7194 u80 80),(R Z4546 u102 102),(R Z4546 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4809 u117 117),(R (R Z7452 u28 28) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1227 84),Z5292,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5629 u109 109),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3620,Z6656,Z3620,Z3620⟩⟩,⟨⟨(R u106 Z486 106),Z4896,(R Z7743 u28 28),(R u106 Z486 106)⟩,⟨(R u84 Z1428 84),(R Z5370 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2611 u122 122),(R (R Z5717 u102 102) u109 109),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3990,Z6848,Z3990,Z3990⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z4990 u127 127),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u65 Z1701 65),(R Z5459 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2946 57),(R (R Z5822 u109 109) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4362,Z7048,Z4362,Z4362⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5207 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1947 u54 54),(R (R Z5539 u93 93) u102 102),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3320,Z6180,Z3320,Z3320⟩,⟨(R Z4642 u109 109),Z7227,(R Z4642 u109 109),(R Z4642 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4722,Z7269,(R u65 Z22 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5232 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2079 u102 102),(R (R Z5573 u93 93) u117 117),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3415,Z6276,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z329 71),(R Z4834 u117 117),(R Z7526 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5316 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2404,(R Z5651 u127 127),Z2404,Z2404⟩,⟨Z3756,(R Z6749 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4938 u93 93),Z7824,(R (R Z569 u28 28) u44 44)⟩,⟨(R u126 Z1546 126),(R Z5407 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z5737 u102 102) u127 127),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z4074,(R Z6902 u80 80),Z4074,Z4074⟩⟩,⟨⟨(R u65 Z853 65),Z5022,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5489,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u57 Z3030 57),Z5845,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4438 u109 109),Z7090,(R Z4438 u109 109),(R Z4438 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4749,(R Z7356 u28 28),(R u1 Z40 1)⟩,⟨Z1126,(R Z5250 u109 109),Z1126,Z1126⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5590 u109 109),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3519,Z6368,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4855 u102 102) u117 117),Z7607,(R u65 Z415 65)⟩,⟨Z1358,(R Z5335 u93 93),Z1358,Z1358⟩,⟨(R u108 Z2485 108),Z5677,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3823,(R Z6780 u80 80),Z3823,Z3823⟩⟩,⟨⟨Z618,Z4959,Z618,Z618⟩,⟨Z1606,(R (R Z5427 u93 93) u117 117),Z1606,Z1606⟩,⟨(R u126 Z2816 126),(R Z5790 u109 109),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4212 u102 102),(R Z6933 u80 80),(R Z4212 u102 102),(R Z4212 u102 102)⟩⟩,⟨⟨(R u84 Z894 84),(R Z5038 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1845,Z5506,Z1845,Z1845⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z5863 u117 117),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨(R Z4498 u117 117),Z7164,(R Z4498 u117 117),(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4788 u102 102),(R Z7420 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1204 u20 20) u23 23),Z5279,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5607 u102 102) u127 127),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3579,Z6468,Z3579,Z3579⟩⟩,⟨⟨Z469,Z4884,(R Z7696 u28 28),Z469⟩,⟨Z1388,(R Z5355 u109 109),Z1388,Z1388⟩,⟨Z2560,Z5695,Z2560,Z2560⟩,⟨Z3866,Z6821,Z3866,Z3866⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4976 u93 93),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1657 u80 80),(R Z5446 u109 109),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2888,(R Z5810 u127 127),Z2888,Z2888⟩,⟨(R Z4298 u117 117),(R Z6996 u28 28),(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5054,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5526 u93 93),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6012,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨Z4594,(R Z7199 u80 80),Z4594,Z4594⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4813 u93 93),(R Z7460 u80 80),(R (R Z269 u5 5) u8 8)⟩,⟨(R u57 Z1239 57),(R Z5297 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2293 108),(R Z5634 u117 117),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3642,Z6714,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4900 u117 117) u127 127),(R Z7751 u28 28),(R u15 Z499 15)⟩,⟨Z1433,Z5383,Z1433,Z1433⟩,⟨Z2629,(R (R Z5721 u102 102) u117 117),Z2629,Z2629⟩,⟨(R Z4006 u102 102),Z6855,(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩,⟨⟨Z771,Z4995,Z771,Z771⟩,⟨Z1718,(R (R Z5463 u102 102) u127 127),Z1718,Z1718⟩,⟨(R u121 Z2955 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4376 u93 93),(R Z7058 u28 28),(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5211 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2013 71),(R Z5553 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3326,Z6200,Z3326,Z3326⟩,⟨Z4654,Z7241,Z4654,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4734,(R (R Z7297 u28 28) u80 80),(R u65 Z27 65)⟩,⟨Z1077,(R Z5236 u102 102),Z1077,Z1077⟩,⟨Z2083,(R (R Z5577 u93 93) u117 117),Z2083,Z2083⟩,⟨Z3472,(R Z6300 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z363 71),(R Z4838 u102 102),Z7539,(R u71 Z363 71)⟩,⟨Z1319,Z5322,Z1319,Z1319⟩,⟨Z2432,(R Z5656 u102 102),Z2432,Z2432⟩,⟨Z3776,(R Z6754 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z574,(R Z4944 u109 109),Z574,Z574⟩,⟨Z1557,(R Z5412 u117 117),Z1557,Z1557⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z5742 u102 102) u127 127),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z4086,Z6906,Z4086,Z4086⟩⟩,⟨⟨Z864,Z5026,Z864,Z864⟩,⟨Z1815,(R Z5493 u127 127),Z1815,Z1815⟩,⟨(R u57 Z3034 57),Z5850,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4462,(R Z7118 u28 28),Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4772,Z7364,(R u1 Z45 1)⟩,⟨(R u71 Z1163 71),(R Z5254 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2209,(R Z5594 u117 117),Z2209,Z2209⟩,⟨Z3545,Z6384,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z424 65),(R Z4868 u109 109),(R Z7645 u28 28),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5340,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2507,(R Z5681 u109 109),Z2507,Z2507⟩,⟨Z3829,(R Z6785 u80 80),Z3829,Z3829⟩⟩,⟨⟨Z652,Z4963,Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5432 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2827,(R Z5794 u109 109),Z2827,Z2827⟩,⟨Z4236,(R Z6938 u80 80),Z4236,Z4236⟩⟩,⟨⟨(R u84 Z902 84),Z5042,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 Z1850 116),(R (R Z5510 u93 93) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z5868 u127 127),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,⟨(R Z4510 u127 127),Z7182,(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4794,(R Z7437 u80 80),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1213 84),(R Z5284 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2274 108),(R Z5621 u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3594,Z6500,Z3594,Z3594⟩⟩,⟨⟨Z477,(R Z4888 u127 127),(R Z7733 u28 28),Z477⟩,⟨Z1392,Z5361,Z1392,Z1392⟩,⟨(R (R Z2584 u52 52) u58 58),Z5699,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3881,Z6834,Z3881,Z3881⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z4980 u102 102),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u1 Z1668 1),(R Z5450 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2910 116),Z5814,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z4322,Z7003,Z4322,Z4322⟩⟩,⟨⟨(R u84 Z952 84),(R Z5194 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1925,(R Z5530 u93 93),Z1925,Z1925⟩,⟨(R u126 Z3303 126),Z6052,(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨Z4614,(R Z7205 u28 28),Z4614,Z4614⟩⟩⟩,⟨⟨⟨Z294,(R Z4819 u93 93),(R Z7469 u80 80),Z294⟩,⟨(R u57 Z1250 57),(R Z5303 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 Z2304 46),Z5638,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3658,Z6731,Z3658,Z3658⟩⟩,⟨⟨Z522,(R Z4923 u93 93),(R Z7758 u28 28),Z522⟩,⟨(R u84 Z1438 84),(R Z5389 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2635 u52 52),(R (R Z5725 u102 102) u109 109),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z4022,Z6866,Z4022,Z4022⟩⟩,⟨⟨(R u1 Z814 1),Z5000,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1740 106),(R Z5477 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2959 121),(R (R Z5831 u109 109) u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4396 u93 93),Z7062,(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5218 u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2022 71),(R (R Z5559 u93 93) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3339,Z6216,Z3339,Z3339⟩,⟨Z4684,(R Z7250 u28 28),Z4684,Z4684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4702,Z7257,(R u1 Z7 1)⟩,⟨Z1028,(R Z5223 u93 93),Z1028,Z1028⟩,⟨Z2044,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2044,Z2044⟩,⟨Z3355,Z6244,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z318 71),(R Z4824 u93 93),(R Z7482 u80 80),(R u71 Z318 71)⟩,⟨(R u121 Z1271 121),(R (R Z5309 u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5643 u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3696,(R Z6738 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R Z544 u79 79),Z4930,Z7771,(R Z544 u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5395 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u116 Z2645 116),(R (R Z5730 u102 102) u109 109),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R Z4034 u117 117),Z6889,(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩,⟨⟨(R u1 Z827 1),(R Z5006 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,(R Z5482 u109 109),Z1765,Z1765⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z5836 u109 109) u127 127),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R Z4414 u93 93),(R Z7074 u80 80),(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4742,(R Z7302 u80 80),(R u65 Z32 65)⟩,⟨Z1108,Z5242,Z1108,Z1108⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5582 u93 93) u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3495,(R Z6324 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z386 u80 80),Z4846,Z7572,(R Z386 u80 80)⟩,⟨Z1331,(R Z5327 u93 93),Z1331,Z1331⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5661 u102 102),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3784,Z6759,Z3784,Z3784⟩⟩,⟨⟨(R u108 Z587 108),(R Z4951 u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u15 Z1569 15),(R Z5419 u93 93),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u116 Z2713 116),(R (R Z5747 u102 102) u117 117),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨(R Z4108 u117 117),Z6916,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z884,(R Z5031 u109 109),Z884,Z884⟩,⟨Z1822,(R Z5499 u117 117),Z1822,Z1822⟩,⟨(R u121 Z3059 121),(R Z5856 u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4478,(R Z7132 u28 28),Z4478,Z4478⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4778,(R Z7406 u80 80),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),(R Z5261 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2219 108),(R (R Z5600 u102 102) u109 109),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3566,Z6424,Z3566,Z3566⟩⟩,⟨⟨Z440,(R Z4875 u127 127),Z7652,Z440⟩,⟨Z1378,Z5346,Z1378,Z1378⟩,⟨(R u57 Z2524 57),(R (R Z5686 u109 109) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3858,Z6798,Z3858,Z3858⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4968 u93 93) u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1641,Z5438,Z1641,Z1641⟩,⟨(R (R Z2872 u117 117) u127 127),Z5800,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4252 u127 127),Z6964,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩,⟨⟨Z907,(R Z5047 u117 117),Z907,Z907⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z5517 u93 93) u117 117),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u126 Z3201 126),Z5964,(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R Z4532 u102 102),(R Z7191 u80 80),(R Z4532 u102 102),(R Z4532 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4802 u102 102),(R (R Z7447 u28 28) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1223,(R Z5289 u109 109),Z1223,Z1223⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5626 u109 109),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3616,(R Z6568 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z483,(R Z4893 u127 127),(R Z7740 u28 28),Z483⟩,⟨(R u84 Z1425 84),(R Z5367 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u116 Z2598 116),Z5705,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3974,(R Z6843 u28 28),Z3974,Z3974⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z4986,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u65 Z1695 65),(R (R Z5456 u102 102) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2939 57),(R (R Z5819 u109 109) u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4350,Z7040,Z4350,Z4350⟩⟩,⟨⟨(R u84 Z1001 84),(R Z5200 u109 109),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u46 Z1935 46),(R (R Z5536 u93 93) u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3317,Z6136,Z3317,Z3317⟩,⟨(R (R Z4634 u109 109) u117 117),Z7220,(R (R Z4634 u109 109) u117 117),(R (R Z4634 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4716 u117 117),Z7262,(R u65 Z19 65)⟩,⟨(R (R Z1047 u5 5) u23 23),(R Z5228 u93 93),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2076,(R Z5570 u93 93),Z2076,Z2076⟩,⟨Z3378,Z6260,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z325 71),Z4829,(R Z7502 u28 28),(R u71 Z325 71)⟩,⟨Z1288,(R Z5313 u93 93),Z1288,Z1288⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5648 u117 117),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3722,Z6745,Z3722,Z3722⟩⟩,⟨⟨Z548,Z4935,Z7788,Z548⟩,⟨(R u126 Z1542 126),Z5400,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2665,(R (R Z5734 u102 102) u117 117),Z2665,Z2665⟩,⟨Z4062,Z6895,Z4062,Z4062⟩⟩,⟨⟨(R u65 Z847 65),(R Z5010 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R Z5486 u109 109),Z1779,Z1779⟩,⟨(R u57 Z3021 57),Z5840,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4422,(R Z7079 u80 80),Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4746,Z7337,(R u1 Z37 1)⟩,⟨Z1123,(R Z5246 u127 127),Z1123,Z1123⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5586 u93 93) u127 127),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3505,(R Z6348 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z396 1),(R Z4852 u102 102),(R Z7594 u28 28),(R u1 Z396 1)⟩,⟨(R Z1339 u122 122),(R (R Z5332 u93 93) u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2463,Z5674,Z2463,Z2463⟩,⟨Z3805,Z6773,Z3805,Z3805⟩⟩,⟨⟨(R u15 Z602 15),(R Z4955 u102 102),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5424 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5751 u102 102) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4116,Z6923,Z4116,Z4116⟩⟩,⟨⟨(R Z890 u20 20),(R (R Z5035 u109 109) u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5503 u117 117),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5860,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z4488,Z7149,Z4488,Z4488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4782,(R Z7416 u80 80),(R u65 Z70 65)⟩,⟨Z1182,(R Z5266 u102 102),Z1182,Z1182⟩,⟨(R u108 Z2224 108),(R (R Z5604 u102 102) u117 117),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3574,(R Z6456 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z461,(R Z4881 u109 109),(R Z7688 u28 28),Z461⟩,⟨Z1385,(R Z5351 u127 127),Z1385,Z1385⟩,⟨(R u121 Z2547 121),Z5690,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3862,Z6810,Z3862,Z3862⟩⟩,⟨⟨Z686,(R Z4973 u93 93),Z686,Z686⟩,⟨Z1654,(R Z5442 u127 127),Z1654,Z1654⟩,⟨(R Z2876 u127 127),(R Z5806 u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4286,(R Z6992 u28 28),Z4286,Z4286⟩⟩,⟨⟨Z917,(R Z5051 u117 117),Z917,Z917⟩,⟨Z1871,(R Z5523 u93 93),Z1871,Z1871⟩,⟨Z3231,Z5996,Z3231,Z3231⟩,⟨(R Z4548 u102 102),(R Z7195 u80 80),(R Z4548 u102 102),(R Z4548 u102 102)⟩⟩⟩,⟨⟨⟨Z247,Z4810,(R Z7453 u80 80),Z247⟩,⟨Z1228,(R Z5294 u117 117),Z1228,Z1228⟩,⟨(R u108 Z2285 108),(R Z5630 u109 109),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3632,Z6664,Z3632,Z3632⟩⟩,⟨⟨Z487,(R Z4897 u127 127),(R Z7747 u28 28),Z487⟩,⟨(R u84 Z1429 84),(R Z5371 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2613,(R Z5718 u102 102),Z2613,Z2613⟩,⟨(R Z3994 u93 93),Z6849,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z4991 u102 102),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1706,(R (R Z5460 u102 102) u117 117),Z1706,Z1706⟩,⟨(R u57 Z2947 57),(R (R Z5824 u109 109) u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4366 u127 127),Z7050,(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩,⟨⟨(R u84 Z1007 84),(R Z5208 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2007 71),(R (R Z5540 u93 93) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3321,Z6184,Z3321,Z3321⟩,⟨(R Z4644 u109 109),(R Z7228 u28 28),(R Z4644 u109 109),(R Z4644 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4724,Z7273,(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5233 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2080 u102 102),(R Z5574 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3417,Z6284,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z332 71),Z4835,(R Z7530 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5318,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2407,(R Z5652 u127 127),Z2407,Z2407⟩,⟨Z3760,Z6750,Z3760,Z3760⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4939,Z7826,(R (R Z570 u28 28) u44 44)⟩,⟨Z1553,(R Z5408 u117 117),Z1553,Z1553⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5739 u102 102) u117 117),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z4076,Z6903,Z4076,Z4076⟩⟩,⟨⟨(R u65 Z854 65),Z5023,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R Z5490 u117 117),Z1805,Z1805⟩,⟨(R u57 Z3031 57),(R Z5846 u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4442,Z7100,Z4442,Z4442⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4750 u127 127),(R Z7357 u28 28),(R u1 Z41 1)⟩,⟨Z1127,Z5251,Z1127,Z1127⟩,⟨Z2189,Z5591,Z2189,Z2189⟩,⟨Z3521,Z6372,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z418 65),(R Z4856 u102 102),Z7613,(R u65 Z418 65)⟩,⟨Z1361,(R Z5337 u93 93),Z1361,Z1361⟩,⟨(R u108 Z2486 108),Z5678,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3826,(R Z6782 u80 80),Z3826,Z3826⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4960,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1614,(R Z5428 u93 93),Z1614,Z1614⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5791 u109 109),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z4218,(R Z6934 u80 80),Z4218,Z4218⟩⟩,⟨⟨Z895,Z5039,Z895,Z895⟩,⟨(R u108 Z1846 108),(R Z5507 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u108 Z3103 108),(R Z5864 u117 117),(R u108 Z3103 108),(R u108 Z3103 108)⟩,⟨(R Z4500 u117 117),(R Z7173 u80 80),(R Z4500 u117 117),(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4790,(R Z7427 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5280,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5617 u109 109),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3589,Z6472,Z3589,Z3589⟩⟩,⟨⟨Z472,(R Z4885 u117 117),Z7705,Z472⟩,⟨Z1389,Z5356,Z1389,Z1389⟩,⟨Z2570,Z5696,Z2570,Z2570⟩,⟨Z3868,Z6823,Z3868,Z3868⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4977 u93 93),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1658 u80 80),Z5447,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5811 u117 117),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z4306,(R Z6998 u28 28),Z4306,Z4306⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5055 u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5527 u93 93),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6040,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨Z4600,(R Z7201 u80 80),Z4600,Z4600⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4814 u93 93),(R Z7461 u80 80),(R (R Z270 u5 5) u8 8)⟩,⟨(R u57 Z1242 57),Z5300,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2297 46),Z5635,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3644,Z6715,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z500 15),Z4901,(R Z7753 u28 28),(R u15 Z500 15)⟩,⟨(R u84 Z1434 84),Z5384,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2631,(R Z5722 u102 102),Z2631,Z2631⟩,⟨Z4014,Z6856,Z4014,Z4014⟩⟩,⟨⟨Z774,Z4996,Z774,Z774⟩,⟨Z1724,Z5474,Z1724,Z1724⟩,⟨(R u121 Z2956 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4386 u93 93),Z7059,(R Z4386 u93 93),(R Z4386 u93 93)⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5213,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2016 71),(R (R Z5555 u93 93) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3333,Z6204,Z3333,Z3333⟩,⟨Z4662,Z7243,Z4662,Z4662⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4735,(R Z7298 u80 80),(R u65 Z28 65)⟩,⟨Z1079,Z5238,Z1079,Z1079⟩,⟨(R u57 Z2095 57),(R Z5578 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3488,(R Z6304 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z364 71),(R Z4841 u109 109),Z7540,(R u71 Z364 71)⟩,⟨Z1320,(R Z5323 u117 117),Z1320,Z1320⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5657 u102 102),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3778,Z6755,Z3778,Z3778⟩⟩,⟨⟨Z575,Z4945,Z575,Z575⟩,⟨(R u15 Z1559 15),(R (R Z5414 u117 117) u127 127),(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z5743 u102 102) u117 117),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨(R Z4092 u109 109),(R Z6907 u28 28),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨Z871,Z5027,Z871,Z871⟩,⟨Z1816,Z5494,Z1816,Z1816⟩,⟨(R u121 Z3046 121),(R Z5851 u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4466 u127 127),Z7123,(R Z4466 u127 127),(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4773 u102 102),Z7367,(R u65 Z62 65)⟩,⟨(R u71 Z1165 71),Z5256,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2210 u44 44),Z5595,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3546,Z6392,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z427 65),Z4869,(R Z7646 u28 28),(R u65 Z427 65)⟩,⟨Z1372,(R Z5341 u102 102),Z1372,Z1372⟩,⟨(R u57 Z2509 57),(R Z5682 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3830,(R Z6786 u80 80),Z3830,Z3830⟩⟩,⟨⟨Z653,Z4964,Z653,Z653⟩,⟨Z1633,Z5434,Z1633,Z1633⟩,⟨Z2830,(R (R Z5795 u109 109) u127 127),Z2830,Z2830⟩,⟨(R Z4240 u117 117),(R Z6939 u80 80),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u84 Z903 84),(R Z5043 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z1855 108),(R Z5512 u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z5869 u117 117),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,⟨(R Z4518 u102 102),Z7183,(R Z4518 u102 102),(R Z4518 u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4796,(R Z7438 u80 80),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1215 84),(R Z5285 u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2276 108),Z5622,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3596,(R Z6536 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z478,Z4889,(R Z7734 u28 28),Z478⟩,⟨Z1393,(R Z5362 u127 127),Z1393,Z1393⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5701 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3882,(R Z6839 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),Z4982,(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u1 Z1672 1),Z5451,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2916 116),(R Z5815 u127 127),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4326 u102 102),Z7010,(R Z4326 u102 102),(R Z4326 u102 102)⟩⟩,⟨⟨Z969,Z5195,Z969,Z969⟩,⟨(R u46 Z1926 46),(R (R Z5531 u93 93) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z3304 126),Z6056,(R u126 Z3304 126),(R u126 Z3304 126)⟩,⟨(R Z4618 u127 127),Z7210,(R Z4618 u127 127),(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4820 u93 93),(R Z7471 u80 80),(R Z295 u102 102)⟩,⟨(R u57 Z1251 57),Z5304,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2310,(R Z5639 u117 117),Z2310,Z2310⟩,⟨Z3661,Z6732,Z3661,Z3661⟩⟩,⟨⟨Z535,Z4925,(R Z7760 u28 28),Z535⟩,⟨Z1443,(R Z5390 u109 109),Z1443,Z1443⟩,⟨(R Z2637 u52 52),(R (R Z5726 u102 102) u109 109),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z4024,Z6875,Z4024,Z4024⟩⟩,⟨⟨(R u1 Z817 1),(R Z5001 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1746 106),Z5478,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2960 121),(R (R Z5832 u109 109) u117 117),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4400 u93 93),(R Z7069 u80 80),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5219,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2023 71),(R (R Z5560 u93 93) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,Z6224,Z3341,Z3341⟩,⟨Z4688,(R Z7251 u28 28),Z4688,Z4688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4706 u127 127),Z7258,(R u1 Z15 1)⟩,⟨Z1032,(R (R Z5224 u93 93) u102 102),Z1032,Z1032⟩,⟨Z2047,(R Z5566 u93 93),Z2047,Z2047⟩,⟨Z3357,Z6248,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4825 u93 93) u127 127),(R Z7487 u80 80),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),Z5310,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5645,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3697,Z6740,Z3697,Z3697⟩⟩,⟨⟨(R Z545 u79 79),Z4931,Z7773,(R Z545 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5396 u109 109) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2646 116),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4038,(R Z6891 u28 28),Z4038,Z4038⟩⟩,⟨⟨(R u65 Z840 65),(R Z5007 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,(R Z5483 u109 109),Z1767,Z1767⟩,⟨Z3018,(R (R Z5837 u109 109) u127 127),Z3018,Z3018⟩,⟨(R Z4416 u93 93),(R Z7075 u80 80),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4743 u109 109),Z7314,(R u65 Z33 65)⟩,⟨Z1114,(R Z5243 u117 117),Z1114,Z1114⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3498,(R Z6328 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z389 1),Z4847,Z7581,(R u1 Z389 1)⟩,⟨(R Z1336 u122 122),(R Z5328 u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2454,(R (R Z5662 u102 102) u127 127),Z2454,Z2454⟩,⟨Z3787,Z6761,Z3787,Z3787⟩⟩,⟨⟨(R u108 Z588 108),(R Z4952 u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1584,(R (R Z5420 u93 93) u102 102),Z1584,Z1584⟩,⟨Z2735,(R (R Z5748 u102 102) u117 117),Z2735,Z2735⟩,⟨Z4110,(R Z6917 u80 80),Z4110,Z4110⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5032 u109 109) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1825,Z5500,Z1825,Z1825⟩,⟨(R u121 Z3060 121),(R Z5857 u117 117),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R Z4482 u109 109),(R Z7134 u28 28),(R Z4482 u109 109),(R Z4482 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4779,(R (R Z7413 u28 28) u80 80),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R Z5262 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2220 108),(R Z5601 u102 102),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3568,Z6428,Z3568,Z3568⟩⟩,⟨⟨Z443,(R Z4876 u109 109),Z7654,Z443⟩,⟨Z1379,Z5347,Z1379,Z1379⟩,⟨(R u121 Z2535 121),Z5687,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3859,Z6799,Z3859,Z3859⟩⟩,⟨⟨Z663,(R Z4970 u93 93),Z663,Z663⟩,⟨Z1643,(R Z5439 u117 117),Z1643,Z1643⟩,⟨(R (R Z2873 u117 117) u127 127),Z5802,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4254,(R Z6972 u28 28),Z4254,Z4254⟩⟩,⟨⟨Z908,Z5048,Z908,Z908⟩,⟨(R u108 Z1862 108),(R Z5519 u93 93),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 Z3203 126),Z5968,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R (R Z4540 u102 102) u117 117),(R (R Z7192 u28 28) u80 80),(R (R Z4540 u102 102) u117 117),(R (R Z4540 u102 102) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4807,(R (R Z7448 u28 28) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1225 84),(R Z5290 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5627 u109 109),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3617,Z6632,Z3617,Z3617⟩⟩,⟨⟨(R u106 Z484 106),(R Z4894 u117 117),(R Z7741 u28 28),(R u106 Z484 106)⟩,⟨Z1426,(R Z5368 u102 102),Z1426,Z1426⟩,⟨(R u116 Z2599 116),(R Z5706 u127 127),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3982,(R Z6845 u28 28),Z3982,Z3982⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z4987 u117 117),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u65 Z1698 65),(R Z5457 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2941 57),(R Z5820 u109 109),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4356 u117 117),(R Z7043 u28 28),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5201,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1937,(R (R Z5537 u93 93) u102 102),Z1937,Z1937⟩,⟨Z3318,Z6172,Z3318,Z3318⟩,⟨(R (R Z4636 u109 109) u117 117),Z7222,(R (R Z4636 u109 109) u117 117),(R (R Z4636 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4718 u117 117) u127 127),Z7265,(R u65 Z20 65)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z5230 u93 93),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R Z2077 u102 102),(R (R Z5571 u93 93) u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3412,Z6268,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z326 71),Z4832,(R Z7522 u28 28),(R u71 Z326 71)⟩,⟨Z1296,Z5314,Z1296,Z1296⟩,⟨Z2401,(R (R Z5649 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3742,Z6747,Z3742,Z3742⟩⟩,⟨⟨Z551,(R Z4936 u127 127),Z7790,Z551⟩,⟨(R u126 Z1544 126),(R Z5402 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2693 116),(R Z5735 u102 102),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z4064,Z6896,Z4064,Z4064⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5011 u102 102) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R Z5487 u109 109) u127 127),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u57 Z3022 57),(R Z5842 u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4428 u102 102),(R Z7085 u28 28),(R Z4428 u102 102),(R Z4428 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4747 u117 117),Z7347,(R u1 Z38 1)⟩,⟨Z1124,(R Z5247 u102 102),Z1124,Z1124⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5587 u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3506,Z6352,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z398 1),(R Z4853 u102 102),Z7604,(R u1 Z398 1)⟩,⟨(R Z1340 u122 122),(R Z5333 u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u46 Z2469 46),Z5675,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3806,Z6776,Z3806,Z3806⟩⟩,⟨⟨Z609,Z4957,Z609,Z609⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5425 u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u126 Z2809 126),(R (R Z5752 u102 102) u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4208,Z6924,Z4208,Z4208⟩⟩,⟨⟨(R u84 Z891 84),Z5036,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5504 u117 117),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5861 u127 127),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4490,Z7153,Z4490,Z4490⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4783 u127 127),(R Z7417 u80 80),(R u65 Z71 65)⟩,⟨Z1197,(R (R Z5267 u102 102) u127 127),Z1197,Z1197⟩,⟨Z2233,(R Z5605 u102 102),Z2233,Z2233⟩,⟨Z3575,Z6460,Z3575,Z3575⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4882 u109 109) u127 127),(R Z7691 u28 28),(R Z462 u42 42)⟩,⟨Z1386,(R Z5352 u102 102),Z1386,Z1386⟩,⟨(R u121 Z2548 121),Z5691,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3863,Z6811,Z3863,Z3863⟩⟩,⟨⟨Z695,(R Z4974 u93 93),Z695,Z695⟩,⟨(R Z1655 u80 80),(R Z5443 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5807 u117 117),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4292,(R Z6993 u28 28),Z4292,Z4292⟩⟩,⟨⟨Z932,(R Z5052 u117 117),Z932,Z932⟩,⟨Z1879,(R (R Z5524 u93 93) u109 109),Z1879,Z1879⟩,⟨(R (R Z3232 u61 61) u64 64),Z6004,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R (R Z4550 u102 102) u127 127),(R Z7196 u80 80),(R (R Z4550 u102 102) u127 127),(R (R Z4550 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨Z267,Z4811,(R Z7454 u80 80),Z267⟩,⟨Z1232,Z5295,Z1232,Z1232⟩,⟨(R u108 Z2287 108),(R (R Z5631 u109 109) u127 127),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3635,Z6680,Z3635,Z3635⟩⟩,⟨⟨Z493,(R Z4898 u117 117),(R Z7748 u28 28),Z493⟩,⟨(R u84 Z1431 84),(R (R Z5372 u102 102) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2625,(R Z5719 u102 102),Z2625,Z2625⟩,⟨Z3998,Z6851,Z3998,Z3998⟩⟩,⟨⟨(R u15 Z764 15),Z4993,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1712,(R Z5461 u102 102),Z1712,Z1712⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5825 u109 109),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4368 u127 127),Z7052,(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩,⟨⟨(R u84 Z1008 84),Z5209,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2010 71),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3322,Z6188,Z3322,Z3322⟩,⟨(R (R Z4646 u109 109) u127 127),Z7232,(R (R Z4646 u109 109) u127 127),(R (R Z4646 u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4730 u127 127),Z7275,(R u65 Z25 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5234 u93 93) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2081,(R Z5575 u93 93),Z2081,Z2081⟩,⟨Z3434,Z6292,Z3434,Z3434⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4836,Z7531,(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5320,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2413,(R Z5654 u102 102),Z2413,Z2413⟩,⟨Z3763,Z6751,Z3763,Z3763⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4941 u102 102),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1554,Z5409,Z1554,Z1554⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5740 u102 102),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨(R Z4078 u102 102),Z6904,(R Z4078 u102 102),(R Z4078 u102 102)⟩⟩,⟨⟨(R u65 Z856 65),Z5024,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1813,Z5491,Z1813,Z1813⟩,⟨(R u57 Z3032 57),(R Z5847 u117 117),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4450,Z7102,Z4450,Z4450⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4768,(R Z7359 u28 28),(R u1 Z42 1)⟩,⟨Z1128,Z5252,Z1128,Z1128⟩,⟨Z2204,Z5592,Z2204,Z2204⟩,⟨Z3524,Z6376,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z421 65),(R Z4857 u102 102),Z7615,(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5338 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2497 108),(R Z5679 u127 127),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3827,(R (R Z6783 u28 28) u80 80),Z3827,Z3827⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4961,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5429 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R (R Z5792 u109 109) u117 117),Z2825,Z2825⟩,⟨Z4226,(R (R Z6936 u28 28) u80 80),Z4226,Z4226⟩⟩,⟨⟨Z899,Z5040,Z899,Z899⟩,⟨(R u116 Z1847 116),(R Z5508 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z5865 u117 117) u127 127),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,⟨Z4502,(R Z7178 u28 28),Z4502,Z4502⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4791 u109 109),(R Z7428 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5281 u117 117),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5619,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3591,Z6476,Z3591,Z3591⟩⟩,⟨⟨(R u106 Z473 106),Z4886,Z7707,(R u106 Z473 106)⟩,⟨Z1390,Z5357,Z1390,Z1390⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5697 u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3875,Z6831,Z3875,Z3875⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4978 u93 93) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1663 1),Z5448,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5812 u117 117),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4310 u127 127),(R Z7000 u28 28),(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩,⟨⟨(R u84 Z945 84),(R Z5056 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5528 u93 93) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3301 126),(R Z6044 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩,⟨Z4602,Z7203,Z4602,Z4602⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4815 u93 93) u102 102),(R Z7463 u80 80),Z287⟩,⟨(R u57 Z1245 57),Z5301,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2299 46),Z5636,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3649,(R Z6716 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z503,(R Z4902 u127 127),(R Z7754 u28 28),Z503⟩,⟨(R u84 Z1435 84),Z5385,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2632,(R Z5723 u102 102),Z2632,Z2632⟩,⟨(R Z4018 u109 109),Z6860,(R Z4018 u109 109),(R Z4018 u109 109)⟩⟩,⟨⟨Z777,Z4997,Z777,Z777⟩,⟨Z1728,Z5475,Z1728,Z1728⟩,⟨(R u121 Z2957 121),(R Z5829 u109 109),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4392 u93 93) u109 109),Z7060,(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5215,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2018 71),(R Z5556 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3335,Z6208,Z3335,Z3335⟩,⟨Z4666,(R Z7248 u28 28),Z4666,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4737 u93 93),(R Z7299 u80 80),(R u65 Z29 65)⟩,⟨Z1082,(R Z5239 u109 109),Z1082,Z1082⟩,⟨(R u57 Z2097 57),(R Z5579 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3489,(R Z6308 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z366 71),Z4842,Z7541,(R u71 Z366 71)⟩,⟨Z1322,Z5324,Z1322,Z1322⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5658 u102 102),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3780,Z6756,Z3780,Z3780⟩⟩,⟨⟨(R u108 Z576 108),Z4946,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1560,Z5415,Z1560,Z1560⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5744 u102 102),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z4094,Z6908,Z4094,Z4094⟩⟩,⟨⟨Z873,(R Z5028 u127 127),Z873,Z873⟩,⟨Z1817,(R Z5495 u117 117),Z1817,Z1817⟩,⟨(R u121 Z3047 121),(R Z5852 u127 127),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4468 u127 127),(R Z7128 u28 28),(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4775,Z7389,(R u65 Z63 65)⟩,⟨(R u71 Z1167 71),(R Z5257 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2212 u44 44),Z5596,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3547,Z6404,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z428 65),Z4870,(R Z7647 u28 28),(R u65 Z428 65)⟩,⟨Z1373,Z5343,Z1373,Z1373⟩,⟨(R u57 Z2512 57),(R (R Z5683 u109 109) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3833,(R Z6787 u80 80),Z3833,Z3833⟩⟩,⟨⟨Z654,(R Z4965 u127 127),Z654,Z654⟩,⟨Z1634,(R Z5435 u109 109),Z1634,Z1634⟩,⟨Z2836,Z5796,Z2836,Z2836⟩,⟨Z4244,(R Z6940 u80 80),Z4244,Z4244⟩⟩,⟨⟨(R u84 Z904 84),Z5044,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1857,(R (R Z5513 u93 93) u109 109),Z1857,Z1857⟩,⟨(R u126 Z3195 126),(R (R Z5870 u117 117) u127 127),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R (R Z4524 u102 102) u109 109),Z7185,(R (R Z4524 u102 102) u109 109),(R (R Z4524 u102 102) u109 109)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4799 u93 93),(R (R Z7444 u28 28) u80 80),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1217,(R Z5286 u109 109),Z1217,Z1217⟩,⟨(R u108 Z2277 108),Z5623,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3613,(R Z6544 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u106 Z479 106),(R Z4890 u117 117),(R Z7735 u28 28),(R u106 Z479 106)⟩,⟨Z1421,(R Z5364 u102 102),Z1421,Z1421⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5702 u117 117),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3883,(R Z6840 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z4983 u109 109),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u65 Z1689 65),Z5452,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2917 116),(R Z5816 u127 127),(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z4334,Z7011,Z4334,Z4334⟩⟩,⟨⟨(R u84 Z997 84),Z5196,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,(R (R Z5533 u93 93) u102 102),Z1928,Z1928⟩,⟨(R u126 Z3305 126),Z6068,(R u126 Z3305 126),(R u126 Z3305 126)⟩,⟨(R Z4624 u109 109),Z7212,(R Z4624 u109 109),(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z4821 u93 93),(R Z7476 u80 80),(R Z296 u102 102)⟩,⟨(R u57 Z1254 57),Z5305,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2313,Z5640,Z2313,Z2313⟩,⟨Z3663,(R Z6733 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R Z540 u79 79),(R Z4926 u102 102),(R Z7762 u28 28),(R Z540 u79 79)⟩,⟨Z1464,(R Z5391 u109 109),Z1464,Z1464⟩,⟨(R u116 Z2640 116),(R (R Z5727 u102 102) u109 109),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4026,Z6884,Z4026,Z4026⟩⟩,⟨⟨(R u1 Z819 1),(R Z5003 u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u106 Z1753 106),Z5479,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 Z2961 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4402 u93 93),(R Z7070 u80 80),(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5220,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2030,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2030,Z2030⟩,⟨Z3351,Z6232,Z3351,Z3351⟩,⟨(R Z4692 u127 127),(R Z7252 u28 28),(R Z4692 u127 127),(R Z4692 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4712 u117 117),Z7259,(R u1 Z17 1)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5226 u93 93),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5568 u93 93) u117 117),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3373,Z6252,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z321 71),Z4826,(R Z7491 u28 28),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z5311 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5646 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3716,Z6741,Z3716,Z3716⟩⟩,⟨⟨Z546,Z4932,Z7777,Z546⟩,⟨(R u126 Z1539 126),Z5397,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 Z2647 116),(R Z5732 u102 102),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4042,Z6892,Z4042,Z4042⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5008 u102 102) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,(R (R Z5484 u109 109) u117 117),Z1768,Z1768⟩,⟨(R u57 Z3019 57),Z5838,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4418 u93 93) u127 127),(R Z7076 u80 80),(R (R Z4418 u93 93) u127 127),(R (R Z4418 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4744,(R Z7322 u28 28),(R u65 Z34 65)⟩,⟨Z1118,Z5244,Z1118,Z1118⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5584 u93 93),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3500,(R Z6332 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z392 1),(R Z4848 u127 127),(R Z7590 u28 28),(R u1 Z392 1)⟩,⟨(R Z1337 u122 122),(R (R Z5329 u93 93) u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u46 Z2456 46),(R Z5672 u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3789,(R Z6764 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R Z593 u80 80),Z4953,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5422 u93 93),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4112,Z6920,Z4112,Z4112⟩⟩,⟨⟨(R Z886 u20 20),(R Z5033 u109 109),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1831,Z5501,Z1831,Z1831⟩,⟨(R Z3069 u127 127),(R Z5858 u117 117),(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R Z4484 u109 109),Z7145,(R Z4484 u109 109),(R Z4484 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4780 u117 117),(R Z7414 u80 80),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),(R Z5263 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2221 108),(R Z5602 u102 102),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3570,Z6432,Z3570,Z3570⟩⟩,⟨⟨Z452,(R (R Z4879 u109 109) u117 117),Z7659,Z452⟩,⟨Z1381,(R Z5348 u117 117),Z1381,Z1381⟩,⟨(R u121 Z2541 121),Z5688,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3860,Z6801,Z3860,Z3860⟩⟩,⟨⟨Z683,(R (R Z4971 u93 93) u109 109),Z683,Z683⟩,⟨Z1650,Z5440,Z1650,Z1650⟩,⟨(R Z2874 u117 117),(R Z5803 u117 117),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4266,Z6974,Z4266,Z4266⟩⟩,⟨⟨Z910,Z5049,Z910,Z910⟩,⟨(R u116 Z1863 116),(R (R Z5520 u93 93) u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z3208 126),Z5976,(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4544 u102 102),(R Z7193 u80 80),(R Z4544 u102 102),(R Z4544 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4808,(R (R Z7450 u28 28) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1226 84),(R (R Z5291 u109 109) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5628 u109 109) u117 117),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3619,Z6636,Z3619,Z3619⟩⟩,⟨⟨(R u106 Z485 106),Z4895,(R Z7742 u28 28),(R u106 Z485 106)⟩,⟨Z1427,(R (R Z5369 u102 102) u117 117),Z1427,Z1427⟩,⟨(R u116 Z2602 116),(R Z5707 u127 127),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3986,(R Z6847 u28 28),Z3986,Z3986⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z4988,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u65 Z1700 65),(R Z5458 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2945 57),(R Z5821 u109 109),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4358,Z7046,Z4358,Z4358⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5203,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u46 Z1942 46),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3319,(R Z6176 u80 80),Z3319,Z3319⟩,⟨(R Z4640 u109 109),Z7224,(R Z4640 u109 109),(R Z4640 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4720 u117 117) u127 127),Z7267,(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),(R (R Z5231 u93 93) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2078 u102 102),(R Z5572 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3413,Z6272,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z328 71),Z4833,(R Z7525 u28 28),(R u71 Z328 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5315,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z5650,Z2402,Z2402⟩,⟨Z3743,Z6748,Z3743,Z3743⟩⟩,⟨⟨Z557,Z4937,Z7798,Z557⟩,⟨(R u126 Z1545 126),Z5403,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5736 u102 102),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨(R Z4066 u93 93),Z6898,(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5021 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5488,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u57 Z3029 57),Z5844,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4434,Z7089,Z4434,Z4434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4748,(R Z7355 u28 28),(R u1 Z39 1)⟩,⟨Z1125,Z5249,Z1125,Z1125⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5589,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3517,Z6356,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z405 1),(R Z4854 u102 102),Z7605,(R u1 Z405 1)⟩,⟨Z1341,(R Z5334 u93 93),Z1341,Z1341⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5676 u117 117),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3821,(R Z6779 u80 80),Z3821,Z3821⟩⟩,⟨⟨(R u15 Z615 15),(R Z4958 u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5426 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2813 126),(R Z5789 u109 109),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4210 u102 102),Z6925,(R Z4210 u102 102),(R Z4210 u102 102)⟩⟩,⟨⟨(R u84 Z892 84),Z5037,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5505 u117 117) u127 127),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5862 u127 127),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨Z4494,Z7155,Z4494,Z4494⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4785 u93 93),(R Z7418 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5277 u109 109),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2241,(R Z5606 u102 102),Z2241,Z2241⟩,⟨Z3578,Z6464,Z3578,Z3578⟩⟩,⟨⟨(R Z465 u42 42),Z4883,(R Z7692 u28 28),(R Z465 u42 42)⟩,⟨Z1387,Z5354,Z1387,Z1387⟩,⟨(R Z2556 u117 117),(R Z5692 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3864,Z6813,Z3864,Z3864⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4975 u93 93) u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1656 u80 80),Z5445,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2878,Z5808,Z2878,Z2878⟩,⟨Z4294,(R Z6995 u28 28),Z4294,Z4294⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5053 u117 117) u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5525 u93 93),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6008,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨(R Z4590 u109 109),(R Z7197 u80 80),(R Z4590 u109 109),(R Z4590 u109 109)⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4812 u127 127),(R Z7455 u80 80),(R (R Z268 u5 5) u8 8)⟩,⟨Z1235,Z5296,Z1235,Z1235⟩,⟨(R u108 Z2288 108),Z5632,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3639,Z6713,Z3639,Z3639⟩⟩,⟨⟨Z497,(R Z4899 u117 117),(R Z7749 u28 28),Z497⟩,⟨Z1432,(R Z5382 u109 109),Z1432,Z1432⟩,⟨Z2626,(R Z5720 u102 102),Z2626,Z2626⟩,⟨Z4002,Z6853,Z4002,Z4002⟩⟩,⟨⟨Z770,(R Z4994 u109 109),Z770,Z770⟩,⟨Z1715,(R Z5462 u102 102),Z1715,Z1715⟩,⟨(R u121 Z2954 121),(R Z5826 u109 109),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4374 u93 93),Z7056,(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5210,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2012 71),(R (R Z5551 u93 93) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3325,Z6192,Z3325,Z3325⟩,⟨Z4650,(R Z7238 u28 28),Z4650,Z4650⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4732 u127 127),(R Z7295 u80 80),(R u65 Z26 65)⟩,⟨Z1076,Z5235,Z1076,Z1076⟩,⟨(R Z2082 u102 102),(R (R Z5576 u93 93) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3437,(R Z6296 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z361 71),(R Z4837 u127 127),Z7538,(R u71 Z361 71)⟩,⟨Z1317,Z5321,Z1317,Z1317⟩,⟨(R u15 Z2420 15),(R (R Z5655 u102 102) u109 109),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3775,Z6753,Z3775,Z3775⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4943,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u15 Z1556 15),(R Z5411 u127 127),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5741 u102 102),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨(R Z4080 u102 102),Z6905,(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩,⟨⟨Z859,(R Z5025 u117 117),Z859,Z859⟩,⟨Z1814,Z5492,Z1814,Z1814⟩,⟨(R u57 Z3033 57),(R Z5848 u117 117),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4456 u117 117),Z7112,(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4769,Z7362,(R u1 Z43 1)⟩,⟨(R u71 Z1158 71),Z5253,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z5593,Z2207,Z2207⟩,⟨Z3528,Z6380,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4858 u102 102) u127 127),(R Z7633 u28 28),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R Z5339 u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z5680 u109 109),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3828,(R Z6784 u80 80),Z3828,Z3828⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4962 u117 117),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5431,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2826,(R Z5793 u109 109),Z2826,Z2826⟩,⟨Z4234,(R Z6937 u80 80),Z4234,Z4234⟩⟩,⟨⟨(R u84 Z901 84),(R Z5041 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 Z1849 108),(R Z5509 u93 93),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u108 Z3107 108),Z5866,(R u108 Z3107 108),(R u108 Z3107 108)⟩,⟨Z4506,Z7179,Z4506,Z4506⟩⟩⟩,⟨⟨⟨Z141,Z4793,(R (R Z7434 u28 28) u80 80),Z141⟩,⟨(R u84 Z1209 84),Z5282,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5620,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3593,Z6484,Z3593,Z3593⟩⟩,⟨⟨(R u106 Z476 106),Z4887,Z7713,(R u106 Z476 106)⟩,⟨Z1391,Z5358,Z1391,Z1391⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5698 u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3880,Z6832,Z3880,Z3880⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4979,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1666 1),Z5449,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5813 u117 117) u127 127),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4320,Z7001,Z4320,Z4320⟩⟩,⟨⟨(R u84 Z948 84),Z5193,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5529 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z3302 126),Z6048,(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨Z4610,Z7204,Z4610,Z4610⟩⟩⟩,⟨⟨⟨Z290,(R Z4817 u93 93),(R Z7465 u80 80),Z290⟩,⟨(R u57 Z1248 57),(R Z5302 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2302 46),(R Z5637 u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3656,Z6723,Z3656,Z3656⟩⟩,⟨⟨Z509,(R Z4903 u127 127),(R Z7756 u28 28),Z509⟩,⟨(R u84 Z1437 84),Z5388,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2634 u52 52),(R (R Z5724 u102 102) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R Z4020 u109 109),Z6864,(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩,⟨⟨(R Z784 u8 8),(R Z4998 u117 117),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R Z1734 u42 42),Z5476,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 Z2958 121),(R Z5830 u109 109),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4394 u93 93),Z7061,(R Z4394 u93 93),(R Z4394 u93 93)⟩⟩,⟨⟨(R u84 Z1013 84),Z5216,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2021 71),(R (R Z5558 u93 93) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3337,Z6212,Z3337,Z3337⟩,⟨(R Z4670 u127 127),(R Z7249 u28 28),(R Z4670 u127 127),(R Z4670 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4739,(R Z7300 u80 80),(R u65 Z30 65)⟩,⟨Z1088,Z5240,Z1088,Z1088⟩,⟨(R u57 Z2099 57),(R (R Z5580 u93 93) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3491,(R (R Z6312 u28 28) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z367 71),Z4844,Z7547,(R u71 Z367 71)⟩,⟨Z1326,Z5325,Z1326,Z1326⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z5659 u102 102) u117 117),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3782,Z6757,Z3782,Z3782⟩⟩,⟨⟨(R u108 Z581 108),Z4947,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u15 Z1563 15),(R Z5416 u127 127),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5745 u102 102),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z4098,Z6910,Z4098,Z4098⟩⟩,⟨⟨Z882,(R Z5029 u109 109),Z882,Z882⟩,⟨Z1818,Z5496,Z1818,Z1818⟩,⟨(R u121 Z3048 121),Z5854,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4470 u102 102),(R Z7130 u28 28),(R Z4470 u102 102),(R Z4470 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4776 u109 109),(R (R Z7401 u28 28) u80 80),(R u65 Z64 65)⟩,⟨(R u71 Z1169 71),(R Z5259 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2213 u44 44),(R Z5597 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3563,(R Z6412 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z430 65),(R Z4872 u117 117),(R Z7649 u28 28),(R u65 Z430 65)⟩,⟨Z1374,(R Z5344 u109 109),Z1374,Z1374⟩,⟨(R u57 Z2515 57),(R Z5684 u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3835,(R Z6788 u80 80),Z3835,Z3835⟩⟩,⟨⟨(R u46 Z656 46),(R Z4966 u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1637,Z5436,Z1637,Z1637⟩,⟨(R (R Z2848 u23 23) u39 39),Z5797,(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,⟨Z4246,(R Z6945 u80 80),Z4246,Z4246⟩⟩,⟨⟨(R u84 Z905 84),Z5045,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5515 u93 93),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u126 Z3197 126),(R (R Z5871 u117 117) u127 127),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4526 u102 102),(R Z7188 u80 80),(R Z4526 u102 102),(R Z4526 u102 102)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4800,(R (R Z7445 u28 28) u80 80),(R u84 Z179 84)⟩,⟨(R u84 Z1219 84),(R Z5287 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5624 u127 127),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3614,(R Z6552 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z480,Z4891,(R Z7736 u28 28),Z480⟩,⟨(R u84 Z1422 84),(R (R Z5365 u102 102) u109 109),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u116 Z2589 116),(R Z5703 u117 117),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3884,(R Z6841 u28 28),Z3884,Z3884⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z4984,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u65 Z1692 65),(R Z5453 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2921 116),(R Z5817 u109 109),(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z4342,Z7015,Z4342,Z4342⟩⟩,⟨⟨(R u84 Z998 84),(R Z5197 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u46 Z1929 46),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3306 126),Z6076,(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R Z4628 u109 109),(R Z7217 u28 28),(R Z4628 u109 109),(R Z4628 u109 109)⟩⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z4822 u93 93) u117 117),(R Z7478 u80 80),(R Z297 u102 102)⟩,⟨(R u121 Z1265 121),(R Z5306 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5641,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3665,Z6735,Z3665,Z3665⟩⟩,⟨⟨(R Z541 u79 79),Z4928,(R Z7767 u28 28),(R Z541 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5393 u109 109) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2642 116),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4028,Z6885,Z4028,Z4028⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5004 u102 102) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1758 106),(R Z5480 u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z2962 121),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4408 u93 93) u117 117),(R (R Z7072 u28 28) u80 80),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5221 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2041,(R (R Z5563 u93 93) u109 109),Z2041,Z2041⟩,⟨Z3352,(R Z6236 u80 80),Z3352,Z3352⟩,⟨(R Z4694 u117 117),(R Z7254 u28 28),(R Z4694 u117 117),(R Z4694 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29445 ok29445)
