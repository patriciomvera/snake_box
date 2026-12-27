import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37218 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3489988619) (lf 999895880608448560) (lf 155653)) (node (lf 88858040197222780681601030) (lf 123151745499176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 1130517864806744072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315726385) (lf 8560181037701221892104) (lf 7315726385) (lf 7315726385))) (node (node (lf 109960827576452) (lf 105557411708935) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243499) (lf 954863182198259764) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 1130514567479771162) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941725) (lf 6051207677487115059220) (lf 1941725) (lf 1941725))) (node (node (lf 10134659219) (lf 1008892084880736284) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 1035927976967716918) (lf 16644571321) (lf 16644571321)) (node (lf 14832804045) (lf 1130514569895690302) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 1071938082557329428) (lf 3457325) (lf 3457325))) (node (node (lf 1279038238836817932) (lf 10469720092) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758931077) (lf 109958277054536) (lf 13758931077) (lf 13758931077)) (node (lf 128108608413863) (lf 6493929528659879837704) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490145) (lf 855774095059959844) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138823) (lf 94567060111404) (lf 1044943977549987910) (lf 1138823)) (node (lf 26940786647049) (lf 918828887084269612) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124497688531386380) (lf 936825696159399948) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 111830139851395718072385586) (lf 7231790286609372577804) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000834017446539126980612) (lf 475147) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 1008916274136809524) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728659) (lf 1130534359360454692) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 8781343814799604269076) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 864776894657495068) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732412989545260630046) (lf 1035940071326974010) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457315920) (lf 1130531063107223622) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473723) (lf 909828289865531414) (lf 3473723) (lf 3473723))) (node (node (lf 4228112411) (lf 94565113888808) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 1008918473831350348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274537) (lf 6272631650169745866760) (lf 7047274537) (lf 7047274537)) (node (lf 3359091) (lf 882806693175001126) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 94567328989228) (lf 8191291221909447508030) (lf 2483134469)) (node (lf 11544125578) (lf 7379562415175108132908) (lf 11544125578) (lf 11544125578)) (node (lf 8707854107422429315212) (lf 1130514567077117972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 7010456379322219577356) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 1035940073810214988) (lf 647215) (lf 647215)) (node (lf 34638307680295) (lf 15435874356) (lf 34638307680295) (lf 34638307680295)) (node (lf 120960574849172) (lf 1130507971483648042) (lf 120960574849172) (lf 120960574849172)) (node (lf 3211535) (lf 8191102047635353419796) (lf 3211535) (lf 3211535))) (node (node (lf 819742003734659206) (lf 100066027552796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1153027620231151800) (lf 7527172407557188288576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709731) (lf 138004682096728) (lf 15906709731) (lf 15906709731)) (node (lf 3211591) (lf 1071939182068957206) (lf 3211591) (lf 3211591))) (node (node (lf 6509797393) (lf 1035927976698888232) (lf 6509797393) (lf 6509797393)) (node (lf 57729259970569) (lf 15033172058) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076604459) (lf 8560036922513145774088) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473789) (lf 891803991590617126) (lf 3473789) (lf 3473789)))) (node (node (node (lf 319495) (lf 425995) (lf 8560226107782356140102) (lf 319495)) (node (lf 95119232770189) (lf 954857686116761644) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 1130514567211335702) (lf 16040730831) (lf 16040730831)) (node (lf 140754200477928) (lf 792710506137124876) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5435957261) (lf 126453166194790) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 7822338321638029361206) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 138000521166896) (lf 5973385289) (lf 5973385289)) (node (lf 3277089) (lf 7305766418486741418004) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 900805693421453340) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 1008911876090445888) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 6051198663690790535176) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 8560036937906308562980) (lf 3490125) (lf 3490125))) (node (node (lf 15235080355) (lf 12885426216) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035209) (lf 138002266234954) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960551) (lf 909828288926007304) (lf 7449960551) (lf 7449960551)) (node (lf 85770967138332) (lf 882798991359115306) (lf 85770967138332) (lf 85770967138332))))) (node (node (node (node (lf 155659) (lf 9328607272) (lf 882809992917844030) (lf 155659)) (node (lf 127005875298467) (lf 737320) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 1130534357481406472) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657385142991847472) (lf 8560226073697495678984) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 352267) (lf 116557292929082) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 100062672109620) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 1130531060154433562) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249018081) (lf 828744804740546580) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403111059) (lf 10469310492) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 900825483422728250) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 1130525565012131902) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 6272631657866327261206) (lf 3375413) (lf 3375413))) (node (node (lf 846763051944411276) (lf 123155772080156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630151028807) (lf 9150593976835685220424) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941383) (lf 7305586267904576503816) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457383) (lf 8781695104366632828964) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204363) (lf 94567328596012) (lf 114361558040656) (lf 1204363)) (node (lf 10920940892388331929636) (lf 1116987273641361452) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130306155323595) (lf 1130485979774369812) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023603) (lf 666609716570521612) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 954868679756480523) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 1035940071326974004) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 1130507971215212582) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3514795) (lf 7010501419716539875348) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 1035913683047710748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935550622) (lf 116555346772026) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709958095056) (lf 1130525565817438282) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277119) (lf 1071957876451164182) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 109955995041832) (lf 6375858207) (lf 6375858207)) (node (lf 57729259987013) (lf 126457528238156) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032745) (lf 738665111585325064) (lf 8121032745) (lf 8121032745)) (node (lf 3408249) (lf 101166210547750) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 11543085067) (lf 891820484265033796) (lf 10000343173)) (node (lf 26941055131685) (lf 105564659515436) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1130525562193559572) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 8781343810401557757964) (lf 2040055) (lf 2040055))) (node (node (lf 1302673) (lf 116557561544788) (lf 1302673) (lf 1302673)) (node (lf 65425170161687) (lf 864791188308705334) (lf 65425170161687) (lf 65425170161687)) (node (lf 16577716423) (lf 1130517867088445482) (lf 16577716423) (lf 16577716423)) (node (lf 3326223) (lf 828755799856988180) (lf 3326223) (lf 3326223))) (node (node (lf 188425) (lf 85767947239452) (lf 188425) (lf 188425)) (node (lf 1597507) (lf 8486403099391829803072) (lf 1597507) (lf 1597507)) (node (lf 15235326117) (lf 5534653800828964536328) (lf 15235326117) (lf 15235326117)) (node (lf 3342663) (lf 828755800259641370) (lf 3342663) (lf 3342663))) (node (node (lf 10625756967207314882576) (lf 112155286781992) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 57730333745161) (lf 868442) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288167125515646877738) (lf 7305676339897124077576) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 94567060045835) (lf 936839987864404006) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 1368199) (lf 864791188308672523) (lf 8560226109981379395658) (lf 1368199)) (node (lf 130304007577741) (lf 1035922479141044268) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1130531059885998102) (lf 14966972615) (lf 14966972615)) (node (lf 2056315) (lf 891813890684928012) (lf 2056315) (lf 2056315))) (node (node (lf 401425) (lf 136348770959466) (lf 401425) (lf 401425)) (node (lf 7010591510958326464662) (lf 9150503894947532996662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 138001461477438) (lf 8120967257) (lf 8120967257)) (node (lf 3211559) (lf 7453367392674450538516) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 9150485866255372320796) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 9150593972437638709312) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780423) (lf 7010429355525432049672) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342673) (lf 765702102512386084) (lf 3342673) (lf 3342673))) (node (node (lf 1351717) (lf 954875276826345512) (lf 1351717) (lf 1351717)) (node (lf 1044945627757707400) (lf 1130484879457419272) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503516619794991923246) (lf 1044936277747367944) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 954848892238331932) (lf 8781695107665167712298) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 548883) (lf 126450682626059) (lf 1044939579503476798) (lf 548883)) (node (lf 126456052375686) (lf 15033172008) (lf 126456052375686) (lf 126456052375686)) (node (lf 113263322349706) (lf 1130493675819008012) (lf 113263322349706) (lf 113263322349706)) (node (lf 974947) (lf 5534689831825006821388) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 9328869434) (lf 1400971) (lf 1400971)) (node (lf 3288702993) (lf 136347495383092) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229322158224) (lf 792723702625468452) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162371) (lf 675621313871790100) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 7084324429206577840156) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 1008911876090232890) (lf 12953559197) (lf 12953559197)) (node (lf 15101321423) (lf 1130512371275055172) (lf 15101321423) (lf 15101321423)) (node (lf 3506485) (lf 747680007421476886) (lf 3506485) (lf 3506485))) (node (node (lf 8117414155484147122316) (lf 136349911810076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736546106405347334) (lf 136352864600136) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266394278) (lf 8781325793804024987656) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457387) (lf 8781415882289246978086) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597587) (lf 954857684640038923) (lf 1044957171689521246) (lf 1597587)) (node (lf 58827831894059) (lf 8264961094718503436332) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323589) (lf 1130496974890811412) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 6051207673089068548108) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 12885426187) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 1035944469373550644) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486509076) (lf 1130517866820010022) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227913) (lf 6494001592850987663380) (lf 3227913) (lf 3227913))) (node (node (lf 116558702747780) (lf 819740897981153308) (lf 116558702747780) (lf 116558702747780)) (node (lf 175926223028272) (lf 126450683035706) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589652176) (lf 114357464399952) (lf 140752589652176) (lf 140752589652176)) (node (lf 3408193) (lf 882787996242837526) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 126450682724392) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 116555346821204) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 6494001586253917896712) (lf 15638257865) (lf 15638257865)) (node (lf 3506553) (lf 855775194571587622) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074117765) (lf 112159246352436) (lf 936856480538820676) (lf 11074117765)) (node (lf 59926403964941) (lf 8486403088396713525292) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 1130494776001740822) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 8560027917512914272268) (lf 2023607) (lf 2023607))) (node (node (lf 1302663) (lf 1106010) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503480342) (lf 1035927976698921014) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135254830104726) (lf 1130534359763107882) (lf 135254830104726) (lf 135254830104726)) (node (lf 3293463) (lf 792714904183635988) (lf 3293463) (lf 3293463))) (node (node (lf 729109) (lf 7822284264148849655836) (lf 729109) (lf 729109)) (node (lf 5570617411) (lf 7822338327135587500096) (lf 5570617411) (lf 5570617411)) (node (lf 15906414757) (lf 6272523563778688778248) (lf 15906414757) (lf 15906414757)) (node (lf 3195211) (lf 1044936278955327514) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 7114014760) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 15033253984) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742765) (lf 7453277314084833198088) (lf 7315742765) (lf 7315742765)) (node (lf 1105931) (lf 1071947978161979430) (lf 1105931) (lf 1105931)))) (node (node (node (lf 2751602697) (lf 100064886997046) (lf 1044949469739286608) (lf 2751602697)) (node (lf 8707709976289488486540) (lf 9150593961442522431532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 765696606900404250) (lf 1712209) (lf 1712209)) (node (lf 208915397509228) (lf 855760900920426508) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 11879456909) (lf 16644137080) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 954863183674900534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 114361558327376) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 891794095985967124) (lf 3326247) (lf 3326247))) (node (node (lf 86871888846986) (lf 918820093004709916) (lf 86871888846986) (lf 86871888846986)) (node (lf 13758931139) (lf 136352327729216) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 7674512142180183867400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490133) (lf 7305703376888051138596) (lf 3490133) (lf 3490133))) (node (node (lf 11611185315) (lf 1117004865827602472) (lf 11611185315) (lf 11611185315)) (node (lf 50033081294923) (lf 1130494775062216712) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958094) (lf 855758701897170952) (lf 1958094) (lf 1958094)) (node (lf 85771235967004) (lf 1044936280431722544) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 1138821) (lf 136348770959400) (lf 107764488273988) (lf 1138821)) (node (lf 57727112241189) (lf 868392) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 1130507969470382092) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 6272559594774731063308) (lf 1007699) (lf 1007699))) (node (node (lf 42333143932933) (lf 9329000506) (lf 42333143932933) (lf 42333143932933)) (node (lf 106114751766673) (lf 1116998268757737524) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 1130512369127571492) (lf 1745107) (lf 1745107)) (node (lf 3227907) (lf 828747003763834900) (lf 3227907) (lf 3227907))) (node (node (lf 29139004465171) (lf 8264916049926136627228) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576148527) (lf 918844280247222330) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018385) (lf 1130514570432561222) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473719) (lf 7305703369191469744150) (lf 3473719) (lf 3473719))) (node (node (lf 253975) (lf 954857684640038952) (lf 253975) (lf 253975)) (node (lf 127007486189767) (lf 116561923440716) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 7305604282303086018568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 7453277330577507614758) (lf 3408241) (lf 3408241)))) (node (node (node (lf 872488965) (lf 1008900883859898412) (lf 882809986475393086) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 864785690750566444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132676) (lf 855765301315747860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 991349) (lf 6051225687487578062860) (lf 991349) (lf 991349))) (node (node (lf 253969) (lf 1117002668079775816) (lf 253969) (lf 253969)) (node (lf 1387172460461703188) (lf 126450683035700) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120960574963908) (lf 1130534359494672422) (lf 120960574963908) (lf 120960574963908)) (node (lf 3244301) (lf 7305658332095684329492) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 819740900128636956) (lf 100615985488019) (lf 100615985488019)) (node (lf 141300197744817) (lf 126450951569466) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859779) (lf 1130534362313244752) (lf 1859779) (lf 1859779)) (node (lf 3178821) (lf 8560181045397803286550) (lf 3178821) (lf 3178821))) (node (node (lf 6509813789) (lf 900819985864507432) (lf 6509813789) (lf 6509813789)) (node (lf 48933703852101) (lf 126458065109076) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030211084363) (lf 7305658325498614562824) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375485) (lf 882796792335859750) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221798021) (lf 126453166161972) (lf 8560199086184591867974) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 8265060173910305767468) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449862223) (lf 138001058545686) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 828755799320117260) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 1117015861950873696) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 7527172402059630149686) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 1130512369932877872) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 936849887495585812) (lf 3277083) (lf 3277083))) (node (node (lf 32437539397651) (lf 9150449837458353291292) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235326147) (lf 8265096213702441074752) (lf 15235326147) (lf 15235326147)) (node (lf 129757540286628) (lf 7453115184498247565320) (lf 129757540286628) (lf 129757540286628)) (node (lf 3342667) (lf 828753601907441700) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 1008911876090232872) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147913) (lf 16643981418) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941709) (lf 8781442887394336833544) (lf 1941709) (lf 1941709)) (node (lf 85770967089180) (lf 8560081977201117233194) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 900799099506311300) (lf 100064887128118) (lf 1071984262045827160) (lf 900799099506311300)) (node (lf 3288719399) (lf 11543593004) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 138001058578458) (lf 6510223433) (lf 6510223433)) (node (lf 2056381) (lf 1044912086343942156) (lf 2056381) (lf 2056381))) (node (node (lf 14027202705) (lf 864776894657396764) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 12214550582) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696388194831515674) (lf 138004280049768) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195179) (lf 936830092259754004) (lf 3195179) (lf 3195179))) (node (node (lf 1946378261) (lf 9150539909450900865052) (lf 1946378261) (lf 1946378261)) (node (lf 14295834821) (lf 9150503904843137646664) (lf 14295834821) (lf 14295834821)) (node (lf 135805726957799) (lf 8781316786604770230280) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473755) (lf 8560081973902582349860) (lf 3473755) (lf 3473755))) (node (node (lf 56627600613411) (lf 1035944469373550632) (lf 56627600613411) (lf 56627600613411)) (node (lf 58829979623499) (lf 1130507969201946632) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449976881) (lf 882780299661443080) (lf 7449976881) (lf 7449976881)) (node (lf 94567060045864) (lf 7674737344151785357360) (lf 94567060045864) (lf 94567060045864)))))) (node (node (node (node (node (lf 286725) (lf 9328558120) (lf 1044931877553242160) (lf 286725)) (node (lf 88859811084653856798556166) (lf 126450683035688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 137997836812296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047094321) (lf 8781541966586139164680) (lf 7047094321) (lf 7047094321))) (node (node (lf 1138699) (lf 109955995090955) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 100061598367796) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 1130517866014703642) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941693) (lf 6124994653782087483412) (lf 1941693) (lf 1941693))) (node (node (lf 10403094675) (lf 1035913683047612444) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115739) (lf 126456051843126) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832803997) (lf 1130517868430622782) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 8781695095570539806740) (lf 3522861) (lf 3522861))) (node (node (lf 86322065875085) (lf 8486511165991677591580) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295801989) (lf 13422510152) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526599) (lf 828744803935240200) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 8560145024297365651492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 94567328546860) (lf 1071965575314260038) (lf 1204359)) (node (lf 57727649128485) (lf 954857684640104492) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124496039062568972) (lf 1130517865075179532) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056439) (lf 7305577262904345001996) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017453136398098442) (lf 1138746) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12886352016) (lf 1035937872303685684) (lf 12886352016) (lf 12886352016)) (node (lf 1744981) (lf 1130496976098770982) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 6125057704176870785044) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 900805692213329948) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691372703) (lf 112157300195386) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025212113) (lf 1130534361642156102) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506491) (lf 936849887629803542) (lf 3506491) (lf 3506491))) (node (node (lf 6375596059) (lf 1116987273641295912) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 6493992579054663139336) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391859) (lf 891813892429758502) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 1116987274648551468) (lf 999903577189843006) (lf 4630618117)) (node (lf 94569476931722) (lf 8265006130714777223212) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898083468) (lf 1130517865612050452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147447) (lf 7305604284502109274124) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 112159515033676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307680279) (lf 136347495776308) (lf 34638307680279) (lf 34638307680279)) (node (lf 14967005383) (lf 1130511270018580522) (lf 14967005383) (lf 14967005383)) (node (lf 3244303) (lf 8560036929110215540756) (lf 3244303) (lf 3244303))) (node (node (lf 188437) (lf 900805692213379100) (lf 188437) (lf 188437)) (node (lf 1153027620231151792) (lf 7822320312737077985344) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638225093) (lf 1130534363252768862) (lf 15638225093) (lf 15638225093)) (node (lf 3227975) (lf 6493992588950267789338) (lf 3227975) (lf 3227975))) (node (node (lf 6510092317) (lf 100062672109608) (lf 6510092317) (lf 6510092317)) (node (lf 57730333810761) (lf 126450951569498) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261609034) (lf 8781397851398063046664) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506557) (lf 8781541983078813581350) (lf 3506557) (lf 3506557)))) (node (node (node (lf 581639) (lf 1138740) (lf 999907975236354118) (lf 581639)) (node (lf 103915728511141) (lf 9150539918246993887276) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 1130517865746268182) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410315186360) (lf 8560081960708442816524) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 139273) (lf 1117019160754192486) (lf 139273) (lf 139273)) (node (lf 100617327796375) (lf 8265060179407863906358) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901717) (lf 1130525564072607792) (lf 8120901717) (lf 8120901717)) (node (lf 3178789) (lf 7674701299961603538964) (lf 3178789) (lf 3178789))) (node (node (lf 50031738707987) (lf 8265042150715703230492) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 1116998268757950528) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 6124985639985762959368) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 8781397866791225835556) (lf 3178833) (lf 3178833))) (node (node (lf 12013887651) (lf 918844280247222312) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249747652) (lf 138003608412254) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449960527) (lf 936849886690279432) (lf 7449960527) (lf 7449960527)) (node (lf 85771235573788) (lf 8781541985277836836906) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 286731) (lf 105562176487464) (lf 891817192172601406) (lf 286731)) (node (lf 100066766635142) (lf 1035951066443415592) (lf 100066766635142) (lf 100066766635142)) (node (lf 927853687049044106) (lf 1130484879725854732) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657384043480219696) (lf 1044909887320686600) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 614411) (lf 116553870163979) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1116992771199516724) (lf 1450033) (lf 1450033)) (node (lf 8265082710607389065360) (lf 1130534358689366042) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018049) (lf 7010438369321756573716) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013723795) (lf 774704901304713244) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 918839882200645690) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 1044939575409836094) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391797) (lf 6493992586751244533782) (lf 3391797) (lf 3391797))) (node (node (lf 990878240020267148) (lf 1035913683316555804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027628456416746422278) (lf 123158724870216) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143297191) (lf 7674521149379438624776) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 6494019617145101828134) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335435) (lf 900814492802809900) (lf 999913478834339920) (lf 1335435)) (node (lf 10920940892388331913224) (lf 11543150636) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724082829) (lf 1130488178797658132) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 8191020978444014092300) (lf 2056419) (lf 2056419))) (node (node (lf 95118293049477) (lf 1035933476740448320) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557187603) (lf 112157300195380) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623764) (lf 1130511269750145062) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3383707) (lf 738671708655091732) (lf 3383707) (lf 3383707))) (node (node (lf 116558702747794) (lf 85769020932124) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819284126) (lf 1117009263874179130) (lf 12819284126) (lf 12819284126)) (node (lf 140752589668572) (lf 1130531063375659082) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309887) (lf 855766398478565398) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 112155286732840) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 1117004865827848268) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 8560027915313891016712) (lf 7047028777) (lf 7047028777)) (node (lf 3424633) (lf 999900283486847014) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074084997) (lf 100064886702132) (lf 8191246189211708604484) (lf 11074084997)) (node (lf 26941055131661) (lf 7527172396562072010796) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1130534358286712852) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 6493992581253686394892) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 14227767307) (lf 1695889) (lf 1695889)) (node (lf 11437260579116744491030) (lf 900819985864540214) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14966907031) (lf 138000118513706) (lf 14966907031) (lf 14966907031)) (node (lf 3211543) (lf 8560054943508725055508) (lf 3211543) (lf 3211543))) (node (node (lf 729111) (lf 85769020981276) (lf 729111) (lf 729111)) (node (lf 4765294659) (lf 900825485704495168) (lf 4765294659) (lf 4765294659)) (node (lf 15906709701) (lf 5682227753418909384712) (lf 15906709701) (lf 15906709701)) (node (lf 3408201) (lf 909828290133966874) (lf 3408201) (lf 3408201))) (node (node (lf 1335331) (lf 6040272936) (lf 1335331) (lf 1335331)) (node (lf 99135754527527676485877828) (lf 16643981402) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941613) (lf 828759097586614280) (lf 1941613) (lf 1941613)) (node (lf 9328607239) (lf 8560226090190170095654) (lf 9328607239) (lf 9328607239)))) (node (node (node (lf 1630343) (lf 900819990092513334) (lf 1044946171204403274) (lf 1630343)) (node (lf 6936768500368374268044) (lf 94565114265644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 1130534358420930582) (lf 16040714439) (lf 16040714439)) (node (lf 1007723) (lf 909828289194442764) (lf 1007723) (lf 1007723))) (node (node (lf 663569) (lf 1106026) (lf 663569) (lf 663569)) (node (lf 9076653869361651925158) (lf 112162400469046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 138001998348358) (lf 8120901705) (lf 8120901705)) (node (lf 3227943) (lf 7674728321559367811092) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 109961632350236) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926090784102505085681668) (lf 123158187999296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780391) (lf 7231790284410349322248) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391829) (lf 8560054952304818077732) (lf 3391829) (lf 3391829))) (node (node (lf 29140078370853) (lf 112156226453544) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044949476249747592) (lf 1130485978969063432) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040902862) (lf 1071957875511640072) (lf 16040902862) (lf 16040902862)) (node (lf 85771235835932) (lf 855785096081817648) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 548899) (lf 126453166161960) (lf 891820490707484740) (lf 548899)) (node (lf 1035927981061849222) (lf 126450951569448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1130494775330652172) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 5682263784414951669772) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 123151745236999) (lf 1663115) (lf 1663115)) (node (lf 4362477609) (lf 475188) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229187940496) (lf 1130500274499485732) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3187075) (lf 8559964871516177481748) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 7379472334386467536924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 105560230330426) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 138001863344196) (lf 15101321375) (lf 15101321375)) (node (lf 3522869) (lf 6494019608349008805910) (lf 3522869) (lf 3522869))) (node (node (lf 990895282651824268) (lf 819749693805658152) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12027736546106338197510) (lf 8486457149184428113996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8781695141208057757862) (lf 6493947543058389352456) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211631) (lf 828759099599880230) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1597603) (lf 954857688331354156) (lf 1071984267011932264) (lf 1597603)) (node (lf 58827831861283) (lf 819749697295401004) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724033677) (lf 1130500273425743892) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 6272568601973985820684) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 12886040640) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 100067571941522) (lf 116555346772020) (lf 100067571941522) (lf 100067571941522)) (node (lf 121510330785989) (lf 137999850078246) (lf 121510330785989) (lf 121510330785989)) (node (lf 3326217) (lf 828753600833699860) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 7379517370382741323804) (lf 1237015) (lf 1237015)) (node (lf 106115691421881) (lf 7114276922) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 1130525566220091472) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 7674737329858134196246) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 136347495333928) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745223) (lf 14227816532) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915977) (lf 828753600028393480) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539321) (lf 8560145025396877279270) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221601413) (lf 116557292929076) (lf 8560226106682844512324) (lf 13221601413)) (node (lf 26941055082509) (lf 900814490588217388) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1130496975025029142) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 6272640659568023879692) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 737291) (lf 1695879) (lf 1695879)) (node (lf 105015777091763) (lf 100062672142390) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254024700054) (lf 138001058758704) (lf 135254024700054) (lf 135254024700054)) (node (lf 3162395) (lf 8560081965106489327636) (lf 3162395) (lf 3162395))) (node (node (lf 5972860937) (lf 864776896402423836) (lf 5972860937) (lf 5972860937)) (node (lf 13356277955) (lf 8265060184905422045248) (lf 13356277955) (lf 13356277955)) (node (lf 129757943185604) (lf 6493884492663606050824) (lf 129757943185604) (lf 129757943185604)) (node (lf 3244363) (lf 909811793030365210) (lf 3244363) (lf 3244363))) (node (node (lf 6644097059) (lf 136347495383080) (lf 6644097059) (lf 6644097059)) (node (lf 110514274869385) (lf 136354475212896) (lf 110514274869385) (lf 110514274869385)) (node (lf 893005) (lf 7674638242969750470664) (lf 893005) (lf 893005)) (node (lf 85771235426332) (lf 8781695105466144456742) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 4899282953) (lf 1035927978913873974) (lf 1071971067906162768) (lf 4899282953)) (node (lf 8707709974640019669132) (lf 123156845821996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1130496975293464602) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105595) (lf 8560145011103226118156) (lf 2105595) (lf 2105595))) (node (node (lf 14026940557) (lf 774704900767809564) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844703002698) (lf 138002669437008) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3408169) (lf 7674755343157132083220) (lf 3408169) (lf 3408169))) (node (node (lf 85772310036618) (lf 112160655638556) (lf 85772310036618) (lf 85772310036618)) (node (lf 14295802051) (lf 8265060189303468556360) (lf 14295802051) (lf 14295802051)) (node (lf 108203214755541699262988326) (lf 666607517547266056) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539285) (lf 7453277329477995986980) (lf 3539285) (lf 3539285))) (node (node (lf 11611185285) (lf 13690830888) (lf 11611185285) (lf 11611185285)) (node (lf 58829174317131) (lf 1130496974085505032) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040902862) (lf 8560145008904202862600) (lf 16040902862) (lf 16040902862)) (node (lf 1116978478555529244) (lf 855780692129726512) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 1204357) (lf 1105960) (lf 1044942878038360132) (lf 1204357)) (node (lf 26940786663433) (lf 16643981352) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 1130511268005314572) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007667) (lf 6493920523659648335884) (lf 1007667) (lf 1007667))) (node (node (lf 42334217805837) (lf 136348502523962) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995944592) (lf 12885426228) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916739) (lf 1130514568150859812) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 7010456383720266088468) (lf 3252619) (lf 3252619))) (node (node (lf 3557007381) (lf 774704904928591900) (lf 3557007381) (lf 3557007381)) (node (lf 96111964126363120197550110) (lf 109957203165242) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338137) (lf 1130517868967493702) (lf 6510338137) (lf 6510338137)) (node (lf 3359035) (lf 7674638250666331865110) (lf 3359035) (lf 3359035))) (node (node (lf 516127) (lf 94564040146984) (lf 516127) (lf 516127)) (node (lf 15503794375) (lf 112157300310092) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 7453178234893030866952) (lf 1908841) (lf 1908841)) (node (lf 3441009) (lf 792724799788285990) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483101701) (lf 1035922481355735084) (lf 7674737351848366751806) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 94565114003500) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8117504253868195217548) (lf 1130507970007253012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958549) (lf 6125012663782550487052) (lf 958549) (lf 958549))) (node (node (lf 253959) (lf 13422878792) (lf 253959) (lf 253959)) (node (lf 11363716796102272647188) (lf 737332) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120960574963860) (lf 1130500274902138922) (lf 120960574963860) (lf 120960574963860)) (node (lf 3293453) (lf 7453232284685629177876) (lf 3293453) (lf 3293453))) (node (node (lf 10671546515) (lf 8264961085922410414108) (lf 10671546515) (lf 10671546515)) (node (lf 106115557171377) (lf 15435874362) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859747) (lf 138003608223832) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 936831191771381782) (lf 3195205) (lf 3195205))) (node (node (lf 237585) (lf 918834384642424872) (lf 237585) (lf 237585)) (node (lf 57729796874309) (lf 14227947604) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030211084331) (lf 7453232278088559411208) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391869) (lf 8781532975879558823974) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1105927) (lf 136348502523956) (lf 8781560015069509140550) (lf 1105927)) (node (lf 97318390292645) (lf 918828889097732140) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 1130507970141470742) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988130267224) (lf 765688908372852748) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1140957193) (lf 1117015862219309152) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 8265042165009354391606) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 1130514568956166192) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490077) (lf 1044936278552674324) (lf 3490077) (lf 3490077))) (node (node (lf 50029725442067) (lf 105563585773596) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624729795) (lf 954868681233039424) (lf 13624729795) (lf 13624729795)) (node (lf 129757942939812) (lf 630578720528236552) (lf 129757942939812) (lf 129757942939812)) (node (lf 3375437) (lf 7305658340891777351716) (lf 3375437) (lf 3375437))) (node (node (lf 15235063971) (lf 1035933474257109032) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035269) (lf 137999850315814) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941677) (lf 855785093397463048) (lf 1941677) (lf 1941677)) (node (lf 85771235524636) (lf 909828291207708714) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 900799099506311300) (lf 1116992772206690358) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 136350985551916) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1130507970409906202) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105581) (lf 1071933684510818316) (lf 2105581) (lf 2105581))) (node (node (lf 1204243) (lf 900805692213231644) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 8486511180285328752694) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 138004682702958) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 8781587009179482718228) (lf 3244331) (lf 3244331))) (node (node (lf 1946378253) (lf 116558702215196) (lf 1946378253) (lf 1946378253)) (node (lf 117111478853765) (lf 112163608428616) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407277777095) (lf 5682272789415183171592) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490139) (lf 8781442902787499622436) (lf 3490139) (lf 3490139))) (node (node (lf 30239724216359) (lf 116555346772008) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 1130511267736879112) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449944145) (lf 8560172030501967134728) (lf 7449944145) (lf 7449944145)) (node (lf 94560953106443) (lf 891809489148756016) (lf 94560953106443) (lf 94560953106443)))))) (node (node (node (node (node (lf 548869) (lf 100059182333959) (lf 1071953475720118320) (lf 548869)) (node (lf 88859811120685952419553286) (lf 7114276904) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 1130525561388253192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657385143260479568) (lf 909801897425715208) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 106507) (lf 109960491499578) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1008906378532012084) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 137999044771866) (lf 123709085556881) (lf 123709085556881)) (node (lf 1810621) (lf 6272568606372032331796) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 85769020833820) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 12214681654) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 104461859749950) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 828747003898052630) (lf 3178801) (lf 3178801))) (node (node (lf 103914386186389) (lf 1008892085552283676) (lf 103914386186389) (lf 103914386186389)) (node (lf 7822338331541218279556) (lf 8486511190180933402696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526567) (lf 7010438362724686807048) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359079) (lf 999889283538681892) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335431) (lf 819749699241558060) (lf 936859785516154954) (lf 1335431)) (node (lf 57727112224777) (lf 1008900880973856812) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531337228) (lf 1130525561656688652) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023651) (lf 7453151215494289850380) (lf 2023651) (lf 2023651))) (node (node (lf 95118293082253) (lf 900825487650652224) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 13422362676) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 1130500274633703462) (lf 48933972369429) (lf 48933972369429)) (node (lf 3449251) (lf 6272631656766815633428) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670533) (lf 954848888547082268) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886466742) (lf 1117004865827602490) (lf 12886466742) (lf 12886466742)) (node (lf 141302345490641) (lf 1130517869235929162) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522875) (lf 101165136805910) (lf 3522875) (lf 3522875))) (node (node (lf 4228112407) (lf 11543085096) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 123158993305676) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273269289) (lf 828752500516749320) (lf 57731273269289) (lf 57731273269289)) (node (lf 3252619) (lf 909828290939273254) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 1044939574134636606) (lf 4630814725)) (node (lf 11476942986) (lf 864785693569187884) (lf 11476942986) (lf 11476942986)) (node (lf 1695823) (lf 81372115566612) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 7453178237092054122508) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187979) (lf 1117004866834595916) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 868404) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005335) (lf 1130512369530224682) (lf 14967005335) (lf 14967005335)) (node (lf 3260687) (lf 8781397857995132813332) (lf 3260687) (lf 3260687))) (node (node (lf 1543675913) (lf 918820090991296540) (lf 1543675913) (lf 1543675913)) (node (lf 1153027620231119024) (lf 900825484630753344) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638225061) (lf 1130534363923857512) (lf 15638225061) (lf 15638225061)) (node (lf 3260743) (lf 828753601236353050) (lf 3260743) (lf 3260743))) (node (node (lf 532497) (lf 1116992771199516712) (lf 532497) (lf 532497)) (node (lf 48933703852041) (lf 15435874394) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261609002) (lf 6494019600652427411464) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539325) (lf 8560199068592405823526) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122439) (lf 100059450884103) (lf 1044943972181147718) (lf 1122439)) (node (lf 97318390243469) (lf 116559775957036) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 137998776336406) (lf 14966972619) (lf 14966972619)) (node (lf 140754200477880) (lf 855785093665898508) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3288473609) (lf 15435874315) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 8486421108292781178934) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 1130531061630828592) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195173) (lf 855765298966937620) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 8486403079600620503068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 12885639232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365639) (lf 6493920521460625080328) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211601) (lf 6494019616045590200356) (lf 3211601) (lf 3211601))) (node (node (lf 15235113123) (lf 1008916274136809512) (lf 15235113123) (lf 15235113123)) (node (lf 936859236700815496) (lf 138004682154094) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449960495) (lf 101164197281800) (lf 7449960495) (lf 7449960495)) (node (lf 918820095219302428) (lf 8560226092389193351210) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 548875) (lf 109960223064104) (lf 936853188446388286) (lf 548875)) (node (lf 126455045701766) (lf 123152416636968) (lf 126455045701766) (lf 126455045701766)) (node (lf 113263389532298) (lf 1130485979237498892) (lf 113263389532298) (lf 113263389532298)) (node (lf 958563) (lf 1071931485487562760) (lf 958563) (lf 958563))) (node (node (lf 1155211) (lf 116557561364538) (lf 1155211) (lf 1155211)) (node (lf 3288703017) (lf 12214255668) (lf 3288703017) (lf 3288703017)) (node (lf 941365585509941392) (lf 1130494776941264932) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248821441) (lf 7305586274501646270484) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161207443) (lf 6715389547731715719196) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 954868679756480570) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576312652513787934) (lf 1130531062570352702) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3424565) (lf 738672808166719510) (lf 3424565) (lf 3424565))) (node (node (lf 990895282651873428) (lf 126454307012636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217785703672605851654) (lf 126457259802696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 675614716802023432) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391851) (lf 828755801064947750) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597579) (lf 918828891312324652) (lf 1044949475108126800) (lf 1597579)) (node (lf 1400875) (lf 7379517379178834346028) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1130493676355878932) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 8559955859918876213260) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 1116998270033264704) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 1117004865827602484) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 1130512369261789222) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3178761) (lf 8191093040436098662420) (lf 3178761) (lf 3178761))) (node (node (lf 116558232961156) (lf 1116978477548339228) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 14227767354) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 1071967769841221706) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 8560145016600784257046) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 116553870114856) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 13691076684) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500509225) (lf 8781388844198808289288) (lf 66527500509225) (lf 66527500509225)) (node (lf 3449251) (lf 1044936279760633894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 9060171828) (lf 8560181070686570725444) (lf 13221568645)) (node (lf 24741897609229) (lf 7822320301741961707564) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1130488178931875862) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 7674584201973245181964) (lf 2023655) (lf 2023655))) (node (node (lf 1302667) (lf 7114276871) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 918834384642457654) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254830104774) (lf 1130525563669954602) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227927) (lf 8781415872393642328084) (lf 3227927) (lf 3227927))) (node (node (lf 5972877321) (lf 1116978477548388380) (lf 5972877321) (lf 5972877321)) (node (lf 5033730115) (lf 9150485886046581620800) (lf 5033730115) (lf 5033730115)) (node (lf 15906709669) (lf 6051162634893771505672) (lf 15906709669) (lf 15906709669)) (node (lf 3457353) (lf 936849887898239002) (lf 3457353) (lf 3457353))) (node (node (lf 2617548835) (lf 123151745237032) (lf 2617548835) (lf 2617548835)) (node (lf 99135754527527676485861384) (lf 9150621011627589025888) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 893035) (lf 7010555456314998652936) (lf 893035) (lf 893035)) (node (lf 105562176487435) (lf 999890383050309670) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 1122313) (lf 918834388870463542) (lf 8781695125257353756746) (lf 1122313)) (node (lf 8707709976289488486564) (lf 11543461932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 1130493676758532122) (lf 16040845519) (lf 16040845519)) (node (lf 1007707) (lf 936849886958714892) (lf 1007707) (lf 1007707))) (node (node (lf 5436219409) (lf 868363) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 954863182601158710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 138002266783818) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260711) (lf 882786896731209748) (lf 3260711) (lf 3260711))) (node (node (lf 87421711769747) (lf 8265060165114212745244) (lf 87421711769747) (lf 87421711769747)) (node (lf 11953832472922519257092) (lf 126456722931776) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029808136231) (lf 7305577260705321746440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 828759099465662500) (lf 3424597) (lf 3424597))) (node (node (lf 88253503491431971867082756) (lf 1008918473160097832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044949476249731208) (lf 1130488177992351752) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1958118) (lf 7305766411889671651336) (lf 1958118) (lf 1958118)) (node (lf 1008892087766876188) (lf 936849889374634032) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329000488) (lf 909834889216999492) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 15435874344) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 1130496974353940492) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 126453166161978) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 900825483422728244) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 138001058660388) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 6051225691885624573972) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 7822194192156302082076) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1116998268757737530) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 1130525565414785092) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359031) (lf 828759098526138390) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 900814488306286632) (lf 1302559) (lf 1302559)) (node (lf 13490512067) (lf 954875278302806092) (lf 13490512067) (lf 13490512067)) (node (lf 9076843046387410583718) (lf 828747002958528520) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3285391) (lf 7010555472807673069606) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 94564040146951) (lf 7305793463174249873470) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 9150404810258172526636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 101165002874900) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 6493929530858903093260) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980976582794) (lf 1008916277022687304) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 29140480991253) (lf 1117009263874179124) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 1130525563401519142) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 7010510426915794632724) (lf 3178765) (lf 3178765))) (node (node (lf 3691241495) (lf 7527091322972686172188) (lf 3691241495) (lf 3691241495)) (node (lf 106115691421873) (lf 737338) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181492323) (lf 1044949470611832912) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 891795195497594902) (lf 3522881) (lf 3522881))) (node (node (lf 14966841503) (lf 426024) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 8486511196778003169364) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712016073) (lf 7010510420318724866056) (lf 16712016073) (lf 16712016073)) (node (lf 3187075) (lf 7305793449980110340134) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 116557561364532) (lf 999906875724726340) (lf 11074183301)) (node (lf 59926403915789) (lf 9150485875051465343020) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 1130500273559961622) (lf 6375989319) (lf 6375989319)) (node (lf 13872496543863466164312) (lf 828753600296828940) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695903) (lf 1138778) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 12214288438) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830006422) (lf 1130507971886301232) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195163) (lf 8781442893991406600212) (lf 3195163) (lf 3195163))) (node (node (lf 729097) (lf 8486367050803601473564) (lf 729097) (lf 729097)) (node (lf 13624713411) (lf 918839884214009920) (lf 13624713411) (lf 13624713411)) (node (lf 129757943185572) (lf 7010393326728413020168) (lf 129757943185572) (lf 129757943185572)) (node (lf 3260747) (lf 1044919782925336602) (lf 3260747) (lf 3260747))) (node (node (lf 11208532131) (lf 475176) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035271) (lf 15435907174) (lf 128107132035271) (lf 128107132035271)) (node (lf 892973) (lf 792708307113869320) (lf 892973) (lf 892973)) (node (lf 774704906874748956) (lf 828759099868315690) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 79791760605864921497911300) (lf 1035927979182309430) (lf 8781695128555888640080) (lf 79791760605864921497911300)) (node (lf 8707709976289488437388) (lf 126455380754476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 1130500273828397082) (lf 5436448841) (lf 5436448841)) (node (lf 2056429) (lf 882782498684698636) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 85765396955164) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 1035927976699183158) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696389844703002650) (lf 16845832280) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3457321) (lf 8560199058696801173524) (lf 3457321) (lf 3457321))) (node (node (lf 86871821664394) (lf 8486457122796149047324) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747322053) (lf 8486421118188385828936) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777123) (lf 8191020976244990836744) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359067) (lf 7674638258362913259556) (lf 3359067) (lf 3359067))) (node (node (lf 94569074278532) (lf 116554273030184) (lf 94569074278532) (lf 94569074278532)) (node (lf 50032947060803) (lf 1130500272620437512) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902862) (lf 7305793433487435923464) (lf 16040902862) (lf 16040902862)) (node (lf 1116978478823964700) (lf 8560145030894435418160) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1335429) (lf 327691) (lf 936857586492899398) (lf 1335429)) (node (lf 57727649128487) (lf 819749693805723692) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 1130512367516958732) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 828743704692031500) (lf 811059) (lf 811059))) (node (node (lf 80999653353768227677749252) (lf 136348770959418) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886352044) (lf 918844280247222324) (lf 12886352044) (lf 12886352044)) (node (lf 14295916691) (lf 1130517866685792292) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 693635712381304852) (lf 3260675) (lf 3260675))) (node (node (lf 5704491029) (lf 94568469331996) (lf 5704491029) (lf 5704491029)) (node (lf 11732417495893935505438) (lf 1035937872303685690) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510338129) (lf 138001997561926) (lf 6510338129) (lf 6510338129)) (node (lf 3391803) (lf 792716003695263766) (lf 3391803) (lf 3391803))) (node (node (lf 778271) (lf 1008900880973791272) (lf 778271) (lf 778271)) (node (lf 15503777987) (lf 13690945612) (lf 15503777987) (lf 15503777987)) (node (lf 8121032807) (lf 693629115311538184) (lf 8121032807) (lf 8121032807)) (node (lf 3457393) (lf 8560081975002093977638) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630585349) (lf 1035922481624170540) (lf 891817185730150462) (lf 4630585349)) (node (lf 94569476931722) (lf 1116987273641410604) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707800064226900869260) (lf 1130511268542185492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958517) (lf 6272586616372495335436) (lf 958517) (lf 958517))) (node (node (lf 385055) (lf 954875280248963148) (lf 385055) (lf 385055)) (node (lf 1387172460461588500) (lf 1035951066443415604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 117112082825364) (lf 101166479269930) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326221) (lf 7674593213570546450452) (lf 3326221) (lf 3326221))) (node (node (lf 12282159251) (lf 8486322014807327686684) (lf 12282159251) (lf 12282159251)) (node (lf 141300197695665) (lf 868410) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 138004279394392) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 999881586957287446) (lf 3227973) (lf 3227973))) (node (node (lf 532509) (lf 954863182198259752) (lf 532509) (lf 532509)) (node (lf 44535120437257) (lf 136353669906516) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076801099) (lf 7674593206973476683784) (lf 61030076801099) (lf 61030076801099)) (node (lf 3416479) (lf 7453376409769309945894) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 136348770959412) (lf 936857580050448454) (lf 73735)) (node (lf 97318390292621) (lf 9150503889449974857772) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 1130511268676403222) (lf 14027448519) (lf 14027448519)) (node (lf 141303956300009) (lf 8560054939110678544396) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 139277) (lf 15033171979) (lf 139277) (lf 139277)) (node (lf 135802505339063) (lf 900819988146356278) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 936845487771353136) (lf 6510288981) (lf 6510288981)) (node (lf 3178785) (lf 1071957876316946452) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 7527172387765978988572) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 9150539929242110165056) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 5534689829625983565832) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 7674593222366639472676) (lf 3391821) (lf 3391821))) (node (node (lf 11476983971) (lf 105560230330408) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 138000521404464) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906480301) (lf 882806691161735176) (lf 15906480301) (lf 15906480301)) (node (lf 819740903148535836) (lf 1044936280029069354) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 109960357789828) (lf 1116992772475125814) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449485359) (lf 900819985864507444) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 1130511268944838682) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105565) (lf 8781695091172493295628) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 918820090991149084) (lf 1812111379) (lf 1812111379)) (node (lf 16644513974) (lf 1008906379203444790) (lf 16644513974) (lf 16644513974)) (node (lf 15101305037) (lf 1130511271360757822) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 999880487445659668) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 1035913683048022044) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490495621) (lf 954873079279550536) (lf 13490495621) (lf 13490495621)) (node (lf 131407277777063) (lf 6051207670890045292552) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277151) (lf 101166076330020) (lf 3277151) (lf 3277151))) (node (node (lf 56628003282983) (lf 1117009263874179112) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979607107) (lf 1130512367248523272) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449944113) (lf 7674737322161552801800) (lf 7449944113) (lf 7449944113)) (node (lf 94567328481320) (lf 8191246178216592326704) (lf 94567328481320) (lf 94567328481320)))))) (node (node (node (node (node (lf 548871) (lf 100059182333963) (lf 8781695110963702595632) (lf 548871)) (node (lf 88859811120685952352403462) (lf 136347495645224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263389532354) (lf 1130531058946473992) (lf 113263389532354) (lf 113263389532354)) (node (lf 1657385143260479536) (lf 936823495189987336) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 221195) (lf 112159514787898) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 1035927976698888244) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 1130525562596212762) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058959399813308) (lf 6493929535256949604372) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 14161191059) (lf 1116978477548240924) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 136351656640566) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927826794610844) (lf 138001460691006) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309873) (lf 693636811892932630) (lf 3309873) (lf 3309873))) (node (node (lf 103914386137229) (lf 9150593952646429409308) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 1008916274808094792) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7231799291609604079624) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424615) (lf 1044925280483475492) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597575) (lf 819749699509993516) (lf 1044946176573243466) (lf 1597575)) (node (lf 57727649128457) (lf 94565113954348) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082885) (lf 1130534357749841932) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 7674512144379207122956) (lf 2023635) (lf 2023635))) (node (node (lf 112710479126669) (lf 900825487919087680) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 1008918473160097844) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 138001058676774) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 6493992585651732906004) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 1008892084880834588) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886466718) (lf 13690830906) (lf 12886466718) (lf 12886466718)) (node (lf 1153045214564942032) (lf 138002265997386) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244351) (lf 1044936278686892054) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 100059182432296) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 1035940071595622476) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032777) (lf 7305649318299359805448) (lf 8121032777) (lf 8121032777)) (node (lf 3375481) (lf 936849888703545382) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9463472261) (lf 11543830572) (lf 7674737355146901635140) (lf 9463472261)) (node (lf 1417261) (lf 9150449846254446313516) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 137998642118676) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 8559982881516640485388) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 13690830859) (lf 1187975) (lf 1187975)) (node (lf 65425170161703) (lf 16643981364) (lf 65425170161703) (lf 65425170161703)) (node (lf 14161600663) (lf 1130514568553513002) (lf 14161600663) (lf 14161600663)) (node (lf 3293455) (lf 6494019607249497178132) (lf 3293455) (lf 3293455))) (node (node (lf 5972877333) (lf 954848888547131420) (lf 5972877333) (lf 5972877333)) (node (lf 1153027620096901296) (lf 8265042170506912530496) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906660549) (lf 5460866824533992112136) (lf 15906660549) (lf 15906660549)) (node (lf 3293511) (lf 7305658335394219212826) (lf 3293511) (lf 3293511))) (node (node (lf 794689) (lf 12214255656) (lf 794689) (lf 794689)) (node (lf 57729796874249) (lf 136347495776346) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176133265261412394) (lf 7010528434717234380808) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3383707) (lf 8781559997477323096102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 100064886734902) (lf 8781695123058330501190) (lf 1237127)) (node (lf 103915728511117) (lf 1008900880974168108) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 1130525562327777302) (lf 16040714443) (lf 16040714443)) (node (lf 136905708339384) (lf 882806691430170636) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5435957257) (lf 15436177510) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 918834386655871030) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 1130534360165761072) (lf 6510288969) (lf 6510288969)) (node (lf 3162407) (lf 8560145015501272629268) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 900805694495195164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 8486511185782886891584) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 828743704423596040) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244369) (lf 7674611236765148987428) (lf 3244369) (lf 3244369))) (node (node (lf 8338730055520019054755) (lf 13422362664) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8560226109437932765320) (lf 1130480481410842632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 61030076833871) (lf 999900281473581064) (lf 61030076833871) (lf 61030076833871)) (node (lf 954848891969896476) (lf 1044928579018358826) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 286739) (lf 109960491499560) (lf 104465953390654) (lf 286739)) (node (lf 1035927981061849222) (lf 1117015860944044072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112163810721930) (lf 1130488178260787212) (lf 112163810721930) (lf 112163810721930)) (node (lf 1007735) (lf 8781695088973470040072) (lf 1007735) (lf 1007735))) (node (node (lf 1269899) (lf 6040272907) (lf 1269899) (lf 1269899)) (node (lf 4362477613) (lf 7114014772) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322190992) (lf 1130496975964553252) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303889002688) (lf 7674521155976508391444) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013756563) (lf 774704901707366428) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 105559156588602) (lf 12953559213) (lf 12953559213)) (node (lf 1576312102422429726) (lf 1130534361105285182) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3473717) (lf 828753600967917590) (lf 3473717) (lf 3473717))) (node (node (lf 990895282651873420) (lf 10469851164) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736542807803314182) (lf 13422641224) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266394310) (lf 8559964864919107715080) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441003) (lf 7305676356389798494246) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335443) (lf 954857688062918700) (lf 127555697705048) (lf 1335443)) (node (lf 58827831877675) (lf 7527091331768779194412) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 1130494775867523092) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056371) (lf 8781316788803793485836) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 12886007872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 13690830900) (lf 12282388643) (lf 12282388643)) (node (lf 12544308434414017740820) (lf 1130514568285077542) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 8781388850795878055956) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 10469408796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592305) (lf 123151745499194) (lf 4362592305) (lf 4362592305)) (node (lf 140752589668560) (lf 1130534361910591562) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375425) (lf 7305793441184017317910) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 123151745187880) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 136353133035596) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016103) (lf 6272640657369000624136) (lf 16712016103) (lf 16712016103)) (node (lf 3473785) (lf 1071957877524906022) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000375941) (lf 9328607284) (lf 909834882774548548) (lf 10000375941)) (node (lf 59926403964965) (lf 8265042159511796252716) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214727) (lf 1130493676490096662) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 738667310608580620) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 9329000538) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 100061598400566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122059885166742) (lf 1130531061228175402) (lf 122059885166742) (lf 122059885166742)) (node (lf 3277079) (lf 7010555462912068419604) (lf 3277079) (lf 3277079))) (node (node (lf 172041) (lf 10469457948) (lf 172041) (lf 172041)) (node (lf 5033746499) (lf 109964048269376) (lf 5033746499) (lf 5033746499)) (node (lf 15637979301) (lf 6124949611188743929864) (lf 15637979301) (lf 15637979301)) (node (lf 3162443) (lf 101165405241370) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 126450682773544) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 126458870415456) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742797) (lf 7305703361494888349704) (lf 7315742797) (lf 7315742797)) (node (lf 136348770959367) (lf 1044926379995103270) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 40134925950981) (lf 954863185889493046) (lf 999913472794493008) (lf 40134925950981)) (node (lf 8707655931444491223180) (lf 1008900881645305900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 1130494776270176282) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007675) (lf 1044936278015803404) (lf 1007675) (lf 1007675))) (node (node (lf 9731940489) (lf 16643981323) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 8265096208204882935862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 114361558278224) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 8781532965983954173972) (lf 3309863) (lf 3309863))) (node (node (lf 711654513434574986) (lf 8486421093999130017820) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13490495683) (lf 12885770304) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798918) (lf 7453151213295266594824) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473749) (lf 7010555471708161441828) (lf 3473749) (lf 3473749))) (node (node (lf 10773096719422698307588) (lf 112157300195368) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 1130493675550572552) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 7453340364479616499720) (lf 16040902862) (lf 16040902862)) (node (lf 1035913685531148316) (lf 101166881636400) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 1106053) (lf 136348502523944) (lf 936856486981271620) (lf 1106053)) (node (lf 22542605918217) (lf 136347495776296) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 1130500272888872972) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007715) (lf 6124985642184786214924) (lf 1007715) (lf 1007715))) (node (node (lf 24740152582149) (lf 9060565050) (lf 24740152582149) (lf 24740152582149)) (node (lf 91880723694654925561987088) (lf 954868679756480564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107603027) (lf 1130507971080994852) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 6125012668180596998164) (lf 3219847) (lf 3219847))) (node (node (lf 5704425491) (lf 774704903854850076) (lf 5704425491) (lf 5704425491)) (node (lf 35738356244535) (lf 12885426234) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 1130534361507938372) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 7231916392896497319958) (lf 3408183) (lf 3408183))) (node (node (lf 253979) (lf 918828887084204072) (lf 253979) (lf 253979)) (node (lf 13893181639) (lf 9150539935839179931724) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 7010456377123196321800) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375473) (lf 7305703377987562766374) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1089541) (lf 94567328858156) (lf 7674728344649111994430) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 100067101294636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 138001058529300) (lf 121509793800333) (lf 121509793800333)) (node (lf 1126035161941164210) (lf 675616915825278988) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7527046286980775231620) (lf 1035937874518523976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387172460461703204) (lf 14227767348) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510330671253) (lf 1130531060959739942) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195149) (lf 7231871355800711905300) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856606773254) (lf 7822239228152575868956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 15033172026) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892579) (lf 1130531063778312272) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 8191246163922941165590) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 100059450884136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259986953) (lf 123159530176596) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093896) (lf 7231871349203642138632) (lf 136355080093896) (lf 136355080093896)) (node (lf 3219847) (lf 7674728331454972461094) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 9328869428) (lf 1044942872669519940) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 109962706092076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 101165137092630) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 7305658327697637818380) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 927828394321723526) (lf 1035951068926492768) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 101717107957911) (lf 105565330604086) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568218308758) (lf 1130511270421233712) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244315) (lf 855785094202769428) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 864776897476165660) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 954868680159297600) (lf 14161584323) (lf 14161584323)) (node (lf 127558517031076) (lf 7305541231908302716936) (lf 127558517031076) (lf 127558517031076)) (node (lf 3293515) (lf 6494001601647080685604) (lf 3293515) (lf 3293515))) (node (node (lf 11476967587) (lf 105559156588584) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 136354877866086) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 8560081958509419560968) (lf 7315497005) (lf 7315497005)) (node (lf 774704907143184412) (lf 792726998811541546) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 79174032212100) (lf 100064618692662) (lf 1044957166320730200) (lf 79174032212100)) (node (lf 3288719403) (lf 1116987273641803820) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 101165405528090) (lf 6510223437) (lf 6510223437)) (node (lf 2056413) (lf 999876089399148556) (lf 2056413) (lf 2056413))) (node (node (lf 14026940553) (lf 819740897712603164) (lf 14026940553) (lf 14026940553)) (node (lf 12886417590) (lf 100062672404534) (lf 12886417590) (lf 12886417590)) (node (lf 12765696389844702937114) (lf 138003608961118) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162411) (lf 8781559987581718446100) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 954848890023739420) (lf 1286173) (lf 1286173)) (node (lf 13758963909) (lf 918844282260521032) (lf 13758963909) (lf 13758963909)) (node (lf 128108608643271) (lf 8559955857719852957704) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440987) (lf 792723700276658212) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 1008922871206674472) (lf 1368103) (lf 1368103)) (node (lf 58829040083011) (lf 138001058430984) (lf 58829040083011) (lf 58829040083011)) (node (lf 7449976913) (lf 7674728314962298044424) (lf 7449976913) (lf 7449976913)) (node (lf 10469212171) (lf 882802289893998640) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 1597573) (lf 1138728) (lf 108863999901766) (lf 1597573)) (node (lf 57727112241161) (lf 900814488306352172) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531386436) (lf 1130514566540247052) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 679987) (lf 7010429357724455305228) (lf 679987) (lf 679987))) (node (node (lf 81000833945388945089052676) (lf 1105978) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879678096) (lf 954873077803057204) (lf 11879678096) (lf 11879678096)) (node (lf 1728707) (lf 1130525563267301412) (lf 1728707) (lf 1728707)) (node (lf 3285391) (lf 8559982885914686996500) (lf 3285391) (lf 3285391))) (node (node (lf 5704687637) (lf 819740897712701468) (lf 5704687637) (lf 5704687637)) (node (lf 11732417495893667069982) (lf 13422362682) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510288977) (lf 1130525565549002822) (lf 6510288977) (lf 6510288977)) (node (lf 3440955) (lf 855785094336987158) (lf 3440955) (lf 3440955))) (node (node (lf 2080595991) (lf 1035922479140667432) (lf 2080595991) (lf 2080595991)) (node (lf 15503843527) (lf 8486511192379956658252) (lf 15503843527) (lf 15503843527)) (node (lf 7047274569) (lf 6125057697579801018376) (lf 7047274569) (lf 7047274569)) (node (lf 3482023) (lf 8781442903887011250214) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 94567060553772) (lf 936853182003937342) (lf 1409392645)) (node (lf 94569476931722) (lf 11543199788) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132620) (lf 1130512368053829652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 828747003226963980) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 112159514902604) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 15033172020) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 138001058709546) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162383) (lf 747678907909849108) (lf 3162383) (lf 3162383))) (node (node (lf 12282224791) (lf 819740901202378780) (lf 12282224791) (lf 12282224791)) (node (lf 869299194305118384) (lf 16643981370) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007331) (lf 130850138996824) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 1044917583902081046) (lf 3162439) (lf 3162439))) (node (node (lf 794653) (lf 1008906378532012072) (lf 794653) (lf 794653)) (node (lf 48933166948361) (lf 123152416637018) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801067) (lf 747672310840082440) (lf 61030076801067) (lf 61030076801067)) (node (lf 3441021) (lf 7674737338654227218470) (lf 3441021) (lf 3441021)))) (node (node (node (lf 188423) (lf 425991) (lf 8191291226307494019142) (lf 188423)) (node (lf 103915460059301) (lf 8265096202707324796972) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966989007) (lf 1130512368188047382) (lf 14966989007) (lf 14966989007)) (node (lf 141303956185273) (lf 828759097855049740) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473613) (lf 15033524320) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 109963377180726) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 1130517867491098672) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244321) (lf 7231979442191768993812) (lf 3244321) (lf 3244321))) (node (node (lf 50029859659795) (lf 7822320292945868685340) (lf 50029859659795) (lf 50029859659795)) (node (lf 15235342531) (lf 116561118134336) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 5682263782215928414216) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 747687704002871332) (lf 3457357) (lf 3457357))) (node (node (lf 12013854883) (lf 1116998268757737512) (lf 12013854883) (lf 12013854883)) (node (lf 128106595131529) (lf 138001460928574) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 891813890416492552) (lf 1957999) (lf 1957999)) (node (lf 819740903416971292) (lf 1071957877793341482) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 109960827576454) (lf 12214919222) (lf 109960827576454) (lf 109960827576454)) (node (lf 3154468903) (lf 918834384642424884) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 1130512368456482842) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 5682272796012252938260) (lf 2105533) (lf 2105533))) (node (node (lf 1812127763) (lf 954848888546983964) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 123157516910646) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 1130512370872401982) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 1044916484390453268) (lf 3309867) (lf 3309867))) (node (node (lf 1946329101) (lf 85769021243420) (lf 1946329101) (lf 1946329101)) (node (lf 14295867589) (lf 116561655005256) (lf 14295867589) (lf 14295867589)) (node (lf 135805324288199) (lf 6124994647185017716744) (lf 135805324288199) (lf 135805324288199)) (node (lf 3318163) (lf 1044936279626416164) (lf 3318163) (lf 3318163))) (node (node (lf 56628540153895) (lf 14227767336) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 1130514566271811592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449747505) (lf 891787498916200456) (lf 7449747505) (lf 7449747505)) (node (lf 3489988615) (lf 936845485422542896) (lf 3489988615) (lf 3489988615)))))))
set_option maxRecDepth 524288 in
private def p37218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ac68b8d2f008a0d3400a513d866e0b64192512da20a3284369915b197244b410b916aa25b44b489e514d857e0cb48b450dba1b60a5a89ed105194232e40e680610da602348ad856f229a339c12e8cd1011209fc8b6913d06560c9c15f833704021bac3d2911f0d86035c22280c2a27b15bc369825d19a209fc0448061036a350c89180c30d861a6c375911d057e44f28b6c6d322b6038c8b5cc09008e42f289ed13d064945368828ca119720734369808d0ade091c33c8675051609b4122802f228a322c043914d01d245028a6c6d3011a0914012915b088a448c06b81b51a85450613c806101861c14361832d0d360c9437582bf04014416369915b0ade091c130826500a23344673808904ee45340688195036a06c46a18c6b2246017c07480c30d861a6c375910519724504382911d065a0afc19251418436450289fd13f0dcd441603481d5220a082a8b4c29721b608028b3c7b50dcd4536369856f04ca01448ad86790ce60c9c1a3914d217a3022369c6d3019a459a369c56f22c619e433a86d304e6459c0d88c6b0292050c8b451678ade459c8b151699896302402a90e4a2cf44f419351658f6e1b52369cc270ade458c06e912d010a091c12d8245194200bc0198041228a322c0bd809d0d6a1a4c3699165064e03540da81b10822350c6358d2f01fe13bc0b351658ade44f48b1c6790cea4586138827522bb02448ae515b8ade19e433a80c501920c9c14c915b04e2457e13a915d83ae09128adc56f01920c9c14c8ce7065a446c06580c5048e19e433980a901e603bc2068d39068e3024697912d05b201740458cb904f2086c89450b18826437c216842b1a46345c69c806308920d2c1d291571a86119428a8517216145663da873ea2af112403181a322ab030c36191538d361d0c1c547558f6e1b0234fc1670daa1b6434b869f0d821d54061800707fd15be2b78cfaa2a31b643ca8754a22719e43399112a29f023c0b85127a24e05ec0468c26a23f18bc311806700d20bbc88f456f8ade01948a7456f8ade339c19b832701920a6a2b7d13b19a215bc1248ca10496309c8a4914f981245368a681b12295453619582db22970524635514980a2451e0778076a28b06b45f25143820205028a0c077181144fe3da86aca27b0cdc67d513b8122090289cc42b0819431604990c4a26f1a843775135a1be135a899c04700ed1e363de878ca2630b6c0a0512f8dde030c35086c6a25b06540cb8199191631ac895c08f225502ee05e80bb223b0744100456f8ade447c88e512b821205d2382c29701861c143da86bea25303b414b87050d261afc061844708924482893c17702f205ec6258c27224b013c057512388aa1144890cd2321be34ba88fc0d1065544762b7911b065606c4635911d0292302288ed10f00ed446e064832aa23301a488bc1d504154456032807c8f3b181c353c6a70f39444e07a9111868e0c9a887c6750c56012c02685588adf15bc6a086730c46199416d814b18d5443600f803303e9442e02690a48adf15bc53d510381de01ea3dcc7b90ce115be881856ea21319dc31690af86f212e25f2c08f02e915be88286750c5a18ac311856f0aa6164426884d3036a11a485486aba15e14522b7cbe50c5a188c2cd8a792212295c2d88a750a6a190432b87a70d561e142b7838709a544262758d40a20f18b431183a108d21342882c2d919f5440e16d8cfaa20318b431184d2a1ff0dd487bc5010971078687b871a83bf077c0f08636a1fb16cc330465989561dc432c86a98d521ec2053c0a708851cce3d4870b8f7a1c2a352c7ab0d4a1ccc19850fb8c961a2c17a8664a1f3076c01a472f8e5e1c563e38714a1ef1f1c38450c985721c3633890c90e1943d631c86588edb1eb43b650f38ef61e0c39147758f8e1dd2878c7ad0e1908fe0f2823ea1df0c4434344938a0217641bf8438891312240658492a1db154c875c681097143a600d80310709097e04881d7047d08f60eb825f0479439e26584c30225439603290e381ea01da870c105024d10261ad8408a1bf024c231835b082143760808126a1ab435470383af1bfd435686a8e09076637f286dc6e70f6a1c1286cc0c901961452333c6490ccd435e1878686a1ab0f0c1d68e00a1a701ac32683a0a1a31d14867c7950d9d43361d0857f8aee15fc31b50cb819e034c01a50c98f5a1efa0edc1d903b618da863c093180a43162328410a187192433050c188da035a85fc6250c62134285ec06500ed42ee27e8442a17301941f0807aa16f177434350b580ca03d403d50b380ca0f7c03d50b1871611ec39f87b50ec5102604984630811135631184d0899f135431384cea15f19cc33b8530a15b14942918686a1572ffc2778c04a147024c1aa90a2a153117403583cf06a60e82853c06508ba0f5c1d050a580ca03dc1ee8078a147109c22d8408a14319c419887bb0f7a1cc284fc64309d2196284ec50506261a1a84dc66d07f2173c279c4f30ce21dd484cc7c70f71425e0ee823ca12b19b42e783f90b8d424e12b90918ce21c043cf87c0a11f18b42ee908d89fa1a1a845c66d07f213e2243c47f090e035a844c6390b5a139432d50878c72190c32c50858936127401a50838bc6179406150818baa0a3c305507f8cde0ab418b8308a0fb174c20f507b83fe08a232ac6390ca92e8e23a84791745) (ReplayFast.packedGroup 6 0xb6c1969217011e2f940b8802f0046006c081819303ea451c8fa90db017547ce03e91f3243206545f281030036023c0b880650cf219dc8a38192a4370664630521980ca065490c801b2262485a90cc065242e0b6c88d8076a3e701f40ca91f3242e2f94017801b03ea47d44d252178332065c62651f380fa0654895819723e62fb2905c195032e0664639912b18a547ce10d89a480fb0a2c03e51d7846e030c3aa86f88def1ed437b4697a3e6475c60a407d8c461a5c8f6807d1a6f18b4269407d80ca15bc887807700fa03dc1ec8d36a413019486f8d2501ee0f5c03f510388ae114c226844500ca10ac8db8c1f1a4a0f5c02391028d2f15bc8f491ed24121a5c229845723dd1a5e2b791e923da4824074806104fa1a7c9058bf30112030c90286c10d2e1be490b827d051a0744044862b0c4608dc2e08bff23de437c2b6859914e9485e0e8808904fa091c8b182370b822ffc89c918aa41702441208245048e458c130802f039647d48a29141010e2fb2904c0e9043648240488241048a458c012802f006645149059203010e48560a48c4ca4171114226845308b210446928d2901e606d406b5209a416482422984572422484e0a48c60a423437c907c14918bd483666390df1989482e0449206a413086c0749205240f0524629520583a245048828a18a40702441208245048e072c8a05201881a10ac2098039013d47fe0e8856d040d47f606191fba32644728fcc7a50dd547de07f918ca3eb085410d8beea3e7094c1258c8ea3e3006c5f246b18f4a1ac28f7cbff21be2ff28f4d1e923db06c416d832aa3d717fc65851e98d3e479e628814b196547962e08caea3c7114c22b8caf21be32b28c6c05f2319478607680c2a3bf1f1c38d4d378bfe17f469b51dd8ac215b469051db81aa0caa215c09321be103460e842b1a35476631e82b70e66195a8ebc24918214756657856d1a311ade3db86b6a3a70afc88e51d198de32042b690df18fd4266310867121321e828e7cd1b099634ca8e6c5e11791472e07991c980a202ba8e3c08900c207448d182370dd247163db86f8a327464c37551c380c2468a8e0c19702f6030c04f91bf8d7e1ed435a51bd811a011c05751bb80ce01e48dcc6790cee011c02481908d2700e4350807504061ab400986930e7e0e3289cc45b227146de22984571a311a8e3a480c30d461b22350c6e70dde1a4c35086ad0e8e460a34dc69b236b1b0c06151b38bfe33228d8c0c30d7e1b0c349869b0d5a1d0c8c1d18300e946be061838d0d8646b63d28742a3571bbc3bf8746a35301840318caca34f09f42ff8cb11a36468c22b86ef0d421d1c1c851a5839609128d1c1d10405468666c919f8ada466a89cc08d2271467633c86730c5e188c17783470649466e1a78392a3332f940178244a32f0184100911d0396091465d519188a6115c8c7ccdb21be33628bcc5c1069e13bc2025177a1be347a41ac0fb01fe4514639469f8ade1a7c41a80690cf219cc1a38325064e0b940648c59231e050c03b8049186d42e602590b8a2e701dc024804b185945ae2ff8cf2a223012403b4835a2c644ec03486790cee0b64192911b0656082c19680cd01aa06540da81ad003a00cc0e581d5031e104441a911118ea305c6498cbb19c6336c0bd84ef049a245a888c05f222245ac8bb8249049630428b5c05f193645e48b551118cf219dc0c78c15191e31cc6638ccd04a605ec2778916906b06c4066913b22e6314a34fc0690d3e075441a869f22e244440d89190a32b1e943665191a322014436951938f4a1b0a8c8cc59231f05245fb51118cf219cc888518d81861b0c34d86cd026d462e2ff8c008e0f1a8438351898bfe320a8c3d185190e069c6265185833e068c6335183800a0e328c0c5b100f545fe2e08c60a2fb021c0448c728d3f19e4339869f064e0cac16c8346a2eb31d40cf8c548d3f03240d8869f00d2313c0a18149185a2fbc02780768d3f06c4064869f18aa05245fa9151808e1b4e03480768d3f15bc046916d0d3e1b4c0e781b1032a03540348249106a02342ff8c5919e6017c8bb913919d9334e034883585b2082a369c06904160b6465f469f8cf219d4046916d04da15bc00e802f0066451441a8cd3019203540ca81b5016602bc208841302ee1a7c0d886d28d3f00bc8a281cb003a01a4044828322ea017c34f917918ea338c66d80ff08b213bc2e0840322a2059a8bdc7950db145e6110824922ee01dc5ff51778506022422985c1046e1be434b86c101d2030a34fcc9318da327c64d80ff01d21a7a669c06906560b648b88077192a334c1108bf6a2eb19e433a916d04da45cc19582d905ca31628b9c02f228a00cc06a81b50362104462a8c4f189a318463382490b8213bc53546d38da6314a41ac6790cea02348b6826d0ade20d416c89a51432441465f51718cf219cc0649110a20b08bc4ea4835805e4514019801d0cf219d4046916d04da0c9488d832b065a02cc05780d5032a06d40d8841302ee10448828c5518a6319c6278c4d18c209f404480e908b213bc12488350e09441602f86d3220a45ae141808919b6326c694824901d2116438251058b822862369ccbb18e6333466380e904fa021c07f869f88b213bc34f456f8cf219d42b786d3011a4414896916b22df09b48b6c1dd048945ae896913d19f5456e0e780890866)) (q (ReplayFast.packedGroup 6 0x2c5a948d12b035e319c94481ad18b60a1407181572392065406a80cd00ba4a2c06186bf0f6a1ad49468c0d0072053c614810302e605dc04f809d0826091c206923718c2314c2e087faa51f0cb4123829a87ef44ac06a80cd006203ec0818411002a30a463083f702fe027a946d12b2466053c614528b81120214629927718194a26228845518c2437c62f528788a2030a942ccd5058a31528cad1950dad4a0e9208b128eab005406187550d291bfe3bf86fe99eb055467a4c939926457465d527fa4fe322a935c1d724d54a062088c9aa4ff0c14668473d8f4a1cf293ec101226149ee3968748a4f30cdc1515277811a09741205275a37e030a939c05104c2075c0fa52718d82030a937ccbb060a3352936c09122d949ae048825b0485334e0ea8cd2a4d30c140b24c37828a30da933c305046949960d68326a4c3022411a524ba2de030a0b8c08f0cf219dc14d80c901e205c4916cbe50206064a38ec7bd0e3948563ca86fca39313548c0c06d22562a3a559c0c9054513560b68a19156631d426a8bed043631e463782df242913565598c7509aa30ac032804900ee03dc9168c830bfe322a559c4d518562acc8a0c06524952ace5f6921509aa30ac0808a190cf219dc5598c6f042e31b402a8127031e03c49304ab382da0b7c63c49778ed21af639686bc925703c4132829a8e37023407882652391135626a8c6d022a1e4c5f680650e36012c8a388eb91e6263a3c9c153190913560b68a19158a31e426a8bed042e31bc16f81451899135608a86770c5a1c6c25d84d48e37019433c8677032246e48a345e989aa2acc08e892a89ab046c08f897686330eac63e416d8cf219dc26a816d185606344c7811b158905b650c871b167a1354582912b011e23ac18c88ed0f26460406a81af18ce05b4628821122da445c105855d18a6313c01981cb158a07ac208823718c21be422885f10f6e17a4635416da2561e4c8c080c9011e19cc33c9241248a0c541a188eb0cee07fc5ea816d02e6064c9328c4f2282085c0238beaa4cb19cc33c9241248a0c541a1926184ca0a7a0b6c0c9225630a4047801b02da45044c7817f181a09940575181a2561e4c04786730cf249049228315068623ac33b817117ca064c017801b01e2082c62881ff17aa49848a0cc4f042e08645f5918118d11e4e47582c50f262f94017820b2281498e32b92598ce21ea43de87ba8f2706bc89582c5228223ac10888eb222e1e4a632c70f0deb1e7c37a47938c56188c33a862d0aaa160426b45e98f2617a244bc01b008e064c0b944d5912e44ac26a4a8f98ca2a3a8b7c7950d8931960a5815517d52a3e63281491805225e38d9241248a0c5433c8673112e31345478bed00ca012403b80f506852a3e0a68c84951303240689110912f019c08081410366321c44b8bd10a36321244bc6770ce614aa3fdc5f118d5196631c849709c61962354c6a90ee11c6e38d925318f604cc26a926318751356316810317ca06bc26a471b8e362a3c44b889914321fec91a86790cee30ac0c6811b12951fee33c8675224a31e45448c7524b231b40f582150ff645bc6375259a24a2a2463a911b222e0154637821b00ee2fb2544c33706491c6e38d8a890c4618b48f6832b036a1342544c71b246a31e238dd25915122f7c929866905520c2c38d87c70e120ae4931c1471a0d4986047817502e219e433b802f0036040c0fa82650325497e311862d09a149762d78554a4b70f542465259855a2b1431e866906161c6c3e387090cee18b456282b9022a047c25d8bbaa4af190c32b82cd043a0cc23d5c7ad0f55495636380c2a4a731ec8958c5aa4a33164927d12b18f11dae3de876aa49b18f415482b8a49703d4888524988223402923c245198149061969241167949169208b12a4870cdc63c5241960a0c5c5b7523fa34648f62ae85eaa4770aa415b52399a02114c6875237811e090291ac1ad065544ae0d5912aa467023c081818302e5467623085f099f333e44d2516b98e617046404cf98516467434f856f0ff6329c10a821b043a32545fb8cf922d6444e0649112a2d742e48b5519d8ff646744d28ca7042a086c64a8bf700964892855d0ab17d946768ce832b05ca17b4311862d0b1648c626b922788da17c28cec7fb0516188c31680d5036206d42fa9227233948be23080d6a45709dc13c8ca2906b017c6668835034e04da8f9c34f00291fee14587fb23d247b48f9922b05b23144916814917e148b60249224a4571fec14591e92453487c19551f3a3da188c31691f300d20b641958211036a489e2c584d6a3e731448a0c143185d44960819144a1b707540fa4c2d8192033489248f391e6302c0bc8c0e91e705fc0bd8c2a8ff71fec86d91f3227619e433b862d244a006c0238049009601348a29131031e12fc0748c2d22fa08544794c2d985a050c62748f3a27645044798999023a30c2912c06500ee488606585f08ff7436c8f9913b01d21fec00d914522fa44c49109141043647d45f580552447050c5f447fb8ff6488c898c067036244c2911d13b0ff645148be91f301d2436c910914104362fac0a58c02a443481c5f9514183a248648a047fba3e61fec90fc0d50be11fee01791f301d2436c13c8061064e0cb40fa91f50ff648763829219888a17c286dc279227619e433b81950172482c1958327057e) (q (ReplayFast.packedGroup 6 0x10342088d2308260d548e08d17184e0eac89c91571a7101be07187fb0362179c0fb806f196a34246439201199a0c14948845308ae45de8bb8d28a523480466681d103ee321c043819501aa033402e80c30d821b0c3db87a50df21d0c11d85c11a52437c2088d1f06920d542b692911a2948060fb8c87010e065406a80d1019a017412280330396075c2088c9f1a52085c01d84530e4e030c2ae856d0d7e347c3da92a680df038c3fd81b1032a017433c867308b24a5c1a1806f256a021c06186c30f4a1d0c90092a9195232bc95d8ca4a57b0cbc5b252a9a57a4aa410d821719254af6339867903620d0c06681cb039a491c1228c93198e4aee19792b989de2d92954c459032a017404380c30d8a1e543be86c30f4a1bac339867903620d0c10082bf255211640ca92b31a014aa6954832f25724a82954c08708b22d9495492b989de336a95ac6730cf21fec0d8834308b207dc0ca80cd18de31ec63a8c7304360cbc12288b103964aa2037c6730cf21fec0d89297068611640fb8195011201bc6378c7b18ea074410d832f25514a5e22c80e303ee065406a80cd00ba4a5c8e48c6f256a45f4639916b0186170486f84110d86474463f834906aa1e9463e874325214ad60fb819501aa0344066805d048a49dc93580330396303c63680850072085c06187270d7e15742b687b518fe4a9e35692a6a52f1164071819500ba021c06186c30f4a1d0c03792010d8a1e543be86bf0f6a1ad406692b509de331c1209277048e4a5c60f52b5832a143a959c4ef0a1d4abe66384ef1789480606a80cd00ba0fbc208803306920d541228cc319464ad4906406f88b2038c0ca805d010e030c36287950e521b0c3d286eb0e861afc3da86b50ff606c406a80cd0c56188c95790df081a10442cc841306924acc1aa847122724adc0378c1d02f6480295bc0871956304c01e817b013d01be043805d0ada468c1c6806f0756470460d52b58ada4a42959c5e70ff619cc33b852d019a03540d88459032a017404380c30d8a1e5439492af081a104c86f86bf0f6a1d8c35a92b3060a0c7459d8b3703861474900856d19614ace6818cff0a3a0ec423d52af832a4abc68084ef256317045e452af8cd20c1459a8321167a13bc27685bf0b7632bc5f09211858e0b0484c50838b822cca3fdc5e724bd1c9e89782028bcf05240fb862f0c4606d40d982f318b6313462885e70436085c62a8c4f24d6314c182872703fe2b52393c149036631442f3821b18aa487c0fb8c4d036a316c10b8c4f24d6314c1829083010e0a14071819500ba1fec3938b3a8ff731ac315862304762ce437c85990f6e437c3608c6108a6030a393c62b0c4631ac2cc85c121be31822f3c149036631440da8c5b0c5e188c17980d50bce490495087fb210607dc6268087050a038c0ca805d0e4e1bbc3bf86c701860fec22b921118c11c9e1428201062e27522f3c1490366314484181f7189a021c0da8c5b050a038c317862305e6065406a805d0e4e080c2ae85e70bea3154635856d18be437c630845301861afc36087b50f6e1ad437c92af18a60c142e0823a8bcf420c0fb8c4d010e316c0ca86790ce60a2c1a19245243e31ac2f392a8a10703340e581d1048a314a393c05d029206cc0da8c5b03ee313407180870c5e188c179819501aa19e433986ef0efe1b1c3938343248a420c3fd4727836605240fb8c4d18a206d462d8285032a1bbc3bf86eb0f4a1c9c35d92af18a60c1418e52af83ee06cc626808701c603341209277048e4a5c60652ad860a2b52955c5c119814aa6143805d01ca030c36187a50dd6080c2f08b6ea54f0e841d180748f471ef43d18620a54b074418292a3848e08d2950caf9253f0c5c59a529d80aa049a94dc5e315ed4a66182831aa48f03340e581d1248d4a5e01c817b01394a4e668926b194144d6311862d0112022c89a8cc6a51b0a0413b8cd483ef05240fb528981aa113c2298d1f1a86323e2c585f490d30a2466843f7a4da323c109c0d1222d07de0fb8157239206bc0d6912b032a01746288c5b18ce49b4071928918a6022414080c30d7e1b0c3da87a50d5a1d0c94682bf042631842e08c6b07ee21a2109c0d501a2033402e90df0822317c019834906aa084c62e855d25230eac1c651838aba0832434c0d500ba17d42c588690aba317c63483b723054a3689581af18ce4a240d68c5b03ee31449368c530502038c0ca805d0112030c36287950e524a3462a832f063d4a3689581af18ce4a240d68c5b03ee31449368c530502038c0ca805d0112030c36287950e520654064928b863e469619682a290d303542be85f487ef44ac0fb8c5124da314c0ab91c901aa03440669117041608446278033044a10446348c610afa170463541f782ae47240d781ad22560654066805d0c5e188c0fb82f32522052462d8c6701c60a14944886925164a340618c0d0d7e1b0436180390f6a1edc3d286b50d2a1bac8d28217189e49ac62981d107ee05cc0bb809d045e2b528d2c0cd223a08048d28c5290d344ac0d6814918b60a1407192910c5e188c0fb82f302ae472402e86790ce60d0c62a821b065e21a4949529588b2448a8c9d19304094a460a48157239206b4895805d0cf219cc62d80e3050a4a441a1928504360cbc4589293a25606b462d832f035e319c94481950e0a091c91b8c53045e) (ReplayFast.packedGroup 6 0x59c07f92bf18b506de8bc831b2592487c0fb806f24da45f40ca805d18ba030c0db92e9836a4b8e66082831a1d06de037926d03ee06dc2b78283240d317618d8c5d0a1206d4959c149255131760a49179259201bc06a80d1019a319c2778c6108224b2c1aa8c5ca2f30c6c964921f03ee01bc936917d032a017409981b125523304687828301861b043db875107ee45e468043f783ee01bc936917d2592065402e831b243e343c66082830186035406880cd08224b2c1aa8cfc82b305641fb81b1042601bc89e8c59829231621fbc17706364b2490f821303ee01bc936917d032a01746608d0f050605e40bd80c318763064360871b185a1edc64b82470d2a1be41fb431b80de487c0fb926d22fa4b240ca805d10d2030c18d8c3da592487c03781f701aa034406692dd08224b2c1aa8c7c86374acc0fb806f24da45f4964819500ba487c43480c30d8a1e543be831b199230f496b8ccd251f1474285431b863607dc037926d22fa4b240ca805d243e21a406186c10f6e1be436a821301920c140b2800f046a091c14f4c3da56607dc037926d22fa4b240ca805d243e21a406186bf0f6a1d8c06a80cd19920ec496b8ccd09de1474663847b1837104c206431b83ee01bc936917d2592065402e921f10d2030c36087b70df21b5410980c901a203340bb831b183623cc9718305251e05ac00780fd046a30f41238053015d4b8e0bc8c3098370c6c0bb92b303ee01bc936917d2592065402e921f10d2030c36087b70df21b5406480cd25d20c140b5817b0022003c60d8235048e02bc97183b118454ba60bb92b303ee01bc936917d2592065402e921f10d2030c35f87b50ec603240668cc9076205ec60a804f0162312620981bf08f50c6e95986770ce6312429681b325d64acc3398677189214b40d9806f24da07dc8be921f10d24b240ca805d01861b043db86f902ba084c36287950e520c6c0bd817725d13126037926d03ee45f490f88692592065402e80c30d821edc37c815d04261b143ca8729063605ec0bb8c4903664ba4975c179029230a2974c1f700de49b48be814925a7314c6068c4f185a4a8e0e792a2989307dc959815d02ee0c540db817902f64b4c6218c4925cf147459b52d38202049c60dc06f24da487c43492c9042607dc8be81950192034402b804f182a4a3c60d431b80de49b44348195019203440ea831aa56707dc037926d22fa4b240ca805d243e21a406186c50f2a1df496992dd25ce331c96b92b2a5cf487c96992dd03ee01bc936917d2592065402e886901861b043db86f9060a4ba411a824725cd4ba690f92d325ba0c140fb806f24da45f4964819500ba21a406186c50f2a1ca410980c901a2072c93688690637082c15f91a506354b9e10992e581920a7a971c1f700de49b48be92c9032a017490f886901861b143ca87290d861e943a18213019203441c6855d25c3084414d82bf065a0c6a947c05d01861b143ca87290d861e943a186c10f6e1be41d5834b071a1574106821103960afc11a928f06354b7e196829aa5bb01bc93681f725b7472496cd16b191510162e08404a5af01bc93681b3240d4b562778980a5674acc6664869850221a2969d2c9243e07dc037926d22fa065406a80d1019a01742068411084e44e420992d319a2330c14492cb01854b4e96481f700de49b48be819501a2017414080c3259631f460d803923814b4628492cf870e4b36311862d09ad4b2e36187a50e860d24019805d0756460c1c652c9a43e115c22a8d430366452a963d13d19ed4afe89e8c588427084c95f8cd503624b0295fc21301aa4afc8c885f119cd250e0bd8942a58b170459e52c385020c14008801302d60ff411d52bf83ee01bc936917d042632ec140819500ba030c36287950e5207dc1098c7500de065406a80d1019a4afc67181b32583052462a52bfa4da32ec1408305166a0c8427782bf19b61044019820aa503089c1db91b180ba46c2924c6a307210c661828b1685930d241aa831907150b0e16482c3213147de8fb8c5299f7437c69443f780de49b466081f722fa0354066805d0076073c00a823706921704924421380de49b406a80cd0cf219cc33a85f10d3e0d0c95d8213065e0a4c6878cc119d20fdc01981d5082209b468085c113410fde03780d104160b7c95a421380de03542f8869f0ce619e41a192bb24da448c0fb867504260fdc6458cd1147209b40ea806f01a2082c67d82df22950fde0fb806f24da45f40ca80d501a2033402e92bf0e0a0884960820b07ee491401981d50b824a02960c1f700de49b48be819500ba4afc06186c50f2a1ca415f831e842707dc037926d22fa065402e8d0f257e084c38252bf8bc62dba95dc28d051e2782109c22104264ad60a48c5aa36f46dc691844f1a5d4aa668481b318b54a5e35f80c2a40344e46804a39865e0c1451c4213992e33a416f8212a2474a3413d8cc080df03542f8806e96230c1428e8b108ff745f463981d10e4d01be3fd81b100de179e2f38287051232a22f3ccb9050a343a037c0e30ff606c42f381f7032a033402e806f1972322c6878d432246021c06186bf0f6a1b8c9008cd1048a09040e581d7048e328410b9291807607ba900c1f71916021c0ca805d2246030c36087b70df21b5406a80c9019a0c140e88235048e449c0b28169002200042778d2f21be)))) (q (q (ReplayFast.packedGroup 6 0x11ac68f83b1069e033c22380e7010e01740d08c5d199a0a04976c0c30d861e943a192e9871a4b5e2ae85ec98bb01748b68245196a075c1428c5d193d32ae02e87430dd60e341d58cab19ae074410d8202a2af10441a491568d631ac406141638be2058c27786230c5a11ac23392ef09ad058e8ce8162a3070244122802525d9058e97892d705024bec27781a302c6021c02e92691a4a03fc073844b01861b0436187b70f4a1b5437c87430dd605948c185f50aba4c0468c8c8f195e0b140e88206a307349422580cf01a6032c2358d190762460c97b8234a5af13bc0d1808725d24b5c0498467004e104297dd19d25f54c1666d8cc7062a19e4339867501e60d0c60f82712607092c51c52ed8cf219d40488241048a035c0eb92eca5f7019c0b192d705024bc427781a3010e017469280e70896030c36187a50e861bac97d85f50aba4c0468c8c8f0af632bc695821f23454c0622592ff80ba4bf61d88390a5f7021c2778d2501ce068c02e844b01861b0c3d287430d821edc37c86d500ce033c065846b1a320ec48c1823525ee059497cc0110715460e02e81cb002607441c69183195d4bde0bb86770cea091c97b80af016a014c21c52f78cee19d421f8c1f01362c9a96bc4ef0346021c97492eb25ae4832974cd25198e112c048916d048a48040e581d725d14bd601380d682c74bc40b152dd849233e20b1c16323e70524934416382c6058496e91f31a124bce8f68cf6a3fb34cc043844725e6333413f91fca5e734cc22383ef010e055c33c86770cea480c6719277184a10fc0c7841711f947ce0438305199a02448b692eb048a32d469481cb03ae0a1464f8217007647cc8ce8d32a3e7017407384470e4e030c2ae86c10bea1edc235869523e6347a96ec06725ba13bc97792f188ce17c28b8c0f122e14bbe68091ed19d94b762778161010e0c1496e81b7012245b412281cb03ae4bac68c92e908ba17c2976c0f304e94bae04882450066119c20852e980ba34646928caf193611ac073844b050a085c2fa855d0e4d4b76182816125af467422a84ef010e01bc33b86752402024c233840d082200cc1a483550886025496b9157048a05628abc08701ce0ec48ab52d784f6035c12280f11975480602e8cc71a4a038c048916d048a0ec465781d7050a326c62ec0c3042e00ec358c6c30d6201d261ecc25227234ca109cc27227234e20fbcd091a063064277920082b3333460a8cc909de44e4663406f81c601bc0fb80d502b2084c63f90df191e4b72614d2b11a010fc6182816a84270fc40ac81f700de49b48be819501aa017461e81b5036630a490f821318ba437c96b92e90daa1edc36092eb01854ba60b3816901fe0c1462d4213a43e30f40da83f102b2035497482132512437c975d2df24714a2669191b7089a05ec2154213a5d2487c06a806f02b230f40da8c2903660fc410981f724da45f40ca80c900ba030c36087b70daa1be43a892d32512437c0a48c5b18c24b0c202528999fe0c1494452e9a5ae30f6037926d187a487c06a8159185215bc1418213259344f465f4c3da43e01bc1098159187a0fc40fb926d22fa065402e80c3259244f40d88c58a5931b143ca877d0d821edc3a886f90daa45f40ca92c902d2059c00892e3060a33fc68790df080a3402971c6c50f2a1df4666850b0a36332a964c195019203340bb92c925a64b7c67f90df02f205ec6808c3b183217040278403082602c296fc30516694b4e6879127060a091c0b5800f04694b2666681bf0a151b2636480c2a5670c14962526998ce13bc63043f79a8613bc89043f182b201bc06a83f7036a06cc61483f118ba437c647917f829245e6635845318c131760d98c5ca2b749b46628c8f22f130a66148281050633fc6478d0e985349b46608cc5191e21a21f8c3f107ee06cc0da815903ee01bc936917d032a035402e80c30d821edc36a86f91852437c64792d722b6059400780ff047645fc635515b87ee4b5c0da8509060a4aca614cc5f198a33fc07f926887e30fdc0d98c29243e01bc936815922f2084c0fb917d01aa032402e817b07e21134229842b24250fc60bd80c102b605748909127184e111c1fd83f1048e099469c8b23047232848ad86fb257f1e9434c5179a41a114c6684c2987ee06cc0da806f24da45e461492a390d24b8a614c3f703ee01bc936917d032a017406186c10f6e1be40ae81770366084c0fb806f24da45f40bc817b029230a4606871b25a54a260bb817902f630fc60e871b185a4a8c64c517982b201bc06a8c8f241d0fde1fb91790292319a8bcc3f709de317486f921298bb056490743f780de056461e926d036e07dc8be819500ba06c418d83050502030c1fb86c10f6e1b5437c8165001e08d412381f700de49b48be819500ba030c36287950e52084c06492df063930f606a85f1252a347c9448cfa87ef01bc9368159036e06c418d828103ee45f40ca805d01861b143ca872906360a0418281bd06390c6e67f8d0921be13bc68041b7a41a13bc666415983ee01bc936917d032a017490f92c902b2322c6398c3d0506030a0acc31b243e01bc9368159036e2ccc62e81b51982343c1fb85c11a0131768bc92ce82b305648bc831b2592487c0fb806f24da45f40ca805d036e317406192e9259d31768bc831b042607dc037926d22fa065436087b70daa) (ReplayFast.packedGroup 6 0x4a540d1808700ba030c35f87b50d6a0c1c34f8cd50bfe340c8f481f68acb092c60d430782be4a5434d8691113e0c7441a806f25f60c1c2b4806f25f64b9a276c5e125fd0c1e03792fb010e068c14184ed02ba0c1c2b285699a0644f4679456580ba030c35f87b50dba437c03792f3195615a42b286230cd219cc2f085f7213218e45ef8bd9227a199218ec1a3010e0c1418e807113a90c761408069045a437c049929500de017433c867501861b0c36287a50f2a1d0c3949117256e0c7497a92052272428c22d8271081a035c51f8483051e335c58f83ab19b148169028cdea5eb2cf486f929500ba17842ff92fd19b14ade94a828100ba030c36287950e52339c18e9205852627528f4c24b08b6306e60d9304a22f4a5402e80c30d8a1e543948321063a0afc19680690cf219d415180f1222e09cc14e4cab80ba030c36187a50e864c0244fc0e30d36057c44f883505061a4486f8093252a068c043805d01861afc36187b50f4a1ad43759317240a47a497a91392146116c206841108260d24655856d256d47a694a8087034620d4141805d01861b0c3d2874323d215b498051e99952329e8f48ca6a40b33fc656920519b14c5e0af9295010e068c34d889f106a0a0c02e80c30d861e9437586230d22437c315859900de4bec98f9317010e068c141805d0186057498d931ca64333fc193833719d54c7e97a8d1aa6371afc3da86dd00de4c6c979c51d25e54c76037921199524844193531b8d861e943a1856d25fd4c6615f832aa5f7024c96552f5850601bc02e8cb11a0607442b6832b057e081a979ccff064e0cb40e4489f82be188c34890df0c56166434d81a3010e0c1498b889ea5df0d540788442913f227c06d80e70425227e65c82810c46437c3158599252a017406186c50f2a1ca444f52cb88b603e4945d2f50821227e59d832103fe275234dc69121be01bc311862d113e1a6c9368cc11a1f0cac17284d68d371a6c0af889f106a1a4403781591a1e179c13e8287064e3294908c337194d343e04982450066103c209841108b6075c12082470c46437c3158599252a068c043805d01861afc3da86b5260a4bbc2169210906b15bc687469b913e1a440af92950346021c02e8cd11946330414381590d361b34037832b057e20d462991ed197d1ce63da873906d9484633b8675088602b498c92f2a2af017465c8d2319ce345c10d803d075601d244fc6910126057c94a81a3010e01740ac889f00d249b40db88690186455c851845b19864b2c2085157a4da21a40498cc92422032c8ab51a5a4da21a48d2831ca42349b46649295010e068c02e886901861b143ca87290d861e943a18cd125fe157490885ff197548460348211057e4a2a0acc09300de036407280db01ce0564122802501ae116c66f92771845227e0af83150bce188c34890df0c56166404992950346021c02e80c30d7e1ed435a889f24220904122803303ae1044207845b25f64c660ae9317967a178459d53058072028297dc413048e017406186bf0f6a1ad4311862b0b32028c97780ad25e7263c2f0898ca5df308c6098c1d18220ec42b68217236148460af9295010e068c18a85e700ba030c36187a50e861afc3da86b50c461a4486f862b0b32024c0db8ca30ada2cec0ae92ff1992056422d80391836027a44fc093010e01bc6688241048a091c01981d7081e328420990b10076028461345bf89de32bc1828b3d0b7e16ec5f084ed034619a436287950e52484419041d381861b0c3d286eb0e4e08140e982c70bf24262348d2f302be13bc69784ed252a068c043806f00ba4bbc6638283262e227c680832b01c6030c36086c30d8a1edc3d287950df21bac394869125f5227e66383051146227c06b80f926094c5e979931588ba4c4e311862d09994c4606582a2a61f34bc3158623261d4bbe0af84ef1a5e4a540d1808726224bbc953531181ca036c66d9277183d481610d9204a61f1664986d1d516754bce2778d2501ce057c69784ed252a068c043806f00ba4bcc9538cc70506030c36086c30d8a1edc3d287950df21bac39492fb26163404348832aa6170c1498353098bfe336a983cd2525cf19dc339852d25cd4bee141806f195e4bec680832b064e0afc97b52fb995e07441418be10346021c3348305046a08ec19085d10b7e4842953c05d012245b41228caf004a00cc0e581d7050e326c061821700761afc39387b50aba4a9c8ea52f389de3494073815f1a5e4a540d1808700de0174065846f070e4bbc663828301861b0c36287a50f2a1bac39492f306360cac19382bf25ee32bc16c8ceca5ef017488e821b19da0cdc66d52f389de34bc1418d2503460c1418e832d0bfe0a8c66d52ef81a6033c0af84ef1a5e4a540d1808700de01748b68245195e00bc0e581d7050e326c06182170d861e943758201057e05041959269058a34020afd2f1233a057c2f84163888e01741a78162a3e701740b1c3b10719057e0b18d291a66033c2358d1f069e0ec49778d0902be33348f992e9a5e646128fed11d25ae1a828f9c06f06560ec40b18d29069e111c02e91f325d133de19b8cf6a3e734a422380e7010e01743a187a50d86030c13f8cb50d230b948f9415f80de0cac15f8d3301ce021c02e916d048a32d40e581d7193e085c01d80750d5a1ed4348801502be056c8fe52ef82c6)) (q (ReplayFast.packedGroup 6 0x34549868b2702b649dc65182871836482c351415b832e056a593c6770cea025420b843f164d34561098445010e01bc0b0815d25e634540ad927719820c9c19b8cbe82b7084c0ac846d106a11942228c1502b6304a979c21302b211b441a8465088a331c657815b850e056a68ac039069e105c04f86b90f4a1d0c68a421381c6084a973c2c5256f170456950b188be11a468d4be380d2035a215cd251a72170421545bb984649dc664456999a249dc613442b870e18ac31185691961084e5f183050b764adc109842a9a2f17c4890442b82b211942f8842a92871abc3db873b06d910ae23290df07de055c33c86772242113421580952512063c4a74213a56e05642dd8be3060a0a0422b8449042611942f8421381260564232841106aa01bc28a840d010e055c33c86771a2e42c41098d39075612040c78942a56f056403785bb08ca145428b809308220d541a4840d0826437c5f182810342021c02e80c30d7e1b0c3da87a50d6a1d8c3a192b71a2200f485d8cd9258e10ac12580a0a58f0ef423d50bb812610441aa8027081a19d497d80d701e242ea95bc05d0716344e1da83ab1a2516ee0ac85bb258e4b9c0ac85bb258e111422992b6a5d30cbc58952c7889e055469345bb97c605642dd92c725664b9e68c84cb24254b1e2dd8159234a4ade2f89291829248328e7d1cf18c5483669184cb18d5074e0d0808703a54696234846d1a4516ee5f18281010e068402e80c30d861e943a186c10f6e0c140ac85090cd246949598be109e60d441c544f3876a349a1a8c6f9010e004c1a8823b0b7613ca902c0cb053d46960ac91a5244e34ba8d2cbe30502021c0d0805d01861b0c3d287430d821edc37c86d502b24b0c68a917f80ba42641c58393076a15742fa8d40a133117c2368d389a2b017484c4be3834205640438be30126119420880331a2a09141f7920d08ae4bc46684d1588ca024c2088033048a1194049841106920fbc02e920d234a1d0c3d286c301864bc44344be382b2489c5f191b7099645fa5f1cbe3051206840ac808700ba030c36187a50e8634549368cc723d2480666284cb240d47a6936834f234b01741c583b5199542661d8838a9a2b2f8c14481a102b217e40ad8d1502b206840439099222f32b4265814918a14266144805d0186024403786770ce6090412282470396075c84c84690a2a460c29850998d7e1ed43718cd91932086c9484d158512021c0d0805d01861b0c3d286eb0e860e1c1fa8caf23aa336c10d820300260e4a1fac08700ba030c36187a50e860d3c18383f5071533de04886bf0f6a1ab402e824503ae323401d822100ea0fd61da8cb2860f0d3c02e80c30d861e943a183f482b70244043805d01860564037926b24ee09041228247004a072c0ad8cab060e3462655c6770ce611a428a80d7182303e429843078d821edc34a86bf0f6a1ad4043805d1932307401d830682b7021c02e80c30d821edc34a86bf0f6a1ad4608803b187a32bc609834f02b530f602e856d042e1c9a608c6c10f6e1a5435f87b50d6a021c02e8c9b18220d3c01c815b82b602722fcc289010e068402e80c30d861e943a18cc71946306c66284cb0bf1306e02e919e97c705649138d2f17c646dc265914a97c73344048916d19720c542f381a1010e017406186c30f4a1d0c4ea8d230996074c63549d5869e27545efc3b51a81275602e838a913f1b0c3d286eb19a202448b68cb9062a179c037805d2526085c0e682450402009401782bf058a0504635469b8d363464223919d1a351a6e2278449233a3492348c27b050a32922fcc1d318a5159e02e8cad198a336404882450436072c10141f7a33a48020e9c0ff02bf0b148c6415982be07dc0e990df1a3e05642fc82c71a124ba4181cd430ace0a0c22b808700ba0744181856d0d361c9a163c5f9010e068418282c68bf3036c0738c3c858f350c14190df1a3e115c049805d01861afc3da86b5058e338c2ff8d332272116c2b28c24858f437c3488d431a3e115c141805d01861b0c3d28743058e01a436287950e5201bc97d8d330bf247cc2ae8211057e0c822fcc0930692104406591a4858f350c68f845700ba32d42b6839082b3057c0fb8d4303a6437c68f84570126021c666916d196a0a1c2b68159058e34240d085f882b305640e945f9812645b465a869121be347c2fc91b10d37086c6714691a1be347c1d583b11a2a428c69945f9a1be347c049806f18ba4bec1d88d3283a7038c0e945f78abe2ce22b5ccb51a8618ac3118d1f0ad3166418ec56d1671074e0af81f71a8634a422981d31a120b1c66685c1063a159e65a92c70d3d0c760fb830319c6086c50c430380de33dc19342c7810e01bc02e809122da32d4122832b050e072c0eb82bf193e085c10086ef0efe1b1c160c1970185074e0af81f71a86074c93692b31999074e0af81f71a86114c04381a100ba0a2406186c10f6e1be465a81d3199a170418281d10475074e0fb8cb502be350c22980870342017414480c30d8a1e5439484f117c619a418e8ce3043617e40e98321167a0b1c16085bd2131074e2fc808703420a2418181d30ad6159c84c43f58ada0e4a18ec0910d821edc34a86bf0f6a1ad40fb808700ba49dc1208245184a091c0e58039060f4c1404e83f502b7056c00a41f781c61a6c0af8691113e0c7441a82830126) (q (ReplayFast.packedGroup 6 0x1498045f9810e068402e80c30d821edc3a886f90daa1afc3da86ad08da11a423281590bf23464952924907fd17e604381a100ba030c36187a50e861b043db86d502b217e41828b1ba5f205aa2fcc0870342017406186c30f4a1d0c44f85f90ada49ac8d88163042e326a0fbc159010e01740fb8b1b254e332c6848ca919fe068c03590df1a0217c42f3883501861afc36087b50f6e1ab43a893090692004c67e83a31a754a9e225844722ed332e58d81f702b217c42f39317010e068402e8ccb018534ee1d0855d00e61c9a665c159261a4b7c86f86c50f2a1df436087b70ea206840ac8087113e34ec285851919964a9c23b83fea62f18ac3118d230b3247345e252b180ba030c35f87b50d5a01d40018726963707dc0ac808700ba033c2228b1b1a1233fc0d190df08d634042f3883501861afc36087b50f6e1ad43a89309000a4c5c9588cc0a62f49dc1208c19048e105c0505309880a0ffc660841724ee306267ed0df1a020174002834d00ea33f410f82171a1a153c64b4d3b9a5233341ff9277082e309258dc1f700ba05649848445010e06842f380c319321b143ca877d16360f140d084450a1e34ea62ec50f19692c6e98690df0d8a1e543be86c10f6e1d440ac8c5d113e0c141cb8b1a98bb068422280cf02b2021c2878c5d1a521014666530d8d821edc36a81a102b2021c008816708e219dc339852d037e2f0264cc159195a2cd41828cc524d6326410b8a08a613068422280cf010e119c2358d19195a0a1406186bf0d821ed43db86b50daa1be43a892a507fe00149619301998a49dc1208c1d048e0282952c2850196033c0438413082a105c6888c1d24ee014c66292a5016549260d0808700ba00149618075198a085c9358c9883ef021c02e8449076207dc2f885e7260234240d19248a60307dc2f885e707621124043805d0342492606186c30f4a1d0c3a44d07994649dc6094749870e0e2c1c88349069e4bcc8ea8d2e83ef0ec4224808700ba07dc6848ca903461d2441a85e70ada49223a4c44902b2021c02e84671a020d3c3a48c49a5ae058a3a4c7410e861edc3d287510d860ffc061841704fe1af660c9277198107de224838708e2021c02e81a103ee179c23780c30d861e943a186c10f6e1b5435f87b50ec6068406783b108920564043805d07160d24008840f1892059a0fbc4670342033c1d88449010e017410980c305020a140fb8ca3069e49dc120838b1826091c3a484170d7a4c12109c05d0d821b0c3db87a50daa1d0c1c5815b834205640438011069e05ac18281f682b3038c0ad815900da084c68392b589962a3a683c6230c5a134c8f68cea99db055468e44078be220d2109c15b02b2084c160ccff09964ad20adc15b0426101c16085f10d3e30460aa8d068583101c0ad8213010e0174608883508ae32cc60d82c0967715b459d4c1182b617c2203c38702b201bc0ad85150426021c02e86230c5a101c85d85f1106a46dc97a8283032e030c6088ced1a014bf6172832a98230d3c034806f00ba19dc33986c30f4a1d0c1c9855d041a00ac6088be2a5eb49b4311862d198233b619582e509a5101e0ad8213010e01bc02e85f1106a115c2038ced19660b063a187a50d860b02659c457070e01746598349069e4bcc8ea84f307214bce049841099db0a0c14385e7064e328c6588337012203e488f80d69967115c02e838b07260ed42b68cb2880f084c0ad85f1106a115c0ac806f0a2a145c043805d07624bcc2038ced25ea0a0c1604ced80ba056c0ac806f0a2a145c10983870be220d41d892f3080e115c311862b0b32021c6768b3aa5eb0e1c8ea856d0126104465180330489101e22b83870d7e1b0c3da87a50ec61d0c23d838b0722104c1a4840723a94bce1d8821302b617c441a845702b201bc28a8517010e01741a7838b0e7e1d0c3da87a50ec61b0c23d83f9167a33b60b080c3050e4c720adc21302b211a4236883502b642c467692118bfe3362676c06f04260564234932102b7084c0ac846d106a11a422f862b0c46056c6818ced19be1a7c65885990ada086c50a4ced80de084c0ac845f02b6340c193833719e5056e109815908da20d4676815b0d3e454e2ff8cd482b70564236845f19da084c41a815b05060ec42328469088a021c02e91a70b82454c06181611679469e02e8cdb195e475410d91a6a2a71b0c3d287431a2b0ec402e921099db084c0ac84651a2a454c680913d19d9454e9798d1504260564236883502b60a0c1d884450196034c043805d069e170497a820d039608ec8a986faa5eb15740b18741053e1edc12386f904714bce68a815908ca084c03792f31a020cac1729212a5e71114043821302b211b441a815b050601740b092c981861b0c3d28743076248461a7838a9a2b084c0ac815b08ca01bc68a92111a020c9c19b8ceca4230564236862308d218ac2cc8213106a01bc2e08b390ada484268ac21302b211b441a815b05061194222808700de01740b080c30d861e943a186eb263a07442b68163040e4c64680415b82b211b4109815b1a2a49b434f8cc09a2b0564236815b042620d42328469088a18ac311859907ea058459d856d0bfe32921facc1b07ea4c2260dc27d050e3292593d1b31975056e109815b24da4b24660415b84260564236883508ca11a422f8445010e017431586230b32) (ReplayFast.packedGroup 6 0xec3584213876207dc043805d0d22084a3a9c46703ee021c02e815ba51a056c06144f388ce0c0e0fb808700ba32ec660827b0427084c06141f782b201bc0fb806924da0c0c2228753119e456c2f8929518b220d422984f3113d316694a815900de420c18288d1112232aa467c753088a0e1c2278455113e4bec2f891b6913f34cc69290bb0a291d4e2228449089a111c95391210a2a323c85d8d188607065c3a981f724da01a40ac815700de19e433b8303113e0cac1728c990be215bc9038c5901f24bec06b808d119e063c2e087eb02f6307a64ccc5908ba483a62cc14918c5227e181875303ee49b4034815900de0fc42f88c5925be227a62ccd03106a03e497d8c98913f3324279c0f9113d0fc61f892df1a06117467f43f199921174662430383ee021c037838707e20c5419582bf060617c42b78d1101fe4bd4141918c86070fc40fb806f06560b943a9926d02b2021c02e84f30ade4b44181845f08ca3324692828318b130a661480c29a230fc40fb806f06560b943a9926d02b2021c02e8c6318a64bec1418c6118b3030c6598c29a3621b02279c3870c4618b461443f18ea607dc9368159010e01bc02e8c590be24a8c06186c10d861edc3d287510e86344489e83f1058e145485d90b109e60d3c659917ea27b021c02e81f724da31642f892a30dc531663a981f724da021c02e8c591a3a4a8c061913d1a06117c684513d8d821edc3a887531a3a07dc9368159010e45e4163845f08ca42646598d249a3b11b42308d3298b31d4c0fb926d02b231649518d1c9a233304681883525f632cc6804c5988c2340c96f8cc88ea7065c3a981f700de31623a9c75303ee01a40ac806f227a34442f89193106a342467f90df19562f7c6805193a4da01a40ac806f2106145494890bb24020c1459988910b8232ac68c50839a3e33346a190df060a420c694513d8ea607dc9368159010e01bc02e83b11a2217c495180c30d821edc3a883f1198220d46848cb30a2a42ec68043f18d861e943a186c10f6e1d4436a81f724da0564043806f00ba0b1c28a90bb071642c400883f0858f05640438d43199a0b1c6598d289a2307dc936808700ba344495180c30d8a1e543be8159251d34463a985f0917f105c45f475383ee01bc3a98c59865644f41728c5899d711ac6754cb3869e1012181c303199930a623684d68ea71d4c61481a119ea11a467f4c298ea607dc9368cb302b234446608cff106a437c6144d1183ee49b465992a3010e017406186c50f2a1df43a981590a1e4b7c666846919891d4e65981f702b2021c02e83b1232606840cf8cf5106a316c2328d01069e4c243a987a50e8634428c9c1f724da32cc9518159010e01740618d1d0d821edc3a891931a1220d42328d01069e4c228c9c1f724da32cc951808700ba030c36287950e521b0c3d287430d821edc37c86d51a3a032c034815922f20c140b58011001e47cc11a855d048e4b828bcd26d199a1194858c6c30f4a1d0c93691e9198d34466888ce89a3b021c02e86e381861b143ca877d0dc5344603482df042215741c84cb383ee49b40ac846d08d633d46598cfb99fe4b7c6624cf58342068c6844ced88e219dc339851d0a5a2f02659c46708da11c40fb926d02b2021c02e86770ce614b40ad80c31782147468482811999056e96b86c30f4a1d0c36087b70daa058c8f9815b1a0107de03781f7064e0cdc67a4749a326030a160c27f223907de0fb82c11a0603e40ac806f0e9217c441a896119fe01ac86f8c999a02035c5efc0912556233a4b0c83525f232a23a4c1f70582340c65481590c56188c22e846119fe16642ddd24910690b060fb81590c5e188c16084450b7617c43a488d121be132c17991792522478c162929a91a31114037851502b2055c33c8677236e346c049840d2272428c240818f1a224a2468e83bf12c11d26037838708ae46dc97d8d388b77486494a8d4308ae114c67d931685830b040fb85bb0342021c02e85f10bce030c36187a50e861d24659806d256a33b23a4c05d25222f7c3a445bb82b218ac311845f08d211b484c90b1254a32c2160c1f702b201bc16085bb196203e4468889f91aa035a2ddc1a1010e01740fb82c10be2179c06186c50f2a1df40ac85bb25be01ac037889f1a66333407c8d14913f0684371c1590a1d17e60bd92d48b77056431586230b324c5c924815925be227a160c1a103ee0564043805d019e0b042f380c30d7e1ed435a86e30bf2326422e8cb1166a0c1466485bb24d609141208039193a007401781cb048e085c0f6809d023605dc0938c428bf30684043805d01861b143ca877d02b218ac31183870b3231740ac85f9249315b45e245f9a62a34e2160c1a103ee021c02e846708c211ac6928cb11a360d3c14280c30d861e943a192d7072507de68b85f9195207dc0ac92490be220d416092f98c56188c1c392a58ada16645e2524982b2021c234846d08ca33fc41a8d010ada0d3c0b193090e8246c63db87508bf317e468bc445089211342238d168bf307dc238806f0cee19cc2fc8d3b8a62145268ac09101ad33f6049840c999701741d887488bf306840fb808700ba11a423684650bce030c36187a50e8617e46568d15195d17e604381a100ba030c36087b70ea21be435f87b50d6a119423480cf02b217e41d891a51a324a9420183ff0b82))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8e9368cc908c217d4647855d0afa33149408cce8b77479465c43f582b24b7a163c2c7032e021c02e83f50bce030c36287950efa05642dd911718b916ee10981590acf086c50442c7832e021c02e83f50bce030c36187a50dd6084c1638567060a32a441a821b0ada468a2b3c15916690b1e31183f50c560e1c2cc8159058e16ec65442c787ea065c043805d0bce030c10982c719ee328a163c15903ee056c1fa86e30c4618ac1c3859900de0b1c8c1924919a10b1e0ac815b07ea1b8c311862b070e16640cb808700ba179c06186c10f6e1d4410980cf08be116c16382450ace0902163ccd1058e15b495746e38c4618ac1c385991962492469c43f5832e1b8c1fa81f7251a084c0ac808700ba030c36087b70daa1be44ea8ca9060a22440b58169001e05dc11a82470496092460991cb1919275636187a50dd6118402e821b247d0fd6109815b02b232c41fa8d028dc74674109815b1962332468182850122091412081a10acf072c1238c988427056c0fb815900de337c109856719ce1a7c65286e319b2463c22e918319761704502821f19ca0f540398b808dc71a7c6528ce70cf218ac3118675070e15b42cc8bc31662280c10b8c93045a17041178cdb14d244e4138456784260c540ad81f719be177c2308406842707dc043805d19aa06842b38ce70512030c36287950efa084c66c8cd503420564371850f19c5084e0fb8cd50342159c0ac8c1b24da084a2b3c15b03ee467466f42139976084c1da8ce082b7345c0ad44f3860a0b1456743f5843613ca0adc1f707ea159c34f912d0bfe056a3a9c21b194d056e0ad81f707ea159c34f912d2422272c043815700ba32943a980c3034645d42658ce28ea701bc02e86c10d861edc3d287510dd61d4c65d8091048a0cac64981cb057e085c1004753a1be336c0ac80870b8210142018a05069a087c23a8cd719ca0f445c045678ace17fc1fa8b1b24da4a8c043805d02b2056c2b389d50342030c36087b70ea21be436a86bf0f6a1ab40ab87529637159c1fa815b189231640d0819f163633d262cc3f50ace27542b385ff18b202441fa85e7010e017406186bf0f6a1ab40ad8567224232e410d8ccb00ea0f146a04ccb810e017406186c10f6e1d4436a8159006e0014000800300720ffc0b38c99184e104c0bb8247016d31661fa85e718b2159a64cc08700ba030c36187a50dd6056410d8705253e080262cc08700ba030c36087b70ea21be436a86bf0f6a1ab41fa815b02b2055c2ff8753a242334493f92c30ea611d41ff4c498bfe348a2b3c1f707ea056c66a8cd919ce1b8c2b38ce28dc7132c96045678342021c02e82890dc50fd60ad806f0ace0cac1fa85f105b233aa1fac1f707ea17c4037832b057e021c02e846d08d632b468f821b04f2068c90180c323f633122b3c15b02b2159c93685f108d633ea58dc4cb18b5159e0ad8b1b0be207dc043805d08da11ac67a8cad19fe0a1410d80c30d861e9437592d7195a01748d18566963707dc1faccd9060711ac2f8415b83ee05643158623070e2c6c0ad869f225a16642ff92491949056e0fb8b1b02b2056c93683f518922c6c0ad926d02b207dc181415b83ee2c6c0ad808700ba179c62c80c30342454c41a4c598d861e943a18cca98370e1c311862b0b3232949248ce69637056c2f84213810e01740fb928d01861b0c3d287430d821edc36a822d02b249bc58d415b83ee0564109926d02b61a7c1fa8c1b189306844ea4c1b82b207dc109926d02b61a7c181c3f525460ec4043805d01861afc36087b50f6e1ab436a86f906061d4c18289d58bfe20d23a9c159010e01740b58001001e01d4146823487eb49bc59a4303997617fc668415b842601bc236815b19ea4bf48c2415b88da084c1c3806f0c4618b4687846703ee021c02e815b08ce084c93683b10605084e1d8838708e207dc0ac862b0c46084c2cc89cb07ea06840d188350bfe33546528ce30ea615b42328bc30b82469a3a9c05d194a324c3a9856d042e1a821fac1f70426272c043806f00ba030c1fa86c30f4a1bac4ea832b225a0afc8ff8ca693ab07dc10989cb07ea0ec411681f7139605644ea8c1b25be32a260dc08700ba030c36087b70daa1afc3da86ad02b2055c10d92b100ea15b4000883524fe05aa4ead2df19a9272e2f38c1b22590fd633a867903ee033c2388213164e090412281d704ea00cc043805d01861afc36187b50f4a1ab43a189cb18920fd44ea8d2e98930e1c207842d0bfe455a593cb2719a1272e6528c9319ce073461e4213876207dc037805d08da084c05e81a319ea32d467183270656086c19682bf0d6247f466646b1819e091412081cb048e45a2109c1f70d6208b4109889fa45609fc65242138d6201bc109832b057e0c9c233808700ba030c36187a50dd6227c97b8cae913f021c02e92c88d63084c23380cf076207dc043805d0d6209140eb889f139609e46578c8d0076088403a86ad0f6a1cfc62449cb83ee01746528cdb19260d3c01d8217119f01d435687b50e7e0e2a44fc0cf076201bc193832d0d620904123846700ba030c36187a50e861bac3a985ed0e0a157410d8163195d1d4e037832b057e033c6528c93042e465a358ccbb194609e410d92d7256113ce18289ca8427119c06783b103ee021c02e875309e609140eb82131952335464b82790436) (ReplayFast.packedGroup 6 0x4423681f708c2038c235844500ba31d46408c8318fe09ec04592c882b30044037815918f6494c0478a6882b3056c03786770cea05642dd926d09da15940af84710126103420892ef17c516ee0ac801100de16ec39c809321be104463f803102e91ce62dd815b0bce056403784ed0e711d4e047806f02ea040c895873f17be084e047806f02ea040c895801123921704109473f811e01bc0ba81032256306a39cc011239201bc02e8c7f191631bc640815f00d6022c229809124d649dc6558c6d181e07dc0e6821701b6178439345bb82b60564008806f00ba16ec1f78093081a1044209803106920d545f28c7d1916474401e83ab08ae0e4c39c873e8b770e1c0ad85e70c4618b42dd912b09a516ee1c391b7002201746458c6f1902057c2b6834f24d60e4c6368747039a085c3bf86ef040513b633c86770ea5057e00892da82b3056c008815909da07dc0af926d10d2034c0ad926d0aca44ac067806f02ea00bc07d844504160afc2dd92fb01c6318c6648089231916ee00891c9240e452c2e092128acb00448e4806f1906322c97d916a82bf00440ac84ed019e056c037815f0aca44ac0ba802f020609142dd90df25f6346a2b2cc8308ba31fa276c0cf00224724037845f213211946418d2502ea170401782451991057e311838702b20044037862d09da4bec0af44ed802207dc0ad85e7019e01bc276912b02ea00bc08182450b7513b622280cf002247246458c6f190245ac045926b24ee09146368c0f0396036c61e415981a6033c0ad801100de05642b281f7178649b443484ed225605d40178103041a2344936801108e2472423785811862306c2e085fb1a5530c666885fb199d2f0e00881590aca07dc0ad85e71785159606980cf0022472403791a5195611942b285c11a312f0e067806f09da44ac0ba802f020609142dd88d1a1be234462f45bb802247241098c1b0b822f7a276c0e7088a033c00891c900ba31fc64590df22d6320493592770482022c6368c0f048e030c01d8417237e02820acc0d3019e056c00891c900de13b48958175005e040c12288690b7608342ae8bc308ca30c40ac4bc382b62f0c27645bb819e01bc0ba802f048a040c895801123922f0c23285bb186306946358c611847170462945bb90d200448e481590d2616ec2b68c1b98d630460a28c4a82b3039c222815917bf31840a28c40978744ac967469399a215b465144ed81ce111400891c900ba322c144869324da45f48b5846503ee030c36187a50e8613b2349c01119160a241d880e7088a4724637856d0d2645ac2328b808d27004402e926b24ee31b460782170d252e060088c8b18de15b41c386230c56166414480e7088a01740fb88e501861b0c3d2874325fd056e0ad8c109637494c63d808f00de29a60ba8103028a30ea0adc15b0be1280e33b8675011e02340498c0f087e22fc640415ba33a0044311862d08da11ac501815b02bf057c6414a03802211ac067806f13ab31fc895817518be040c468c145187d056e008846d08d6119c311862d02b632040afd12b09ad056e0af926d002211b40fb844501a6033c071806f02b644ac0ba802f020608342ae81590502084e3718c5282b7057c936801108da07dc22280e318e60a040ad415f802211b40fb8467088a033c071806f11a232bc1098c81050a02240af48d1802211b40fb8445019e01bc4688175005e09144ea828113af0a1465149d5869e022c1d880e300ba4552468c01108da07dc22280e318de0a140ad4753811e453c0ba802302061d4c06b415fa25605d463080fb02bd1d4e07881928dc705146184567a2b21ab22b2c01100de31fc8cc8cc4842700440378c812332331a0fbc1a50352319c8958c8682b74b5c0acc05d01161a8c0b14071995220d431586230b3233fc2b68bc2802305640088071141100460ac81f70022056c109856f0d3e0b1c2b391e282b705642b292df02b51b1e1978b0e82b70044109929502b648e441a8d0921be115c46846b1a5422d922b2c01102b607dc0ac86790ce6084c94a82c7080a115c229917711a20d0c86f92bd1a01101633c8673106a3344048916d19720d0c10d832f13ad0b1e8c88ce684274864008c1f702b2084c00882c70d3e1d4c50443f580ba086c35842c78022056c037832b04260b1c13b83f5233a0afc0438cb105ca318c07f819f23190fd610982c704ee01bc008832b057e056c043805d04364474377877f0d8e030c0d18d1d0be10b1e109815b00224674037832b057e0c9c196805d199202448b6913b048a32c412381cb043609e48b440118426056c0fb8159010e01740cb82c724da448c06186c10f6e1b5437c87510dc627541fa92df1a0620d467f90df1a022f7c2e0840508060044009841302ce08dc0bb82470496306407980b487eb2754371815b032e021c02e821303ee0b1c936912301861b043db87510d7e1ed435a815907ea340c41a8cb31a02024c89c845b0aca30621fac3f513ab0b1c9368cbf058e49b46608197042607dc89181590cf219cc4ea92a106862d924ead26d010e0afc16f91f68dc7056c0cb808700ba084c0fb82c724da448c06186c10f6e1be436a86e313aa340c23085f5191e15742be8cff250234324eac15b02b2021c182889102d605a400780fd02ee08d4123824b049246746218c23193a17c402a80cb015d)) (q (ReplayFast.packedGroup 6 0x35141d9856316622ce458e83f909022c821fac305258a350c1a8c4ef25bd058e96c84d4800302ec10982c9088a032c03380b922fa18ac311866907e21424265845f235216640008d0117c232bc68c81631a5e0c142b680c316621b0436187b70f4a0d443a1838d074601fa000c623042618ac8be80bb05920fc426585992352117c2848445019602e40008ca919fe057c41a834f0ada030c2e086c300e22ce43d2815d0e86262c1c683a3237500068d48445019604cc18283f500022ccc2e080eb01861b043db86d50df24b4c0b443f58856473a000c30523524acc22280cb00ce32e40e880eb01861b043db86d50df208d411d824707f2449c0b2800101fa47046258c27009e451a1f8c3f5070e11741f88d01261634a21f8c6730cee14b41f88d092566350a1f8c4ef07e24b7c41a851d0b822efa1fac3f51a020c1498743f587ea34246a183050b8215aa1fac4ef25be01c42e08834860f0f84887807a85930044315862317e22fe45ff8c09060a170459990ab0996166418e8bfc842717c4235846d2625058e0758d2482bf03ac6814159802203ac60040bf8c56188c66285990d264aba05dccc7017633442298ca300c200445f980f518e6019c05c917d017e030c06e91331829038e02380f500ce01ea05fccd108a6328c03086c30f4a1d0c05f84cb198a0d3c3498392817f33442298ccd09de4b8a040c04d010102ee03385f1198e46746648447194601840088bf3017245f4236846b0176030c0708c15017b011c8a340bb998e33141a78c73199a13bc223801117e645f436087b70ea20ffc20a8417198630540269146817302e4140827f195102e64eb8cc080df13bc947401180de0564071801106560b9405c80bb242e058c23284ec817702e4008821302b102e60ac801100de0cac16c83270cf219cc1a380b902b20044037832b05ca49b4276840702c611b42b740b982b20044037832b05ca49b40719187244e057a008c06f0176024c0088175006210442328162802302ec04982c901c602e405e8159002201bc6378c75017e31cc193832b048a0cb415f803307ea104205fc2c9002231d4637821b0176437c63f83ef01c602fc05c80bd02b2472402e862b0c464bc42b7859923a244144cf91a322c61a8489c83b1190502ee03780bb011e05d40178245017644ac0ac83070ade101e07180112392482c2e0921a860f489c0b1d12b01c605240ce8c6681770b2407180b9017a0564008806f00ba31bc63a821b0176024489d8245048e0c9c19581cb229902ee10d80111902038c0ac806f02be31cc19582bf01761bbc2f885ed0efe1184235855d0e8e320c0b18c7e84274bc434f40e3a30201bc0ac80e3080e460418382c921be0564008805d0c56188c6378c7f18ea086c13c82130ade166422b856d0ff62044901430782b20c1c206912502b201bc19582d9186e0564037832b05b20044928440d82b20c1c037840786560b640088c78860f038c1834405a4ca48d419b82ee860f0564037862f0c460c1c193832b080a023c895817505de00bc19b8245113e481a202c15900de0c9c0088c6f04f2490c63a4307a3020b240ac8315002231d46408c6f060e11142298406860f086c0088c8101160564037805d0186480c3618c730f4a1bac8e9832a85930564008806f0c5e188c193832b066e493c17741598022056458d415b888a113c6478cfe82b305640ad830724da09ec978819b21be024c008806f0c4618b4164840d18fd0b2686f809300de188c3168565080a004402e82c88acb004402e912b059331d48be8c8b01ca115c06186c30f4a1d0c2b282c925e515960088c8b18ea116c8c4430782b6437c0ac801100ba0c1c05c80bf03ee1194979910106920d548958c7d18ea31fc6378d13007a086c467430782b6437c049801100de27540ac815b21be024c03786230c5a0c1c206d12b080b05d4018841108ca135a183c69104260fbc008805d191631d463791d108ae039410d830725e60d5463e83ab25621a840058202860f004422d84651702320a109d0df002201bc02e846725d64bcc018835517ca31f463a8c7f18de31cc01e83ab01ca086c03a86ad0f6a1b9c91f415b82b6084c936815f011e01bc0ba810322562f7c0ad821324da057c047806f02ea040c8958011239249b43714213833605640ad83070bce1d24047806f02ea040c8958bdf02b6179c0ac83070e9244ac317862305e600448e48213045a1034163845307f61012206d237011e01bc0ba810301c644ac60d8565081a022c02e80c30d861e9437586bf0f6a1ad412380112392086c38285e125421c9c10283f90006073416280a1189e0984606421384261cfa3a4c011191631d46408c7f18de022c2298749034a07dc2658c4c8e93086c07280112392017406186bf0d861b143da87a50f2a1ab4375877d0ea6313416285e10e911d4e10d80e500221d4c080879318551d4e008806f0996321c035805d02820afc100850d190a000c2738074860f056c183926d0ea6057a371c8690dc617046084869984631aa39cccdb19761704673430782b2056c2f383070c4644ac1c38d36860f0e1c8db801119163204637819b0116004463a80e5060d16ee16281368acb31540a28c32881b31440a28c2e82b7056c2f8427ba51a448c65d415b82b211b40ad912b0c4618b423584d682b7) (q (ReplayFast.packedGroup 6 0x487c00043f19992328c629844701d6074a071c6790cee19d421f818f07e20c1404b840d058a32c40718c12881b318c0718c0c87e333246518c1518a6105c0bd82c5126906de33986770a5a33240db8ccd063b14745e04307984a34cc071c17b082e251205fc6730cee14b400890ab180a300428e8b2e812f2b4c56783f9159901c6043800101aa46a42f891b7012e3404654883519fe491c1a7856d017e316c07f80710b82330435e926b192e01041f840718c4632a406a85f1106a33fc2b6801117f218ac2cc86790cee01c459c815d13162a240c640bf995203542f8883519fe15b4311862b0b3219e433b8133255213bc03885c119821af493b817b031e25f204bc001012e03542f88d2f23aa188c31585990cf219dc9878bc5060a0574663898d24ee063a04bc097000203542f885e70c4618ac2cc91b72352021c0ca80c901a2033433c86770c5e02fc179841101c608b49359277048209140c7824703960c741838cad18a2341c646834f01fe05ec02080dd002a103404e430780220b145f58c5f189e3034183856d01ba31a410c8726863b0044279831d195a2fc42af8307196d0c76279831d060e4772279cad115ea057449e431d80222ff45f3856d02f624f2071c6230c56166416480e3060e0c746568ca3196e0c142e085f68823188c3158599002219e433b8c09197231ac6918307058a35142b18ad115ea49fc0ae9277031e24f204bc623000203542f8862b0b3218bc04b8caf1a5e475420882f318c20b1458144119a4a19dc33981b30a5a34a428e8bce812f000406a85f10bce188c3158599032a18bc05f82f3012e025493b841101c60c749598d06863b0b1418e830518a5038e0718305256d0b260088bf3060a0b22208d1b7010e32e46358d39058a03fc075918c812f188c3158599236e46a433c86770cea10fc0c78097082232c4609841702f625ca208c6750cee10fc34985bf0ac9025e65c8c6b1a72309c04b82c5082e0c1456640bf800203542f880cd036610441fa8213017e333204bc0871a7215a4949841701c201048e04001812e00440008bec842713cc1224097812e084a1f8c0150d2a1edc3a0919a842700445fc800181ea000404882130489025e04380970002024412280250482091c93b926b03420fc434e869b0d411b8e2f08b048d9f03d4012801d0d570f6403d46a1802202ec5ff469d81f2117406b469b80020244122802507e2007407a80d7072e01ea05dc0111812114c5f8806101751a4e33a8677087e0b146318c0d18be105c2b68ba88acb159457a45bf8ada346c60e841715d5159658083f915c90fc604381a1012e46dc8d48001012209140128241048e49dc93585650ad613cc1f8456b81f2117c06b4565812e00040488245082213ce07a82128823188c315859900222fc46048bfd2156492204bc0010122091400885f10196025c1098bec812f00042f8846b019602441228011012e084c5fc4097810e025c8ce800101220904123824524ee49ac8d485f10d36032c10983f0881b4afc35c43f1802202ec5ff4213804a07de00e8076817700445f88c0117de2f9c1428041082e038405cd2750141000631586230002025c0b181a1033e33d46808ca9198220d462d84cb0b82166467f80710ada058459c4097812e31ec91381f6812f489c67a4001a2fa004433c86770ce619d400080bb02c6084c206806b012e2fe4680883501ea170405c831b0a2a14c41eb807b0092012c02391b911e609cc64b8c19049a246a18dc01117f20e1c035831b08220f5c03d8049008e46e4479897e817311a41f840978c5e188c1798305012e32bc63082c515a9025e317862305e602e418282c901ea025c8f382c5256631aa1fec4ef24d20b1465a4097860a21944338acf15a60fec43485c107fa03fc65c81d103a604dc36786cd0f2a1e9434e86fd0dae005411a8165006e025c1238177015e309a206c00122010c761628c5f18d621a418e42c980222fc45f592e71811084e05d81630c5e188c00082f3017200445f98cc1198e328c6298cd100ca03d4162845301c60e1c10981d305920f5c06e8c15080f011c03d42c988d21aaa109c1b715f1038e3158623198a16643498b02817718bc311800105e6004433b8675233a084c26a8c7b19022fb46378c4d1906019407a82c5017611ac06b808d01c6280a109d19d000219dc3398213017601ac1c3846b1a764674317862305e619dc33a82c901ea035c046843f080e340418d8d03117e3062203c30510ce224444c888724d20fe41628cae859318bc31182f300222fc45f58bf9215613ca109d19d0c5e188c17980110cee19d45f98cc1198e328c629806501ea0b1405d846b01ae023443c887101c710fc1fc886c8177188c3169230800302ec10981630002101c2658387059203d405c840d1a020c6c41a85c108220f5c8dd80e312fe05ec60c44119a1219dc339852d1a0614745df440d89960e1c0b1917d060a10349598caf22ee018494a92df260e16fc1eb80c301c6037460f440d89960e1c1fb92de880f188c3158599059203d403384071a0232a467f883512c215b42e08b3902ba262c8dc8076880f188c3158599060a101c6578d19167634ba203c3050c4618ac2cc80f500ce19dc33983f50a2a14c418384070b822ce48ee8cad0abe32da203c6230c56166465c8d231a82) (ReplayFast.packedGroup 6 0x315426591a0838b024433c867522be09020dbc6910342021c2778b65038e07140b4c50b018645bc3be40bf8ce619e4000834300e21a440d08087017e0c1c1fe8065036e023407780d708be11a48d483f7060a10ac0b486c10f6e1be411a81d1256632e211ac0ef008e023433b8675046a08ec12385c1016610e485986031a890fde8d98cd0836f000403886730cf20d0c05f86770cea09c40c78565081a0c1c339867900020d0c34881b708be145428b83f6836f000403886730cf20d0c05f8677031e15941838d3b03a2018418286910342021c23485bf0f6e1b040db842b8856346a2dfc305010e1be495982350496309a2b2cc15065e13ce0bd895a87fb00446048bf30b820c1497440bf8e7249bc59e407180e2024412281d70482091c00086910342021c05f8caf19b6326c0308215065e03a490e40bf800201c490f86750cf20244120824503ae09d40e5802f004a091c34881a1010e004490c80bf08da035c07784f317e902fe339867906861a440d080870cee0c7427980ef01ae1184235852d23520ff465880bf19690ff604381a10d22084c36187a50dd619cc33c83430c5e188c2b282f30d6213bc1fe8c9f042a08022b2c08703421a4410986c30f4a1bac96b8207057e0502279c01117e203a48fa8061065e1c1218ec0110cee19cc5fa8ce301de13bc06b84610a5a0c7466f4071a43e01c2206d303182501c6000807100f3331c1828cdb0cf219cc1a1832f162d01c6038846100021a440d08087002219e43398343081a2fc46518ca500ca03dc182832f01d222045898b0f07f20fec2778b0b018632d435f85150f6a145c24086dd039205e40bd8c2f1826013c03c440d8ce619e4000834300e2118434883070a2a145c1fb840d060a13cc05d85648ad3120403d45658022300c074832f16262c3c1fc83fb1616074c219848117d62fec58484cb074e2ff2279c00100e20c1c34886730cf20d0c23085150a2e0fdc208c01101762fd2206c01101762fca1fbc0610cf219dc33a8271031e0fdc2068411060a1b1c33b8675065e28e4589869707f2012c58590a508811046008930317cd10361828061010e00445fa8c1700ca03dc06e817b121e252c4a4824d07f20fec8e0803f22e50fde0d08087197630540bd80df065e07244ab89530dc20fec92543f18d8a030a183c6730cf200041a1809701760b2633c86770cea09c40c782c9060a0c1c36384ef26063092183cc1719c605ec2778948859332ec60a8ccd02f60cbc2778952812f00445f98bf521560c143634071812e328c1828001194a19e433b867306860cbc58784ef00e232d20b4c44723c1057e1d180788177011c0329146812f000404b86910cf219dc3398343017601c407780610342021c071830503a2084c36087b70daa1be411a8247237a057c0bb816902ca03fc9344213836e337c69980e9250d06de22380eb0185057e02380ef011a19dc31186750c5a46f405991bb08720f4c26640e38ce619dc2968cbb199a332405fc32f09de14745b040bb8ce619e400083430cee19d421f818f00e219dc339852d01760c1418384ef12922cbc0e18b0e817719cc33b852d197630546668cc9082e0cbc28e8b52812f00445f983050cee19cc05f807188da34ea000c001019a06540388c7b190231bc0458061050a487c0b18c8b24d649dc120824508a631b46078247003a010404b80dd0171025e0088bed0832105c63e90a5190501c60008195019a00443158623010e01c404b8bf919520184923840d0bce20d491c80bb19821af49358245192e00cc36785911a1a429c2b082191a06038439340bb812e103491c88350bce000465492471a0200445fc8071032a032406885c101760f5c203806100222fe40438c1901ba030c36087b70df201ec11b804b049a325a05dc001012e01c46548d01081a20d42e086232472179c923806100222fe4043819501aa032406880cd0cee18ac33a815f01861b043db86f9046e091c05d804701661aac21c859106a60f4c1d040bb9a06340433c86770cea306421f818f082e05ec4b8409780e2000406680110c5e18ac311840d012e2ffc6578d2f01760bcc63082c5255a331c12280330d9e164469590a70bf6349205dc09700222ffc0388001019a06cc05d83050426331a05dcd2900222ffc98384712411025e20685e700e2000406686790cee18bc3158623036e0bcc04b926b24ee09140c7803301760fdc043801117e22fac6048bef17ce01841628453008205ec06e893f23820fe449c40bb8002033404b82450482091c93b926b081a01c404381950c5619d405d86cf0aa9025e000862f0c4606dc179840d0bce01c406480d10592025c1eb84070c5e188c17982c90cf219dc0c780e3060a0fc42e0894b151223ca1f8ccb9184e31ac162817b1261038e6518c1518a60b140bd8940812f0b2406480d101c6011c35583f1060a4b1431586230b2219d433b8cb918d635141628ad1012e10e42cf83d315950fde3678591214d06de2068071070e000406480cd036606dc1fa83d72376104400e8047048a0fda208c0c901a201ea1fbc411060a4b7c27783f7184a17040bd894a882330542fc8ccc87eb004433c86772156301496f8bf324ee063c2fc8be6836f00040d9840d00e20e1c066841104260fd40db44118ce619dc29680112156301418e8c00881b)))) (q (q (ReplayFast.packedGroup 6 0x1be0ab816d2256023c0088bf117fe2fac03082850116066c162806f1812114c2e08bf3246e49ac93b824717de2f9c06e804101720fe457c406f81160184008919d1802056422380c30d861e9437592d7040e072c0e8824517e500060378c81000249b40b1824118fe0d3c2278c7b18e60a048be919d012e320c64483af00c6066c07592ec812f15f42f6406f800249b48be8069002219e433a81b7012e2fe46808cd5198201bc41a85c101c603dc0ad807b0092012c02391b904da1a5c479891a82b720d466a801117f20f8413040e3812e3404000926d22fa06dc11a806fa33a056c0cb8cd501d249b413d824119fe018c06186c50f2a1df468185f108da01bc68440978ce619e40db8343000249b404b8cdb198e0cbc18c4097800206dc33986790686025c0af80e305920c14109867501ee01a431590a500f60f842a942c981ee19cc33c834324da09ec0348cbb19a20cbc18383d7080e0b22183d26d19760cbc95c8ccd08be03a422981a122fa188c3168cc500c6030c35f87b50dba0c1c046842b09aa1452183ccbb065e0b2633c8677031e13cc60a42c3888e114c69c40e3800206dc33986790686025c936815f164e0c1410980e300d201dc33b86730192032c69d40e381c60d441828ce3065e10420afd19d02bd084e33b86750092011c8dc804d11e611044a4894b07f225120afc001048206dc33986790686025c0d0926d04f645f403485f1019e032c06a846d0592038c161831d008e084c36086c30f6e1e9436a86f90e864b0c2f6926d04820b0c034855d0afa057c1fa838d1a36180c6904097a4da00445fa8097244e0ff20dbc307000200440db8bf8860f0c1c0088bff036e000226ac1b309a50c1e0008307036e49b40088c0925662fca183d227060d0fd622784471a350c6e0088bf302b230045fe8c070502111c031834f075e46ba183c00124da45f4034801119ea0c1c5fc8d011982342407a845109de0fd441a92a30b82233418d8cff19661d443db86c1018603748998c1887eb34248ce8ced1a050c1e1fa800124da331c0088bff0cf219dc33a830700e2307c0c78273193605ec126891c87eb00040db83f4881b11442298d42860f03d48a842c38ce619dc2968063198a347c68d83050a3a224a120c46b191d06de33c807101ea49b40348675053e44cc139407180964392000c07118de0184640808b000231ec3488c7509aa19e4339834303360cbc07481b70482058c645809108a60c1c1618705048e178412181cb0e4d0c1e645918918e9090663d8c6f09aa09041fd92bc848303a40cd80610116030c36187a50e8609048ce8c82848311b430185eb191215742bd919b18fd06de000807118f619cc33c834318ea0cbc0088bed036e46740b18c8b012209042fe8c88858700445f680f7042a087463690b9191106de643801117da019464084d50cee19cc33a8c830a5a14745b083f916a602f421f407180e200046808087032e06dc91c82c319aa03a4654806104f2030c36087b70df220d40088bf900ca08d407b83e1060e01ec660801904810c1e13c801117f201940e885c1046e09241258c9722923062161c83519aa09862fe8d0c848303dc03286790cea0f8485c807b003a011c13a8242846b20d466a85ff1a0506de6549227036d0716032804b00f506de8ce8197010e3354074806104f2342422880c30d8a1e543be84ef251e340a03cc011231501c603880010d2219e431786230ce60d0c03c81b7195e336c030832f01d208d469481b305e631841628ad6836f01e406686730cf200041a18071036e14240d983070482071413082470c5e188c17986b109e21a440d080870cd2103419780e9248a0fec28585bd0b7215945ed8c5105862b5a2b2c0610e0a085456b82c5189d142e65c8ca100c20854382440d8c5e188c17986b109e232945ee928515ae490484d8ad50d6205744a080ad15d50c1e317862305e619cc33c83430d220c1c35881a1010e0cbc074924507f621a402f80c30d8a1e54394840d0b82074c651440d834232e466882c525310c1e39c926f250506de339867900020d0c0388307081a32941638ce300c206da208cb0f162613bc05fc5c11a8501e6339867900020d0c03886910342021c0088677017e2ffc6578cdb1a5e018419780e900f2024411a8d290822025428585150a6210ac37087950d8a440c061450b888a1592208c6790cee307c0c784f2846b0684043929501862d9458b86bf02ba1ed436e81c90a36349a05fc00100e202fc11a840d038a024434881a1010e004433b8673065e03a42088cb917e2478c28585150a6210ac37087950d8a030c02f91a909963142285ccb908be47aa208c0e9065e02440d080870cee19cc030841108a6030c35f87b50dba142c2b28515085614c22b2c0610122117c120824704c217fc38282151939142e0d0808701d2018422980c30d861e943a1801103a62fac265919f17f9104603080e9065e02440d08087002219dc3398c0908221454298842b0dbe1b843d287950d9a1b14061844f241a03fc2dd442b8a2e03bc0238065039205dc2b480b08823018404890990482091c1309129042a3282206c6730cf200041a181c50176004485592bc87ef444447942358ce619e41a18691194a0b1c6738061036e338c20880610342021c60b80dd01861b0c3d2874303a6) (q (ReplayFast.packedGroup 6 0x1e86898801b21791e7e1eb807a8f2b140434347938d5e1e462fc81ee8f170c140d081648f1306d42b54787836a43023c2c49921fd1e0e28f847a8f0311b42f9477f85520c223bec41d013d1dee1ef91148ee3151431b47698af617ca3b0d1df0f711d7e1a983848ebb00141c547598de249ec1c74753a27e0b02396c35307411bee02590bc8dc31cb437d429185221b823a8c435016509be0d8821284d709bc341826a8e9f1d8c23d474d87a21c4a3a4c0f3086602ca3a1c35906ae18da39fc7150e111cee02490bc818705f406146b18d6217aa39cc54909711cde37690cf026d1cd6080929c8e5b47e416042f18ca20baa061c0fd01850ba6174862905e11cae8d5838c8e5303fc09b40b9810a02e2393c0610e4d1c9606e91c08e2701ac86640c38502030a381c08924cd1c0607392c68dfb142489a450f88b2143a0e9c28503a51be6228919a8ddf01ac88346eb8b364352355c06b0d551b9e22491f28dcb021498246e184fe471a36fc05503e901d602e80748b8f19ac2e345c98cd617222e2c66b0b89170e33585c289ef19b427b4165810e0592100c0610401028604280a0846f022411b4167810e059a0b5c08702d50e3e031838e871b018c1c64401811610021c5c06307150e4e03183928723018c1c8420780c2081a101c061040508160308204826f017c09b43ff81160ffa201c08b0805027e042809e8147021405146dd88ee41f215dc63d05750ae631e82b8857b18f415e44ad8c7612b2258c63b096112be31d84ae895718ec25542b78c7a0ada11dc0890475195e31c8656861319bc18444f98cda13e227ac66d09e90c36337830c861719bc185465b8c72196a254c63b095108e604482388db7019c88846d98f5a1e1a2f3c7bd0bcd1b563de875c802b1e9400a46d38f6a4a5a367c7b50e9d1b3639b87348d8f1cdc39246c58e6e1c4a361c7370e051b063c187808d7f1e0c3bd46bd8f061dc2358c7830ec11a863c186da8d3b1e7c3c8469b8f3e1e2234cc79f0ebd1a5e3cf874c8b771f1c2dd46958f8e1e2a349c7c70f091a4639687688ce31e543be46698f2a1b822dcc7b70b7118863db873a8bf31edc37245f78f8a19c22f5c7c30ce1179e3dd86708b7f1f0433845bd8f7e19c22ddc7a10c41005634c80148b731a5400a42c180c20b022b4c63d247515963248664847f024411f450b80aa438211ec091047902de04680b681670234059420b80d2082a205c0930815103e049840e841f01a4107420d80d20832108c069042113ce04890968487024412143a180d60e820a0c067028101fe032807e8163023405840af811a02ba05ac08d016901ee032807a82df023c0b74173811e05ca01bc3ef006d0916048824489e300448f7442b809642d2208c0f72171101e0088c08880b004460243fd8022300a1fbc01118010fd60088bfe86a300445fe434580222fea19fc01117e90c7e0088bf2863b00445f8431b80222fba18cc01117d50c1e0088be8859300445f3426180222fb2120c01117f108d60088c068427019c8a141f78e1e062e3cf87008313366c0aa8f5282eb1764343417183161a140c441638bba09b2061c08903420c14061816482bf008c01883a082b7021c0b580c38476485436c40bf8efe1caa05ec3450cfe0cfa01bc0010c5e188c01b912b080900de01b8001065606c40da925e806f0004061911f02b603d401b809103ee091201bc15b0002030c88f80bd006e19e433b818f01ea444447540bd8002447c05e40378002188c31780c305de06c488f86790cee18ac33a818f006e132c91385990ade058c2e08ca3182a33140bd856d0fde25f42b583f9087e25ba01bc6790cee00040c7815b01ea030c88f86730cea00dc6438163181e467421f8c830a5a147420b83f712d900de000815b0186447c01b86790cee063c07a80bf09de0fdc3f540bf819e17c405f40778e5a1d6201bc00102b6188c31780c305de06c488f80370002030c88f815b01ea19e433b818f0cea32fc88888f3129208bc48b807104e500de07a80d7088a022c27783f9196a3334612806104fe03748e0803700ed056e0db80c380020cdc559832680df008c017820a8003000403780c3036d027604280df04a6010404e406f800200440af806f02b649b4339867906860004061912b00222fd45f5832f244600445f98bf50cf219d49198be704e2092c524415f81862fe20adc001225618bc31182f30ce619e4037834305ed030e061815f00ca19e433b8077228e03240ad40c382062a245f2406f80de0004061801117f2057c03490e282db09cc07882a2818701bc034800102ae030c0b6820b003a00bc5f280c900ee01bc936800100222ffc5f981750b823022061c06f018603d4000815f0da502fe05f8ccc818701bc936800100222ffc5f98175181205c407c82a308a60a04008912b17d6017c0cd808b0426030c0a180dd17d248cc5f34171802249b45f985c108a60a048958beb00be066c0458c0102b2030c36087b70df21d441098171048e08dc00981cf08022fbc20b892b17cd084e36287950e520a040cd82bf065a0c7a0bac19b011649b4034808f0482467404b831b0aba17d410680d5005e05d20dbc01117ed01be000806f002206dc5fc406f800244ac317862305e601bc0dbd0e502bf012404786790cee225a0adc193229d038e02f806118a1) (ReplayFast.packedGroup 6 0x574156866f1e9238fc78282510bee1b1c18582c504163d123b0c7ed0fd61d8461f8093012217643f288270fe11d8627d87db0fd20ab432186390cde17dc2f386c50f5215a415c865703d204542cd84bb0c621552094c823049e30fc16787d3105a08bc2e882ad011a00a400c80910ec239640be81291d9120b6464866f0c8618e442085e70f52138c87a482b890214c2413c22f07f23f6a1bac08d00520064047812d03210b3e4a488de849f208c0df82cf049e18e43378375213e1ea42f387e98ba21fc21bac5170c7219bc6178503019e0314049808d0b96175c461844106ea10fa127cc2b049d0956282843e849f30fc16786430c7219bc04680910fd2136c3ed90f50f521c2c2f3856904aa093c72c42cf8fbe0c441674823904e20cc4138c3f1806208c28184fb1071208e41b8093011a023c41187d702ba38fc7a58f05093220e457a8f4f09d605344158d9521fe0f7441684171e9920e63eb81bf1071208e31c808d011e0c444a481911072045484f882318c31ea4385924c9067208c156883309c6047c15c87110d7a12ac24b883686eb0dd42484c5f8572317636287b321e9316e046809118b3176c1384c5198622022627c2a702360ae2626c2a705712526188808d011e2522625c5d11131302627d898a859f19bc31c8c0910960b3c6024c498236215a621c17b1c2921d6321864110e9310638685688fa71f4c3ed864303d615a436287b3186130fe01682fc987b190c619c639186530ee3d58c30986f0334049832b000130ce92c8c318b52195a4a4c4ff031d17ae31c84db0bd616f435e8948985f496484f48c38ba2230a016c02d18570c443e24c2787f2170a437c11f05721dcc42ac4dd0e9b125c25542cf811a023c08a811f0322140c437402d805600a4159868b18060b3c0148019024e033c0168499131619244ea84d30cee1d3433042cf805200640938c03011a023c42a82cf10ce1f7c425886f05520ae438886bd185e30cc24b887090ab309c08e811b10a9309e3ed811f0fd10b3e16780290032049c4468c2b0fd10b3e0148019024e00ac10580c5217a300c0668091011e30c43f187db055a0ae438487110e2a1af41678d631aba0b141958d68859f0ab40a48155184e0b3c30984aa986300a400c8127180630c442782a705721c4435e808d011e30bc44884971867052c2554c31805200640938c2a985f39fc0bd8e10985700ac10580c5003242f460180cd0122023c1958c2b184e3a2a615c08f185e0b1461588d4985f35a40a68ee49857057474b4c279d0a0c1473f4c258956308e15c87738d8a1dca3e2c08d0052006404787c502e1307e00c802b03e93076151826a8aeb15d431b4c1b8b7e306635386048ec319bc048808f061a31c43b0479d8f3a16fa60bc271182703141514c118a6e18da607c92b0b8930362e685d311852fd633785e6908317342ea8840861319bc1844bf397e62fd25fbc6c517ed30262e88878980f124421f4c058552432239fc643055a0ae439f82ce980700a4066814098031aa42554bff818a0a7a5fec6a70b7d252e4a585bc97f729a42544bf98d0a0d1a5fbc7b30cad2fd674d817f1c812fce0bc817b1c3d2fc60ee820c8613174411787b923be0c220f1c1e303ca18da5f7c08904ee49525f6c1d504192fae07c848e8f7f0d4c3df4be988a60d3c2b6839297cf15b41c84be1811611443694bdf8a3214325eec3950069159e033856697b7105c20a8e20978718e492c908697030a3c850490f921e17125b0c607167b1a9c3d74b3b8d122ce632482f70cc9159e03584ce85a311241d8856707210b2e165861505a12cce20b809e966313bc1ff4b2f84ee09e472948d180aa04b211dc5c1080105860cf80ff02c9001e22985c10506038420b809f0d6a1bdc36784010806001c00988d102c208ea087c10f17c92c9e02c80349643073c1269260963b15642ec85db016d2b46065820d003a01ea231c46315a12c6e07880b2962714140568192961f0d1c3c485309617053c6f84b018d161a1a57ac4fb097104c6081816e825704c400d812a95cb16d48614ad789722b56318855295a718ec2df4ad186b60e82567c5db0d0d25f631e85be884725f42114acd8b7e1a9c3054acb81e602ca534c6bd0bd528e61bf84be8b8f17443dc86950b8d280e32884d693af0de44eac4990979267e1bc84c09317126425d497f86fe156238fc71f21e249324bec6950eb525861bc90ec92af14ec01a4953810e022c27c84970eef1ddc4a5c76d095525263d584ab0c2643d24a2c4770ba61082432c53b10c924c6147825892571a742df491d8bee183c87a491ba4b2195248bc2a90619243e3d5878e91e7496487a44f9892e13e2475c0610e8e46b489b91b50016080a468c08b08a61b4a467c01b03e923363418685087122fe02980b0913f1adc3a045678ace01d237cc05f0df2434409b489789fe064a449c3ab076a3fda443c047016114be2ee84408a5314bc33e8528910303d4436c04d216521a60d5814090cb14e401a481181c2010c20e80a08b1303e414f45838b06162431b47fb84ce1a1a1aec35f06ba18da3f7c74307091f1e22e83a08f8b04b4281818e8f87126425c475184d21d423e0c0f905451efe1e883a08f7b112c36947bb80ce06c406b47b78dbe1ed601781268f5b0cec34347a583660502397c72f0661))) (q (ReplayFast.packedGroup 6 0x109c2198431052e2cbc856884718ee0c0214bcb2f0e0e20b414b4b2f80d6019c880482d8a46009440486de8e0f01ac0328707215a0cec3e4cdd71b9e0ecc6ea41d3886210cc213841318ae1c942b380d100d601a403380650a9e330c14b8707215a0ccc19d882d1b9a373c6d88d811ba2354c6c9844f01ba074a383c06519760cfa14bc32d05160a5c1878274852f332c03280e900ce009412187c9165e333c14b86bb9afa052c6d4429780d2019c032804101421aec3838297042a36fc0a58d7e999f01a4032827904ee36ba597c06501d201ac034806700b6355c6a68d591a9e35245978199042a113c3824ccb80ca00941238243199235341248d50998b0dfc0974cc38e4a10c462b8567084e330c85687c10a9e10cc6624cc98496094c6d04cc586fe211e0328023002e009409783130486211c6628d531b4609346e24cc5851e22ba661c0d1064e0002217c027002e10bc25b8384998310c42464cbf849602e265ed2dd063d32ee069806900ca009c9798cb9806e0fd2214c0d3018e10a42464c5d98ba493265bc5010f85328630a82b8990b01ac0348fc1190a3efa392c72500ca01ac6b680671d1a053477847258e4a0ed403388d982923a42392c0651ace236462b86490d1235cc33083ad074e32e46b887251ad5236665b80651ace32ec1d683b3074e35c46bb8d6b19721c9427588d88e4b01941d1805b004e005c60490a30a9e0e146b78d61082610cc650808b089e351c3928d5e997701946b94cb980ca01a46b180c7050a09e46b492791ac932de28b8c56996b0c440934cb3875237da658c5370aa91c960208724995f18c431284d2984b30946e04cad8b6e14dc2ac4cab810e1c922cbc70b0579164e2cb86250b2532a61d59016994f061c057454b8a961a1a3fdc4370ff528e624c85011471328e2ee80ad08853286068802317c9327e3d4870b056d3186630865a993b32646a38c9b82f6357a64cc17f02f2352a64bcc8f1bbd324e0a48f38991f0ec41de9012991b1ab48ac838a913f227c04f415b8c960bd40ad4c89823e12c2643c06b00d201946dc8f5b04423e5a642c06b00d201941d683c51b71320e10a82171ba931f678681491b5131ee10d81531d4d31e66c081471ac931de3248c6c98e301a4033806518e235fc0a98e8298e301a4032814d028e358a636c06b00ce31ae24c84d298cf1f048004c638be2165a62bc56701a6034428a4c5180ce0194625cde50296360a624c1431b0531060a4814f1d111cde39b8206985f362c0a18d709857008c00b812c984b08546eb4b1386262c4a471c70b0571237e0a4814f1d1d232606382a291873b4c6b2821f1d6122663b9924c912b086c10b8f6c90d7203443581ff116d22362ed855a910b14dc2ca487984f21c9a43ac34b074e0e2a438c2870405219e096812710b3140c25c4295808e0a5242bd0cb0741213e23583a09097032c2f9484186aa102a0b5c4ef02d51ca60cf87289073127c1b18636906f09fc103429581de01ea148c08b0b82074414a82910e4d0a561468237238a0a549384833870601542ac482d830a04c2414c313031e225c0818be48ef31a743bc4827904e1f6408f87e6904f047408d8852904701a4106802b01ad205624c86510c6d202634690d69007012488a47f18c261854612452d89fe14b23f6c5ed0add1fae0c7818d009e02ca3b0c5370ec11fa62eb809b0b7e1a6421246dd8ca21332358c6b10db91f962f085350b851f6e18985dd015a09c23e5c36f06fa00d215dc63d188104d661f81350d1619943248135857604d4016830f187e033c04680910bb617bc1388273051607a4015820b0f96238c43e881911d207fc2f08fae8f9721d432b87a90f5e1c2c37a85691096216483d8802857730fc2cd82bb0f96056c3ed87df91c6168440c47cb85761f2c3edc5a90b3a204a3e5c2bb0f96192440c47cb8b36168447186f38d16430a15dc2bb0c8e23c4331c5a9103d0fee29b839b0b290aee09a866f005a0c3c0468091057618e42d485db102a09cc40185cd03d2310215dcc3f0b36056c09a866f005a0c3c046809110fa0ab42ed88e904e621742e6822983d204a631e8128826b30fc09a859b101216842d48895113a07ee323815b8d16198a09ac15b03d2219c016830f048e30fc61b8c03018a024c046802900320244015820b101242f43ed82b3109e0a9c2ed889904e20a2c11481fb03fe225429b81351b063c9c03985b1110904d642787cb011a00a400c81350c9a18dc24c888d025a224408f8e1d07f20fec6b380db007202e2114cf0f045236cc0a286f30e160aea3edcf21029237820adc02d061e023404885db04e504a62de90f1056d00b60168129113a30fc433864318061f6c18a8c510c8618e44148c4b0122023c3d487a70e2a179c336861b0cd632f462b8c77059a09fc0e8819f01fe056a3edc02d187e219c4148c03018a00ac404828d04160a7c3e9cf151f260b147f54129805a219c61f868b04a2192433185af112a20a406780c501260244404829f051a07fc7cc8f8b113217bc2e08f9e805b04a401688f08ec316c42a942cf88ea1812128c02b0415093e3458564825330fc411824f059e04a43ef887102ba02440478f49045e21e2094cc03187e208c12782cf02521d8412885d510ae18e433785f70d8a312492642518c720234048802b011e) (q (ReplayFast.packedGroup 6 0x91401992f29a4b18c431284cc9a43169c32a4d1f86ee1d8268ec3670aa5346e0d5810902dd346687a8ca38f521c2c3b58ca28957187c2554d17823e12aa689c7a90cad34462f385bd0f5243c465086569a0f16bc29b8d06885f16bc2174d0f94d212ba684c6490999341e323858e8b2f165c3d44d03894218da680c13d0942044a32cc11d0cb133fe012824499f70a6413a41e1922e07842b44cf78bc22ee267ac1d70ab133b61bb855899d70e04673c1f30ab1339687882b899c718e431d8ab48c3b18741864ce185262b3266dc0c9048a00bc0b74cd19df2147477e4ca38956187c15c4c93a4b2196a645c66b158920a627f88289903119c979484788aa211a5efc44b17bd0b4607382d08df3069c37c4be788e2324a218c04108611bae03086ea8a4b0edc292416b834605aa3bec45717cd1c0e070877c8dfb0a04381450f82661bf20d4c1a90a1d31462238c5081bb00fc06e4c7f8a0a328a639c1b125f91f962e687e490d30424434475181e61d423d0c0f50f411aae07a86aa8dcb036c3724c6f8022431a2e3c0870116320486f8c7f011231cc9368c6f25d6322c31586230b8d06b60b98031229e035497981ad0001333e3448564999700741214cc9810e022448b45c78ada1664472442190c223b42e58cc90842176c42444218cd618f404580890b8e022c0428089212209642ff85bf0d321082664c5d9118d33168488258998707541074cc1801a0e2a65fc60b167a196a1c7c34b071d32ee23385f4996b06d428a483783a220da659d027206617047ee4a618baa2982653c4fb0975324e1d88706990f2e342f08b8e990b193c29b858e910f03bc44340b981c2113405c4c678a7e00d2628c34d082a0ffa427c57b109d011602283bb06d92fbe0849130919319342c748938c4a18ac318887983be0832438c053015d1d061dc841d00860384224834b10ea1d048d686210ece0dac26e847a908f021c03181a30d4621d2416c34b0892204435c880ba35a0e2a392c56d10e1009e3928027029e019c03281511b191fe624b84a88f9307343e441758a0a05d23e8c11518111eb619e83008e67498437f8bee8e4b050c01347078e0e0ef41e090608e0f411c1e3904c81bb05fc06e46eb811207442dc40dd81ba027a354c5031315159e2a9854b8c6212fa292c3af196510c612980a0885f14dc2a9433d867a1eb2214c6a90cb50e2636282bc804f009c284856683a7195c39982b880b70f1480e402787461c9462b81d3071210bc1d883ab076a009c02d853107460ec41d583b5004e0e2400880c70046005c21885250d0e10a465a82a08863034c06390190f821bac2464027804e4154291905080b7074c21783b50756019c02d81491e6103960e8872680b7074c21783b5076e019c02d81491e7d016e3928c5703a610bc1da805b00d2019c0728f1d1e22153c10d8f0d085220b471b82530ff110a60118017197503960a481d280b70e242a583b5075600441d180d3018e01a4033805b004a1a1c2928f311f72224c21480e504f2123482781990826177421a844f048639d42188fe08a970ed41db83ab07620044838854b20a110be3928c5703a60e240358067085e1c1c1e2814d1e651c1e03583a320ba0ef43839048885f074c0358067085e052479a47cd84fe470a217c1d3079201ac033842f1925149606980c7198110be0e983bf085e1492375c33b216e0a7a292c06b00ce05247974431807232fa217c0c70746034c2468c570e4a074c2178523071200442a784310d0e149443c86eb0f9a0c4c3fc828f10151f363928023002e049a375c28b0436321a292c0110d0e008c00b8cb500d6019c464814d1e3110be1c483a300d6418c1df83c52096417c217852a871301ac34683890dd61f3429287c11ff91f3603588c91ff20f147fd46eb8d1a0ec41da86eb0a4a23247ff46eb98ce41ba1c4c3a301a6031c034806700b6039437583b107560edc1da87cd04361f4482a906f1e7a41dc2a7848d1f0a104c219803b03320e2473b47d180ce14940a48f3a8f9b3f342928fc88dd7052403580671e6a3cdc1e285251e65074e62b8725074601ac03281d30dd61f346ff8c851bfa38041dc8df50a9e369c383868d1192373c10a881a8f9b01ac03286eb0746211c7038e0b074a11246fc80270a9e36a4298806900ca36fc0e680671b1a034402d868d119237540cc80eb04f208543e68df106520afc10091f90fa246d23e6c2790332016c162832f04021f34897484780ca019c1d6814b1b151c1e2988027804e005c25b84fd0709074e62883a301a6031c2468c570e4a159c0e98706871309e40e68253071120b60638017194d0e2605c80a107121ae48fc82028e0f1c1c20985250a462cbc1d180c700d6019c032805b004a20b46ff8d8d1b5237e40cc8045108e1a1c21485dd086a381414f82431ab6113c6ea8ccf01ba332405c484780ca36a40348dbf0046005c4238dd5042a21e4405828f0ff232ee189812690f3008c00b8cb4905b01ac0338065105a052c6c4484786761f02416c06700ca0e9c0a58d868f93085443c4707965e008c00b80250bb21b7c8568313025e0a5e24c8af483a7315c3928567165e10c485681d30046005c01286df062633120e9c72518ae159c2098427086610c40e98297018e1c1c151806b00ca1f22383c1d305161c9462b85670826) (ReplayFast.packedGroup 6 0x225a8adc1b5064d455e3278594893b12745f2514d8a7607c42aa41e583ca091284ac193031e040c4684b07960e2dc2848d0910a2941ee328907a9faf3e1c70582171f9d359e117909484af08bc12b4c49935213944d74c41988231246b34cf9867e33e41644f6984920cc224dc373093612fa730c67f0325396e049914c9c9f393c7eb8e61049a3dda727ce4f0492094c72d4e4f9c9e092c7b44cbd867e000465e831aa2ab031414d5153862e2a328a8d22d031d4246064909099f344ec67c824b063d1c0e0218702a12f18cc0ec9096919f00bc4675125965e063c0c9808f227e040c8928057000245361aa8034a297102c23284cea293103c29c83550ab1451e20b8caa91b3363446c8d729b1b050c0a78d8c95872b0c5144cbda27632f28a1c6ef09a544fe019802f17ca451406a913da5e60002671c63d19c544d62318ffd099944ce23483a09a07340c53d4b07967e0c5c5834dcb8c9e295431b4da583d6078244acdcb1b4a22547ac512f83d615a2896c1b5099d44a60648326a24f0b5c2694ac3952208bc5614d0397b208bc59f4a638ca2340a526ca4f09b6293252ac2af224d0ba603482e88e93014c3a444d994aa29c426c8a62a22f03541d047a38c721e8a6e5d1171b95449e1588034a2473fd46f9821b1f654486013880ca23f3f9c82283051ea90a461438290a23b0c040db5117844208546d951119bd2443e7f8821b1f59441e32884a1056218da882c503210a00d409184ba96b312b48824255815a09525a6cb59169a2d7426c8b6896b32d6426f84db168d44165c88bbd09b22f4a6e5cf93112a372a881c0570259440609f8a02a1ff13fc69450fd820a041c31b50ed8b5e191c2ca50cda19a3e4c10f8dcaa1cb141429750e38c6e042c26950c988e64322174c06701a20c9c17450e1814a063a86bc0d7014a20a286ac5d31599433610e82271b6543261b484d920a1431e2708b82a183134c3d284cc9a970fac6a590bca143119c85050bb87360fa23bbc77709e9418e83187b8a17346c43b250b78c8e1a2487e508b8a0612ea3bcc779211542ce08a8ff69e6719ac79950b18c9a18dc633c53d18cd0f8e1cd83e28e67074413b8732a15738142de50a5a0c61c22850c093251534ae1538d2a8957137408f85bd1e6a1db4255509f828a3c7280cc2a70cd64062535c66d0cd629aa2b8c5350c8a1784241c1ff0ae111f623e8482a137134426984690a29107e23a841ea133013c096486f854e21ba84bc55300b207d2848c0d5091530ee3208c3b0fc929061498a408de716d43795083851a181a83ec367195941ee24f8636a0ef16a41468cbea0df0a3c3ce50638eea13d282fc66d0cd62e6a53aca15051a29d282ac0530321413e0f58a08a09b1f2c2a9479786fa155a349c5710d261e5a825c6490b5e1982820c2a72033047c79a50138bda4012800c28d13653ff6232840a9ff719ac2f34fcd8a6e3f3242ac11f10a93fe61cd83ea9fef0a9c79a4feb8cf6156a7f0c4e318453f6e29b85569f9b0e6c4644aab89521a643b74a278cd635aa510ca211556289a7cfc49721153c1600e803307092efe336866b177d24763358f0491e7247436282b70c3618544794f999f32173c2e88a589f332e842eb8a6e9f172e941b48b8a921f243c32b4bb18cda19ac5d84f85a1be1332256c4ad1eb713a45db4a618b9a2982256c4db09be2e2a214c42909593d4e153864305992d665ac84e51685301e0468093018a033c6034f4f8c3e317a7a5c6430c822c0a7a4c47708f22a7279ec5350bc2171279dc4770c09324e31c8c929557175c5554f398a36147c8204f37a07e14748214f358c7a43225e3c66d0cd62f1a48ec7b3123934e669c84409e671ee43ba908a90830dfc4204e9b8b9a3a6a750c5cd1d4129de53b85cf0ba2297253bca770bae2eaa52dc5cd14b53cc62ea8a329e5f07ac15b4f218a7614dc42b4f158a061f0a68fc5d91a3d3c163368bc89dfb07ac6e04d6b8c8635aa71fc66d1c7d3b266cd898e9d43175453b4e9b8baa29e2748c5d90ab13a3e1bf84b89d1b0d542074a5b8ba6175452d4d0989323422744c64316093a1613e870499cb3394307861b18bd32de1bf8cb68b2f165c32d4e7f822a262a73bc64f0a7e18da672c63919c939d631c88f29cb311cc290491b8c72246a729c115189933966b585bd0c2a33925d4c64117511f2607487c899eb33d41214e418ba2179a352c6a50cad029e28280a699eb14ec67a4d198d8a346271fc49717f538168788d198c2a0ada611c11f1a3112c661184b09baf1a4c3d349578ab615541c089569ba319446084bfb8c762fea64fcc9f210d373e326839b0999370615382b687130e242fb4a218ba2173c5104d9b89b6364e0908d189b1701440584d198fe234626c4c61f095d361e07980b09b073a840bd8e2e9afb1c4436286bd0bee18642574d6b8c7a23ca6acd03f207a0e9481c4d4b87c601341f54c9f854e327a6a4c5371a87193431b436186c2044486592f29a771404213845b0972126c9794d39a5e6116c2214b01861e2c0245dc0271175229601388a49a6f32b42ad4d33805e0912693c0d51a4d245e0ab89169a5f00c400f812c987730ec3c744838906035a695c11f057134a634486869a27127c01a436386c64bca3d1c66b0a6a19043d18d12980b19bc31e8c0483cb07940eb85549a4f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c40b3823100420a8c62d4021903e00840b380c505360894113805d012602340418019012200ac04781f501463db47b98f431ee2392c7b2820d05be0b64227834f076e036c2ae8f0b1ede0e340cf82810d4508c633f82308467310c74a42318b36430a0fdc0cd064d00860b382f70041028e062801900560a6c0fa80de8043008406680cf018a09440b3859b018a0a8c051881e82cf166c0ad8c3f03f604d206fc21f044e08947ab4007a35a069a001c2310466001c2cd87df0c960ffc2cd8dc502b6033c2f7802b041a023401480190122000c3aa916d0a0a14040fa812f01be059c41e47558bb21f3a001c02b041a033c062848f0006204c45588d711820a4c23b8dd28007000c3aa8dc28f9f301c1bb917c800702443e780931f7a023404785610abe000c7a347cf8f9e15842af8f8e8f9f3f8c2b18f908eab158c70142338462001c062859b0546056c3ef4231800e166c64280cf0be1001e2cd9203000d059e0468091011e059c11985631b92369c1188d6c84670234048808f1b5e367c6b18231849a32643eb4007826a304c00341679aae158c6a74007800e033419540df811a024404ccd51013235341248d528133092c1268da2800f024c04680830122023c9038dc51a0e1f3c43e88e9115a300c44e8d99062e365c6e38d551bde37346c28231045e08cc06f844f069e067c07f800707e21d541fc917b0132059a683cdc51a0e239c06785f50056083c6dd92009a0f033c2f88d069b3302440478dc91bda36626ddc5631b75481e0468091005a176c1878270a407031401080cd019e09442f885929b8b031400c90bc9b77033c2f9802b041e024c6dd80911b8a370c2af88e09b8b36bc2e08dc29b4349ec82c4d519aa236841298dc49bdb0c146f652019c0615846dc49578bb2255a8ffc03300620aca8fec5d90aa5152e280837f0a9625fa8fdc66b0b9e179a67fc27319fe3452673c5db0706339a8fbc27323eb03c405851f38a7607c44bf4d3b86fe31fc69d90e4a3df19ac2e68e749f87190c5fb8dc09f7f09e41014f9d886622fa44fc0e1034e105c44f4bb589d22ed24bcc979023e24b2241c6450905243e29a85e10b3a243a7cbc04f016d30c6618898a9ec3176c8864e8f8cda16f272bc5db0aa936ae2808e8e94c7298c01a4c259cae30946d54e579cae086c10b8f789caf3d841108f9c80073efc7e18f970006395a8f5c6790cea09b465e51e98d021a0c0c751e789fe05ba8b6c6810d0a09c2023c04722d9479689e83550001478e24c898b0972015c86e51e1981213ec618c05709711e463218c30800b094c00980050f221ba28eec5d90ab5475628184bea3a705fc0bc8e3aa0db0754172820a928700f41a684191286416e06d8074a0b3066c07586c8859b19140ff82cc9eff41647bf8ff1042a3eb282cd059044608647c950599eda08747ac4fc78c76179a7e2cfbd1f8a41642b6906c9f7b416c7de855f1f8d416e2b1856120b547468cf8e16a39f007c03d519f82f63a5a392ce211c2e388c22b81cd06960e9c3924f25a33e182a128c25101ad3c362ed880898973c946254d819b0205540a48f1c9b03473c6c046bb8d76055478651cf82963752792c15502923c920efc211041a0b840ef51cb805e090a8e4c311031d471e0ee857d0419470e02b8126a38343f40934f07835a09826cec12702023c1c6ce51bf869e113c1c64f0782aa052c6bd4d9d9b3a052478351bd8192035424651bb89f614c2185c2ad061546ae8d5915fa2be35928dcd10b0a6146de02581f50bb6154a4aac983038e255279cc6890a613cde79c8f36a36724ec48081ff1305443e29b925ca1e707741054a8982022a240a050c581ea0a8a7fec04921b923ae024812c8f3f03e43cf400d91d60e3400680130e4d3e1624c84d093df27bc5b581bf12b527be0e381bd13111e0e98885f28eaf0eb43c146ff86aa3ff2290c459089a148237bc68921851b3e31a862909a1100e25084d2880343147c243ff8d12198211cd0f309e9028e03690cd221d02862b68561204101de2e685d313dd001e1a7844f00c6022c0cf86c924e201dc8e286b707fe49840ae80a28007170413e8453082e001c12580050006100411b86ff0ead001e20b824b0b8209f40768453000e028435a86f70d9e08e40ae8402a363077c10747fd8122023413587fc808b1054022487588aa21d20d3c44f069e0e2a09bc1a7026d46ae0a781491d0d3c360a48f0c8d63174c35851a782423132729ce53097946962749186a0a70eac82951a38a0643ba8d0cb2f01a2008c343831102dd467e59e8656a33718cc31282ee9803300432a42cd855a0c5c16650ed8a6e01ac03490eca333176c2a58558a32f0de43b0519383c60912872c0ad21c933ae2ee8cea92ff17644bf443181be10c28a6c5db2299348e691856f18f7437c000472b8c72495a21ec21718f510ee21e868108751c962b6872b0e49464602590f8a31f0a6406b518b809201ea8c4c12124990e1602b8384a30f046c62f51858b9a174c5d55183848a09ca67dc0a519f546060269114a2ff023c046818ea2fb02340498440a2f304f46575177827a45d6269913309a145ce09e82ee94c72954531516f811e02340b8516d81de02ca8b5c53906e6154a8b4c55b0aaa14e41c2515f829e050c6c048b589d213ac45a42ed8c66189417648978622) (ReplayFast.packedGroup 6 0x11b42338e271c4638ac7128455041e0afc6b683911c2204dc86881a6872300bc1eb8455041e302c08682e705ca387c8c9839088ab01d42ae84671c4a11b4715846b1c460f5c07d802f0012091470c82811c3e0cac63982bf0df2384203ac3d7004600a4017800901ae091470c82811c3e083403a8dae87af385c13f8d331c310e461408e18871f115c2b6838c840714740ce8e230892143471441bb8126119423880091b3e0f920d5c46b0012367c00c80030d5638b2060c0f524f1003607b807e801336c46a3800907461152004ce29001a389c004844b1c5606cc10140098012387c0d880458b163842004c00d1c4e03ac02280091c2238a40d980c11c55002643a8e17001a389c0758285001101162ae81ab1c46003471388751c2e36c46a3838f07b20f4c7168e211c52158428f8e2f037601140d58e2306b63202022c00d1c4e21d470b8061032a3894609834d08f61d9c3b1873d0da6011413f82791c2a38649358e1a871f06ac71180d50192473c1d041bb811632ec71241ab90ea385c2c58e110362387c14281950356384c043800d1c4e03ac030838f1a8e0ec422491b5235a03540dd438f88aa003471384490b1638440d58e13010e065443a8e1700c203ac0d88e1f050a46d48d680d5074606ee1c8877d0aba17cc71740c18376146c717400d90ea385c6d88d471b1238b40068e1b1a9e38a4060820382963842060c00d1c3636c46a380c11b1238b443a8e17019206c40388e1f1c2a42f414281cd003e372410140c18de249ec6e38d891c5a36c46a388751c2e0e8c1eb83dd1c4638842b1838e801b36247168db11a8e21d470b8195043a09e40748dc707460f5c1ee8e231c42158c1a5800d0eb203026e4c55d0ac6429c7114dc79b6211546a34d899b62351c1f08455819201fa060c0c110ea385c2b18455040a38ac0d981b51c220b1470f4d559aaa387a6a8c581041921d62c58e11019236c46a390bd003a355c105486d853e386a39bc1b1225906ee71480c91b62351c85e814b003a384470e81bb1c2e0b7c10541bb9c5236c46a3814b1c2206ac709808702e2032485e804b1c2a01340ca8285039a1cdc716821910da1c9c0dd8fdb120521b606a923c8a3703240d58e13036638ac0d88e1f05121cdc716845902aa351c28d819500fe42f40268e210a1a388c1eb81a48a1b21d428688478ce21d1239bc1551a8e21b4710807f07b20f847118e2701d6211a12dc25b053d162e0a58e28840f0f5c8e790a6834b17ec713400f8bfa386a005c6031c4d00260d2805f058a00248da918d23f2003c10340098012002c39b429188a60a42168c199033638441728e1e80eb15f471680cb0192031403a8d4701ee367c0f7cd891c4d01d60e7858b1c4615f471680d900760edc11280750d5a1abc16885f91c3609240f742d181f2389c1688449089a388c2c58e2e85a303e4713803b0aba35441688e229aa3036402e80890b1638bc14181490da638440ce8d509b8b389c07b8dbb9a8e36c60aa8e289b5f38746698e149b4f012c70a8215133e386a6d1c3d900fd2b461ec858115a20e826d0c019012603140018e251c5a01ec1f08e2707b2001c7114d9f80ca03d406b4d9982de384a6cbc089050246d2593c743164d07763018e2c800f07740758063088e022c0328d971c361bf400391b5033606740cb8e1f1c56384c04785ff1c5e48843c34d9791022f6c07584471c521d5c00387668dfb09dc13c827d1c32385c8e38e2e83bb0e94710804d074644520e5c1dd03aa09ac713844900c6091c0758d97061e09cc340819303960cdc70e41cb83ba386404481cb005e387c0cd828102de49c437e8e129b2f07740ea90c504d534560328be31a2a385c39287a11c3136263018e1a81cf039c03a4d6d875a38a26abc2df1c39355616c8e1c81cb02240724d53882217f47164d51899638aa3d0c7a11c5a353e10c80711c291e864cf83d91c46220471080f501120a1c030856d08ae0d2c70e87a11c3e01fc1d183e1071a368471345798ada0d2c22b839282c31ca48ca81608aeb15e42ba4d4d8b62176c6564d4387a2213a683cd071bf20ec48284d07874a0eac7034a3f949228dc18b8a3e99cb339412682491c693396718824b1e15288e09f89158ca21342485ca23122a047c4854a23823604745114c2597b63baa609cc131de610647134c13883a10547124975803e0e8237ed1c50df924a64ba811f1251301e866911093b3047c08e892e91f3086410f8dac9187230c0e381bf11f1230e4ec81bd12011a8e46186a31aee086c76146a38d4608746b140df984a304c06f8c07184a304c06f8da2993308341794c4395e62cb418b8b5e982730941118225043236c2603c21d1b3d2e061d883a51bf52b5607a8080933f03d403f48f18242362479a48d78b9e3cca460c4991a8522e61e7855286130ab418b8308915b123c1f648ab8b9a198e0908f348007198c00148138bb2204a448c08d011e140c8e4487d86f21d8434087c2907b046c672481f86f22b5457a48138a020dfc8be47df89f6267a3ebc66d0cde2242001c00311e11f3e24c90ae8007166c861868b000627bc383c67d0cfe45fa351c21f044e3ac2128c24d04963a9a001c59b0dee000a118c5dd2139000e3ef8003073622e42d5881882cf17545c040a381361092010c59b076e1c1a001c003018a)) (q (ReplayFast.packedGroup 6 0x14dc913858e8f4308240f3438d8d1a13fc1888b0f07191e5e0ae90628f272d8432b477d89fe14c23bdc53712fd1ba603983cc8bf3047460045b989fe14aa168c5d50b790aae168905c82b716bc0ad41ed979605744c8411997ae17845ec409d9e5205246f54005842a073403082530082021437480050d6e17e42dc809d086207b415585d302323cd23bcc64d09a51d6604491d68cd319a46728e3286bb47fc1ae474789a6040486045718b4215c2393c87905dd1c961fc87790b851bf608d8ff68df318ec4a546f18c861bb631c92628db31b6424144ab8c7a12aa369c1490296356a364c11b023e251a17dc68d0d120bea355c37723b919c648a86dd027a2f7203ac45300e919a604a8ce51e12094c78945939252047408d8ab088b74bcc21d43e58812116c1f2458d8d0a19fc295445b88b6102a2c5c4511661160e0c7804f031915e602a80510321095611782548aeb041c689455f809e361a29ec04f0161146e02591148a1b21942ab447d88fa3f4c7c482171c1d11f647c8dc3044a3d8a22ac5370b621e5a21fc43f08aa2f02235c49f073a134a22acabb0c822f1429b863f08d6163c1cd845488d719045e285b108ab2e0c2758454887f2f0455d85df141216a422a84e31766126457a8cb706f210fc5ce8b830e1e11d42e98c1888ab28242d4865b0f521c2c21f8bb3023e328221fcc09022a493459a442b888610fc1aa92f287e3183c64943d78062007c09343a994e211dc52e424989c62ed20d4c1a91cc639441248e5c872306bc5f2438d8d1a0c441a042d19a0e0ef46ff42c58bba1232144c06900dd096e153918684ab173479e423b8bb6156210cc6250c4e2582103c2210799080e33e867b087211040f7c0f3015d07762ee8254839718cc31282ea839304ac62041bb885a3a320d5c311068506a60d48fd9049a3de20d4c25304963daa073c67d1cc1030607587bc80eb0d3411d406f83aa2c9a01ec03d077a039a022c48d021212442ee8808801f0ec40734007800e36ea005c217039a00ec3c980e68013178450c400780161574037800700ea386a003c06f001e38bc0038e2d000601940048289000e0772005c0071c5a01140058e23000e38b40608e170ac6003c717800300ca002403a8e1b0c060a2203ac00b1c46003c71780071c5a000c032800900ea0fc471380d71c4a03ac22483af08da0d3c715838d0a3a46b43b3847b17b6069602690bc8183002c711800f1c5e001c716800300ca0024106806f01ae118471381cb0c0621b2037c0071c5a011607a80f703dd002e0038e2d001e38bc0d58e1b008a03dc0054045801e38bc23580071c5a000c032800901ad003e0038e2d001e15742af8e23034a03dc103400f800e38b400780451c4e442c714806f1c2e030470a82190e4903060228e27001e388c22b80071c5a442c71083a906960e343a3913700de385c14381a901ee354c70d825b1c321f343d08e1d1c220b140608e1e835303dc0038e2d040a20dc10e82191c32386c12d8e1480df01bc472800f1c46115c0038e2d008a389c8858e2107520d2c1c6927b01ee018c5f88e190506084416886c901d2386c106914d053d01be00780071c5a177c001806500de164c0d4804b03aa00d429e88c88353001c0228e2722163f6a007c00f08ba389c022c0070351003e0038e2d001e001c71680030012367a003c045000e389c07dc3e10019001e0378009000e065c07d40078012072470d888101ea368400383f1040638bc7158465099638a40dd8d1508563852003ce25000e0f5c71142038a12072470d88811c420e44238820307b21aac1ad8e290a522b441dc89e51b4e385a101c1c91c3622041018e2087e3119c6cf43d78392386c07a8da2839301bc0048c0b0392388c70e83d900fe050488a80cb098e0b5c00f8712839307247108393809a1dea1c8c51f1c5107261a583a508921bf40758e290a3e3874031806f001244c470f838b065e1d148d68669236a072404381771b3106a62fd8e2c82d70d4c6a14109891a13f424840fb97ca384a072c19d17c101d607c922e80df0114004806f1c3e04f4195406f8212384c07d802f03520f5c8bd806f08da119c7158e2502d60c141c8406f83520e4c0848e1300de385c086810b005200bc60583f10aba160c2ba8e231c5a11541c881a100ea00c4072844f25e6389222ac009043a087c70d8d9f1a8d0fc62f981a887af06a41c981091c2606840378e1700c2021c03a8023005200241f8844501ae0f5c71584550892132c71144558352042470981a1010e01d40378e1700c20e4c1f880290046002422280d707ae38ac376802f1c4e15ac07b8e1b1a8e086c2f9855d0f9a0e421ebc44b1b890e4e011802900120364075828981ae118471341a98212384c0378e17004600a40048e2f0512036407580d71c4e117422f845b1c4638ac71284ef03510e461228e1883532fa442381a8851338bc0848e13034201bc70b8061010e01d41c8828907e246d433891ad07ae388c2b685790efa0e4c71083a300261c9c8c080731a8d0f5e0848e13034200c401180290012132c7158e2903522f7c2778e271c4a1f1c23e840887231934086810b18163042144c10b0212116422b8e2b21ce388a037cd5700dd04de2c3858d0c6d01d61eb802f04160f5c03a8e2f0512355203ac3d701f600bc03a846108d6) (q (ReplayFast.packedGroup 6 0x50c0a58efe85c30f4c64242d5a2320b5417380290062041c0ea8065029640bc69e86df17da0b842ed889885cf012c85e81d500ca03143e542d5a2320b541738f2d19a63c9a173c06505ca1b6c08082e305ce3434062806e85ab4464032831505aa1b6c08082e305ce031406591e500dd0b5688c806518d23c9c39d8bed05c20b5429b80c521fa01ba44cccb10a6e226221bc437117d243e320890e846f074413f8236925f065c0cc8d7a91c718f40908388917316c464248b388ce102a3a7cad10b0200cc10640e5888e03ac072874e914b032406a84908fc73d9c726824b1ee91dce4a890be8e9b137c26d8a4e84a3094400345fda0e617f47ff473fa25605c2398c08904ee46d2397c9bf138a136c4de472b98ca08aa38bc68d068e0b740d54711835e11945f2803125e51c262e987b88e0b36ac318897e8d931dcc3a645bba18612644c587c317b616ec1eb83d122650b3618b872f059916ee32484990b7505ce0b9914f1a36044401880d50742135a363c353224d10ae3428683085518060d7914e8b77478c268452184fa148438245778c86074a241c4770c150cc631c8d1086170d4c89942f98c2a238a135c1e304d50ab62d88cb084c73df47f782151f5104de1898137061e27ba11cc537047507b62e68c92830314d42414137862606043f18601026e07b408a8c0905f208e44ec897a847304546048239062e0ab413181210e2e1cc43d4872b13fd08e618b86850cfe24bc55d8ab70472142429542f9822a30244bc41ed8c02060409b8317055a1f8c18982f9158e0ae438491df03da0c2a17cc601030204dc2bb891d062618e417c85bb062e24bc55d815d06161b1c38e85f70e620cc22ddc643062e195c3d4871d061624bc0ae8aba85f30c5c0a5873e826f180434287e30d922cfc321813715260a9c0e987cf0b4e2c7a09bc1810c020c4c3f1830f026e1b2459f868319c616ec09582f88d7b144429545bb8c86247464b8c43166a0a9c24b8c4d03a61c24388859b0b761af42998d1d095d0be63f186c9061e04dc19282f91dad1b26189811518121b22300c181026e0c4c45243318c020cc2452c1bd1281098e156870b0e3a0ae4185811502ba302413147e3826e0c3c59d47138b9a3f1a350c51314450a960a58d5c84c72ecc0908aba826f04dc0c085770626098c15281bd12f6138c4c8435993b225ec08d8ab6854b0d646048115249a18f433781bd132213ac4b5878512e6174c386426386261a1433c82630b2a302415284f58052049a131c3130cfe1a142bb852b0a26453c09b818104c60d660de892e84c704ac33f826309c206f4572896a84c72ecc4bd815d19c904de33f86790d0a0c4c2bb813704c60a9459684e115ca2c7a152c6f70ca212642ca8c09052e31b48f184d117b60f5c1e8851114aa1c4a131c181062606f43f1413791462f743288313061e19e417482630932165460483d7024e229452a810122f204dc39342638aee060418981bd128e138c4a641818cf20c3c0c088b906b20a9433f868506261a84604811504c62c5c5b882b90e121dd44ad8b6502ba14ac28484f50c26074a152c2a5054e0aa440a8ac8914b441c09342638006166c1ac86790d0a0c3c18981810d420a5c60485950d061f3c8a6855506e6229401a82630a16146c88383011182083c60389e086b314dc0c0829706b21a141878c090b2a22cc3128c6d09321f3c432810109a225468998cae91730c3c54d4899a1fa0ce2350c2971812165424c864911321bda0c0c1810b1913de8a6904c88370f5445c41818aee0c4c187867f0a12144c8a7818116ae138c2708b6315ca2d120c0c12b123a19fc6508b0d152e25440ae82a9023633945ae84eb05723cd45a187090e2220ac3ba86a116a213dc20d818099cb046c342867f0dee055429880fb1abd32864ad849713b22c5c54d815d214a493211cc15d092e08e418546c98d922a4a228ca8d128204845794169810e13bc2288168929f114c8c645778d0a19fc295894f0aee0c4c18786850cfe144c8a78531194206f408d8b6502ba3a74095849915ea16548858d9c994315dc18781bd162d253e2bb830f037a2a6a2bbc3130aee24ba44ccbdb23c632822bbc3130d0a19e433f8981129e0aa42958511113225ec24c8af50b2a302408a81270572040408286c50f66339431b8c6b0aee430c4c8908718be25043208dd1131915de2bb87be99cb18fc32490f5132122664ec8898994313441eb83d1024e11a40828712913322643a6497992f2047408d8ab4992f454c54941378cf204da640c6330e4d306631d863d135930462e68b94981718cc158904c98030ac43e54be98b9a263a5f0c55907a215525efc5cd158904de09b82ee97bb0c3c1804bdb8c92478c2694bb589ca29f25c0c3af1701095e2e8825696c30c4467d45b98d1a16e2598c517087d2c9e8b18cf883f71a2c0fd4b0f8072416a2cac49923c10c0e311862b0bda0c0c2ca4a7181e63e724f2c065232120b61d2882c92c30c3c8c148f38c7a23ca4a5c63b1af924a633c912491f3175483b429180c20a42415c4fd1055232629c8f2090f30abc73b433980aa43e219ac33506721a1a155c2ab1a0e0ed41d683a71bed0aae1558879077e0ee46fe4879a08e0f146fa42ab8556412243acc97203921b61bb8438908f08345f6853b0aa91f362e98f3a8f7b) (ReplayFast.packedGroup 6 0x166c2a986750d0222da605c53707060fb2230c45d08c232125f5cbeb068d19666058c270b462f1432c8bb8984f27fc32c8a08981724242d1898c9803006c1c18bfb96822f9e2cd916b0006154c318862b0c4a22da5f1cb5d024d2f7624c86a096eb2dd42684bdb8006166c3e588250aa52e0609e82f296eb06d484d4b638c9e07d411983fa96bb19448bb4b57837a25525a8c9b11206366c4fc4b458fce20525a1c6510932235a586c63316192d06001859b0ab6155459ec38310492c663198b18965f146c8c0855a961b18945864b19a12e1552586c84705dd2c0629c877295a301bc1f44a5589b627e24abc01b0165235e31b86770975231665c8b26917b057446b43ed8fb2209a1bdc37b07da012426048bb826e09ca45cc631098e455a45bc339097d1d3e09e874e8be308248ab43998c9e16448ab83990be1226e19180d691130a2c792487b88ee2dd23f4c4770fd117e627185f890ef13f4298487385fa0e32436c0ad0a0a063a063c4e3018d21ae34681aa871b25241c685b890cb3cac0a48df08487078c121485b968211dc5a344198832216c20b84151ccd216e80a841d1cd5106673690250832405a429cbe5239121465658530825b0c4c096416d82da09b2426c28f0f25210e434818c816b03c405a4017802e22e22c3c0170b0d1d3e00b874e8b0b005c2c24339802e0ce227bc01709ed20fe00b8c0a871b005c1c6450d802e14322bac0170ae920ee00b8c66905f005c8584671802e19c2413c0171b95209600b88649043005c8c7481b802e396a3f9c01722091f9e00b8a548fc3005c86b47dd802e255a3e5c0170f951e1e00b87868f13005c3c4456b802e15aa06bc01701ad121e00b8486806b005c01a47d9802e42123ead1bd0a591c5e0338c928d772fec3098e74859f1774580412d8bba02b4139406b8c821bb2033c66b171d01962db8554804f150c31b40259a42169c59e82ce804703e45f14017804a009c00b802321da22da011c06b0de6009200bc017004a315c0358ccf0d16157457286ba802f005c012802318ee04b40338065161a31c46c646bb804e01ac01282f510d50dae1a5836a8b2f0a9c08a81d2804b009440d40d18d1a0c441a34025804a22ea063c11f18b902c62e78c26804b009462b40698bb221b2012c0b100d21aec2cb8717022a009400b81f5018e0a7c0684717802e031c14f806b00461f54188871718da04b403583110d1a031c00b8897031a02cc2ec91a08fab009400b81f500461f5409387d903d62d1235dc4fb09fe1fcc3ec87e10fce209c2d484e318c1165e0358b2f1e19034603280671b021aec46c821518e102c658c887b00d21f7403584ff062216a43468b2f018e005c01286870bb6176414f8825016621dc121828d112e2b4436f88730b6206a2034c8210b2e005c0118177024e01ac59780d1018e01a403285db0fbe202441391e709fa02c45a180068b2f005c035802302ee049c4108b2f03d2176c3ef8809104e13f42cb889b111221342718d928b2f19bc2cb885b10a621442d484e30ba6324a2cbc66f0576174c46288bd0b52138c2cb4821818e0a7c0bb8023002e00940fa812710422d143ef88269043005c410802302ee049c0348065018e0a7c01281f501be07ac42185b10fbe20ec41f882f0c82138c8f74b4580d201947518d6104363a9a5a1cc9b233e085c0bc482182ee20841948826904305dc063829f00d201940118017004a07d4410812716773ac46b282171d4d2cce3218f2490430a344104b1996320afc17e4b1980ce01946254b0d80d231c475f48afa13e3b4240bc153029a3a1a406cd8102aa052c3e9c6bb042a35fa174c0991c9e0534334406b80ca01ac06382a305d222bc033829306021f4c8d540d38b3a2b42035cb0d004e01ac40685b5102d01ae5868817224201ac03283e906ee0fac06380d30dee123a58bc3171ed241fa586c2e90ca60c02568c64115a12b5e2f08ac495a317342f087928aef0a9c2bb4ac9862602b42ee827490ff0c4c2ed90fe865313ec3e742e985d20ca2332c6470cc91f4e63b8c2a8653031c15188af01a201a4033832910fe206c14987d2952f17342f08604952708846df4a638b6a1bda511c05720a9277e4ef8e0920a641824f0c6410c8627024efcbe7170238024ecc47908ee2c624b9ccdd1599159e2ec837f0a02159a4a5c1e90d550ae64a582b90c36187c6874111822206324a8c5b506f2198433d867d15ad251e2da8feb0b6a19843128556859f174c16748b9a1fa12d419c42338a7607542aa417982f208ca2fdc5fb0c0640120bcc17f02f238e244fc69f227922665f2817080df01bc28d457d874a15f228ec08501163912072c51d01c91d3e32884d3195e18b431a85848b0f421425f457d869615f22c2d07b14c515f60318457235d01be5f6806f03aa161c2be8585236d161e44c874f0b0d226688c88b917d9161e5f6806f03aa161c8db410d807e05fc44f406f97da14dc1ef804b17da0f4c086806503aa000c88c8c010c9e2264883806e913318ac912858e85c3268c14789de85ab00fc0be8b32821b043402580c5217904361b782e122320754106858511320b5402580650f96251c836810d0002372a4a3c7cb041a1614634910685c30754170489983aa4bc4170c2e104150b9e1aa82e685c30754170820c85cf0ddc20542d585aa)))) (q (q (ReplayFast.packedGroup 6 0x25fc092812310262092493cc7f10360772487cc4f131d23c62f087cc91570eac6f4487d823a047c4914743837a1d0a42acc4f158920f629b8b00903f18f48fd42d5861e4382070c0e105a91fa62e6890e8d7703ac35d47dd8f2e1f723dec5b11f990fee2d883fa8efb1a343be44b5896a1ef210cc5b504311f7e33b89288f2f14e4634451d810e14723c4c19718ea06648958c548eaf19bc3cb474d8cd6303a392c5cf0e49096e321825a8183067406046bb88921d5a15dc66f0575136635d84d8862f0c5c51d4743838e249a397c47521011aee526874d09ca297a358c6370e8612d41c2465986f61bb22ccc39d0b3117e630c866b176217e44c745fd923a324a2fdc031073a33e22f5c39b0c9a12643a389d48b3b17ec2fe459189fe225c08191c882231a0433a863721fa04421bdc59d0b52164410489c1041216441bd8caf192e16a42cd859d0fbe0ca42f589bd0d76269a2f5c37b192e0ca43c4437b8b3a16a42c88209138208242c8837b19ca17ac3358af118462b122f5c639041216441bd8c971a3e19642ce85a90fbe17ac2de876d0d622bdc5788855158917ae57085eb14fd1ac62cd8c971f9a177c104837b0b2216742d487df19ca18e43dc86950bce1ea4104859b21ea18442e183f915061aec576465999ca2a146118aee86f7325c331837a8b23164464b887d0cb116462d48c2b192e196468f859b0b3a16a43ef8591041218e43dc86950e5e0fec7e68d470bbe082c0ea8fdb06ce1fa426d89fb13d21ac44fa47e993da267450689cd1ace2802397c5a9192e16743ef8bc28cb3166c64b859d0b521f7c2c88209142619ac63086590e5d1f7e2e68a131a3e01da2c8c37b0b52325c1048591185634343c48bc28b230dec27f85a9192e1f7c3e785908fbf317c63047898b52325c2cd85a309c61642397c643192e166c52a872f193e252c632472f94aa39d2331c5030f9d168e7e6839b17d648846a5448184ca2c6a1bdc5a318c21cbc2408c970b3614dc33184fb0fbe442410c837b2381198e2d18ac50b9a19ac10485a9134e26b42718bc28b47168c64b82090b3616742d487e90b461cbc64b84fb0412341a2d1c5a30b5216442d4859d0412240c50989c1054e19ac45545a3992e347c104865302560bf42d480770b46198c47f90191209198e153866313f6046c3c44663824230d433145a3992e347c2d48077041218e42cd88f7137a270c3358a690b451e263358ff68e5f1cbc3c48c608e5f1cbc2d4859d192e08242cd87890fd31e145b186588f13325c39791970d021f3c64b46b187f21ac2397c72f0f121cbc2d489af09b626b23c4cac50b5208244ed89a68e5f2d443978d1f192d1cbe5a885a90902325c104859b00ee1cbc153878907c6351c1b387e913ee24045df86628fd318e426d88ff133227a45d887e88e5f01dc32988f70e5e20f23c4c81f1ad519661bc89c1142619ac4fc45a391c632144784481992e1e241bb859b23fa14ec35585d90b4612042808c008903325c3c484810cb11e262d18a5b0f12167448e8c9706f2166c65089f917d62b024fcc6390bee0a9c3628bd5056d1e2664b859b0f122fac63047898b5216742d18a5b192e18e42cd8beb19421e242fb86c5131a469c4fc4ca18b36325c5f5859d04122c0a5f5d19d1f99276e32191ee903f19ac5d88ec917a1168e64b85a30b36176c40f8481041216742d480771856276c6a389f9120632844e049db8b5226d22d1c5a3061e325c10486530b36351c5a884990f0a275c3e782fd04321d1c33e839717d5196668f8b508b47353c64b859b0cb2276c2ed881f0b4519666a782091e9619626a7c209192e166c6a3d14d1a87082c1fd4d219e3e05346ed4d1d850e07442e087589a2b474c8e84d1389c62ee2688c4e9179d300660081f49a1f19ac5d884db17a134362818d078c9a0e6c24c87471315135e0da84d699f700c467cc49f2181339657f84db15e533761888737068532be3358b0487f719341fd456786fe159a258c12109613286153866299370bf428d81b6992f169c2d489e68a4b14dc5f34021804214946fa83bb1bf91aee35d88f2990b07a464246bb83d21aec642c3671fb531de095800694a717342ea8a52964f2c9c8f24c5f8c860a9c08f84e318bd31c61b987f298db0c4c5674c6986e247f2568cad1110930462e98c1098cf014402a8192916f1264001853710f2441c45b45a39186168c5ab4c618b5231824edc5a913b531962ce8b6296a316a45a8450d824604942864c2789422d7245bc8b718170dcc60548b78a6e166c7ed85531ec222da5f3c37f23f92f560f48c5c8acf140c2cd85d90ace47740918be6974f13fc34690ee96c717342e98ba68bd7047c2f547898cd62f52104c5a90412309a2c8c59d13f113de1a0852b0f1214c2104c59b0c9e14dc1048c6509ee15442c890ba89ef319410485370c9e000c2cd8b6309ee0e6c250813d09a52d8e3b0805916c51ef608391028413166c7ed8cb10cea14dc0018c6508aa0dbc3f382090b090e6665886810cf63f6c298852b079e1ef2104c209073131962d389e698c316744d84bdb80662f6a62ec5570ab618c48754a558b52167452a8a0a98af176c27b49db8b3a276a621c5490b0930ae3358a1897b700c400f910d0bb62f6a5a8c59d16a2282a613c59d1429164602590bd00de48842c848b78006) (ReplayFast.packedGroup 6 0x2896051848906f60a340f58c911eea289427286f1163528966488a250de22b6a512cc9108ea34aa50fc48911e6287c38b84791a62324a50fca31149e29646b584751a6125ce244837b0c72353c54e8aa112e60a3450f84e514492a8623a8f49154123ce0f588f29a9f0dec510ca211a9d35562e98aa69373324c37889bf09ca26e25aac37b0146265c32982fd1aaa2d5403386f1137135564cb848919261c5c5bc8cf09aa7049c60449418bb609d2051c4fb0f9e194c17e84fb062e1a34051830f159e18b40db91810971028e1bd8a5b123a028c4a04aaf954a11d45574d4f9916324a6a5c5cd0ba62ddc2728ba09a8f17342e98c829a87137c5d88a378de22bca4a0c6f115d5028e48e86f115be11d431c86f10b7e1a644a08a37052e0d9c0514d2b8de22b8a54ecaa709ca2a72690cffb0f51320e5628971189e2b9a525c63920be179a397c5d30baa320c52540b9850e02e2254c4a90e5d05b65f8816c9a2b194431b84d305b60002686c24517452dfe2718d0c8e5f2d7c5328b990e5e2dfa686cd130fd22eea683c5b117d63fe267cc5b7100608d435848238a86208c4124cf789d6138c5bf4cc58b6e155a3fec38306e6205424d8543019a45543fe4cad8b9a3cc2654c4e312f5307675a8d69042e3aa24e6c18d0326014405942e1939a0b825e6ca0f09ba27f2035c06b1925208e06687fd812203140678823217a1ff2523c0910ffb000c04687fc80d701ac12441e783ce18da4e8c091011a031460e47fd8352037c3fe41e783ce1f624e7c90713e2026c4d149cd85262732240c5a11799045e0288480802b045c00a49cd851a291a3cec6390f391e463c88dd70ae127264e689d1139e23c44e44ca19f9e3e1c7eb82152282400a4cbc5d50ba6265a4c3c193130e063264ec5d520dd32162f0874c985f01bc642807a92db11e423a896c91bf237c617455f8abe14c22bac0350aea0404268403b9a72013c0f780af0872032c1b1400f8076003a64bc28104fe3ec2647c2511d49321689482ea96d301ac6894919838e24624c3c053016524660de891892b32da44ac81c7130d320e2728a5892b32da44ac4c7d813633125a2c15502963612369c6d318fa094c6c0414f829e2d146bb4c7f9ab231fc81b83ad206931fe1d383b9207502ce059819298eb40bc0a58f26816702cc0648be498d333dc5dd4ba3a3ee09b244ec845045e22725a8cba316a13196690900e96d306fc0de8b688fdb04643f64c619e96195a62fc4c705dd277e33b8675000247944ef4c55942206fc48440d788de035a58dcb1b15b12f0e89983a115ef2f0c268424d849a0ea2541caf7150531060cc886b067e48a403e4199832e0664130912b063130d6298852b184b03e422f848c8803437c86080310801305e2f6847c878f41ac1e38fe6982706bc267417982f232720a7c14f02923a4a607cc13184a3ba2600c24523d52f566b082151ac52f0e06a821296f311e423a89ec96b712e4340855896ab13ac2738a0e813b321c04e46d38da638da5a8cb7908ee2e225a2c1431b1d05e60bc82171a292c6e23b8ada962f13ec4044b019b720e9c6db4af795ee36f41df8fb695ef0f141dc8db6952707fc68a48af915e320c6d4821b1eed22be7cd8a931ebd05160a2821b115d051675f81451e212a0e6df8fb9077a3f221e0c3c11b7d0ec66df8fc107623f224efc44319f90f1e2e0907887833ee41d58fc0804300844ef43bb87822a0c1e383bb1bb92a0e6f483bd203521d643a8a831952378a02dc05b1bc60eb46ef405b876a016a577c37f091116762ce9079200617fc8384aed93e20fe45034ae1845e1d32541cc8f074a37723cad0231f5e158c81945cb841a0bba1e0d02d1bc60f0480b45878b961e5452d4341868e0d04972832a893720945a244938a96204c1bf85010bb2126c69c80510b0e47cc05780cb01e64bcc2494a698c82092252fd193025929562e98ae6949b2b642728ae2948b04544eb4a05812227760468c1693830da403349a197621bb2487c091011a09ca42ac5b11a85210e32985b68f4f0a5444082748e2b16dc8a646cd8cd639022cbc5cd0dd912ee2ec8cad23b90c5e18b86cd097613ac27184e915ba2bc41948afc89771b3418b84e3177612ec18b84e909d61b342cb8329171d165e321837b0cae1ea43858855130912ee18b84e30d9a2eec366864306f6126428184bb0b2e2b12366c6cd062e138c579831709d213ac366837b0e2a13ec3e78ade8e2b32dc3358adb15c60de42e785eb0dda190457d46cd86f61a9633585cd0de10c5e4e08b05062e27041bd86430caa1ea4385890f15890c5e42189dd06f6190c32a87b30d9a1e9c38a87a90e3a1c2c4e08ac51b820dec4d086a51dfa0c5a4d0c9a1162e2742421c9c1158a0dec32186550f521c2c4e08d2b1776194c1bd86430caa1ea438582ff108527d67478a0493bb0dec32186550f521c2c4e089dd13ea291477e8ac493eb27044ee837b0c8619543d786970f521c2c5628d2b189a37045ad811503d2140c8cc854b06ce0de45aa89f51695290e2e68ffa947719ac31c85bc942706fc52149f98a6e2302352c6431b821a9410a8f529087370462681e9022a140c189919910860de48c08c4093eb01cc23a83cc93b73f1c4d649c186f607b633581ec933b0a5440181929333152c4bf894b824a048c41249298a96)) (q (ReplayFast.packedGroup 6 0xc8c16c913b08b2011c2a3867503ce374424e85828fff00943f885370f62176c187826d04ea08ec62d8887117e014c06587a106e621043f38cdb002348844608011067e00048b891ed125e01f23d0cf050489151e3468687229232f2286c2af0f410b7618885030d1a03444a4886b05a60b7416c913b0b6e1cbc2a38cc50c6214348ea45478cea0e0c2a381e68fe3194c36087b186f61e4652d85fc8e5f155431586868dab12644c58c310da91c5e8a480008dd330242ca84990dab0f5c5f146c78b6e34dc02991688d83176c187826d0b2f16dc8a682448b232c342aa445989fe16444294335866a0cf4175439998262f921abc3570d8d0d0617e81b6804b0d0401283990146140c1bd8459195e324c2cb8e7f0661165e542866317690e661a080a307320dec6578ce519250e66012831706f613fc1cc85db0b2d0e6652d8341195e0dec36086ed0c7e3d2c2d883988d83324c6a18ade84c71734131460b99ce31c22cbc80916c218ac20f823a8a43140c11d894b2331116601283170ca621ca20fc4ff0d1a2e9c2dc877d2372117c24683db04690d06321837b0c72195c3d5891d0b7a17341a043b18bb614ec41280ab12c10d062e98bac84c7174c591425b8d1a0c4432982fd0681081e1bc842483db04843f88ca30ca9037e30c8c9280db0dec6494025804a01b45798caf0146037c1bd8a8d0383048419840df995e028c1bd8639127e247c49a88f701be24342de86ed03d6381206fc939092e0fe406f8c3b1279037e2ed8537055a08ec499836709be2aac20f40a38b9a2952036c37b0c8600940368c11134101b61bd86430cae1ea43858207234e01b42e685d312e101b6103837b0c86195c3d4870b234e1eac51d898e804b00941bc842501460dec03681c109d2037a0e0c643038200941bc837b0cae1ea4385820703da190c32b87a90e163bf452d8a6b0dd9081e321837b158a322c2cb41c1804a0de421280a306f6278432b87a90f5e070435384590c161c2c1bc837b040e07b611d86311ca501b60128379084a028c1bd8653076208ec318862b0c4a46c429082630516196c3d487af0e161a9c12d86c100da07b45738d47090501b60368ae28d832a1c0698ac484b7196c3d786a70f521c2c34c86c10daa17343c8848304b625ba36acc830ba6120a360c25b13061e444c2469983da2b12290c02506f21094051837b0cb61ea43d781c10d4e1164290860b9376207c4e1452186f600941bc84250146196c3d481c10f5e1a9c22c870b1a8e289c12d890488b326ac56288f113610ec61bd83b1040e296c51088f314d6324a212c5b11fb50ec652d86390cb61ea41d8842511e628cc40f8a2e884b28743668ac48763264c36689c284c70bf413142078c86296c61586ec838326bc29089ec837303d413a40df8c722b8c5128afd084a195a036c81f15f90096012872f0bb6028c18b837b00da037c526830f0ca618e42e98aff09ca11dc03385bf159a1a6422c40df80da028c06f8d4b06f6190c32b8a4b0f51037e39780250ba60dec32186570f521b542ed8317061e037c23a80671865037e32981c080db1cbc2ed8317061e194c69b8383174643cc1b380a3091200941bd865b0f5e1a5c06f806d15c62b641d885cd15cd01b606f837b0cb61ebc34b872f0bb60c5c18786531a6e0e0c5d190f306ce028c24481b9004a081c03686e9076311e41e68cbf0442086c7ae406d80da17345bb406d86f6196c3d4870b1b821ebc34b86530bb634dc1b3848908f20f2c1e6838700da085c1d842078c86037c05191ef1741037e1bd865b0f521b5439785db062e0c3c01280a3040e1b042e987170cb61ebc35387a90daa194c23980df0516182a360c65315b611d436042078ba606e410386e980ce35aa103c6530e5e06e42ed8d3706f6196c3d485d30f5e1a5c3858367004a190c6e08475040e3c920dcc025062e1cbc18780a3037229fc5428a7d2112139423987a90daa176c1bd86530d83174c22c8cbe8373028c01283170e5e0c3c1bd86430cae1ea436a81b9153a176c1bd86531542174c0e044598516037a212c5cf1a4106e61bd86430cae1ebc34b80a3004a1cbc2ed86531a6e0d9c0dc892312da1ba20dcc1bf0371070644480df84ea09b404a829521e6109483e80de83730dec3218657014600943978317061e2a9c3d786a70f521b542ed837b0ca635545508cbf05162b1413a826d152e025414a90f3157a109406f83671a99009639780250ffe091c0518317065a0dec47e84e516f2196c40087af0f6226ec40388f7100a1a9c36085d31cb21f3430581b90382116474248fd80ce278c2e989b89003190c01282a70ffe01dc40091a511f920061bd86430cae1ea43d58639103e27d23ffc0a306f626fc4f686430cae1ea4290c81f14190096051872f048e0c5c196837b189226bc3ff8801135223d44d389ab0c8606e40e0865b0f621b0423985d3197e1484012472f8146287c4b9828b06f618e449d84e500ce1cbc56c8b1b21a91cbe27280670e5e1bc249dc0a309122d5450f8973016a0a2c1bd8a59149e28c4571893b15b607ac23a809b1c99293e32186570f521c2c77e8f99149d296654e8d55150a2a845994a1f86f6028c52d8b55143e353a512c6410c862bea4b9cb5501460dec52d8973143e2894527ca4f09ca019c3788a2c949f28c4378866d14cd) (q (ReplayFast.packedGroup 6 0x441bd8cf714b601ac32d87a90f5e1dac35380df0951002e069805b00160c4c09c83790f8a148209cc0d300160c4c2ed8011004a194c09c823b13a2189429d81c1027a091441280ab04e504e6069800b06260044012805b06fa0dbc4e887e70fe20dec32985ed060205b4286400b80b6034c331800b090502ce09e872680b7002c06980110ca61a3c02d80b30ca60094069800b00b6140c1bd87b10f8622d44c5865107060dcc091813e8167140c2ed83130b6e1cba02dc653001600441bd805b095a196c3d4876b123a176c6498b630c8202cc1b38d36816730443fc91ef0ba62e6a02dca5b123a324c32984d9169a02cc534884c8017034c27f800b0f9e194c01280d3001600441bd805b13a214841b98383093230245ae81ca80b7194c01280d3001600441bd8651052e2f74604859506e63a340918139039600ac06280cf10ae0c9c03d82a1091a31ac00087fd05ae0b8c02d8895101d072e1b98651027f1f9c4128cf88273194c1bd81e68017034c27f8011004a194c191800b06260dd409f836f06fa1f9c09c816d8ca2176c1e8816d06020bac39b832680170e7400880250ca61ec4005813f847614ec180813e8017034c3d883130022194c19184ff004a0df41ba800b0273395c4128e570c4a176c18081c102da072c09c83268017176c12383a307be0f6c1808f7d20523794005816d1f510c8e67b80d306f6194c3c885db1a6e176c18984ff21d2440c363819283cf16dc180902e83cb013c68640d381a600444f740d381a613ec3e780d30dd200920e0c30106690446315855881a704441bd84b301a504461bd811101a504fe1068651066a072c0d88326822330445ef8b6303da19042e991ef12e1035e30785f881a724743768641131a2b040e08bb880d7324c307806a816731a426f8c8680d719543d4891b149627045d84011804a00440f2806b0a6e10942d88455055a395c340867506de0de4327853706220dd441387e7096a0444059818c80d7004403583791e2a0792063c63112964752035c1e506f6034c035828b066e0e34063406b83ca01ac06983150bb62d84188837b04ea09b40f380bb045a2fc420f8b7f06f6196c45787a90f5e1c7435389c90efe26d2069c1e500d6176c09f80d705160dec063c7f114d209241f880d30f262b1460880c704c504fe38b8ba681af00440f2806b0bb60c441368c5b04ea02ac5f880250bda176c5b08651064608ec2aa836f1d1a0f441ed87e705e604fc0008637098a035a191c6510c662e041d8406b804a162419181e500220dec52d891d00d62524243877c8b13162414581e506f6296c3e4879114d20fc43c9458983ca21ac241c91d06f6296c03543358c6218ac64041e58b120a2c00881e506f2109419a837b0906151e2ed823b053218c429d84bd0a7a2582241ca5b0a8e1e643d484830cad16260f2801106f21644212833506f616243d486570b2f19046884591802207941bd83790cb61ea42c487b10bb608ec14c853b12c214f44eb4589802207941bc854703cf176c18781e704d9151e48e86390a8d0796008808103c9143681983f189c631a20f2c33503ca343c1bd850c83cb0dec0f28c1118462f7a0f2c3f103c9151e52d85e6866b004419483350102004219ac33506f62474286cb690967138c608439d923a296c1bd8b68866b004419487f083cf08ec29d824483cb17e464940818f7a341c22a922480230204012865300220e7418884b303ce176c69b8b5907060dcc0f2808d04ba1fcc017833489671df461285b8873b00440f382990ca6176c69b88bf061e00940f284b283cf004404080250ca612cc0f388b522760e7224ec49906e62d7416e439d8ca2126497292052136145409e86dd093a14dc286839d16b60e0c01a449d8b6e0e841b98c5c85bb0e0c1b9849a83cf12cc00884fb0d1a16242984011804a0dec32984b300220c440f385db04da09d4048926d015614841b987f30fce14ec14a82dd0912452424e859685bb176c188826d012214845b0841e83cf140c04080250ca6079c45a87c313160e0c1b98123093619d48a491811979079e0f382dc802312cc01286530a8e176c187826d04ea1b046588091110e14dc6a68ce706e622fc3f380cb19b633f400845478966020401286530a8e22d424c859105a714dc1698b5a8b23126436a85b70d0231742aa916b07062d744114547804a12cc6048595052e1ba4093802905a512ce67b808189660c442a3802506f6194c3f885030f62176c14c8d3701020e0c1b9914903ca023412e87e7066a04f42c887ff13f116462db8235067a164219ac3b1006a395c28685b683cb176c69b8299010209cc19a85b703c91ffe0008337036d1fc61bd87f08f9316243be44838c82120c5d444b38a8e00943e485370f620a6411d88bf01021ffc19ac5db061e09cc04885370476193c67383730fce258493691491972078c25983348fff1ec42ed830f0f9214dc11d8547053222fc3d082728fe324746498c111fc22f7a3e4c5470ca61ec42ed830f053234dc2db88bf03ca09ca241c483179d151e012837b0fe214dc3ff83110f62176c1368b6104ea08ec62d80ab052a1e841b9926d0fce3a3420f8489093b157440a833f06360fd418e83f70116066422387c885a7460429b8e8d197a302c89d850c83cf140c188864f0a6e03444a4886b05a6) (ReplayFast.packedGroup 6 0x20e4693810e84772c4c189886d020607741b08ac8840f19cc589831310da040c04786270c52189467582070fba08ec32e8377105e16da1b0cab317c9081e1038b13062621b4081808f00d60dc48728d2717c9081e3128ceb16260c4c436810303ba04b43ed81f10f82249a0eec1dd0922153c87281f103e60c4c589886d02060d8443341dd83ba12a418980ad040e12cc2c044918922077604980c5019e25240ee44918f2e0c4c2868b13020621b20eec1dd21ca0ddc24842b98c760ae21f1c5590cea18da1d3c5cd0ba62dda089c6310c66044a174c32505d21ba2128c251191d0c0e00e87b4850f20948fe420b98ce07d201bc51f003e0f8c0188033041600dc2f68303245215ec000835110360e9a01bc20b0a3e007c1f1803100660a1c65c80370a4d0a1e00f83e304160c74203828700c2147c019833f0b0a0fd41228453063e47ac07481d10b8244340cc82470eb1161600f803100660fbc293c81b09e20e9e1a283a707f9082e019820a8a3f007c1f180330416147c914921f24424284000451f8c56188c2038599190d0f8e14a807b019603dc88d89de86d718e48558c3285eb175484142ed8bee346437642578932192478a908b06e62f0c3a341f7851a07ac12b81f7225d087637f90a30a4d07f68569090839b28b4528891315262652035c1f303e200d2026c6250c66014c1764015a2460054113821f1f2900566e6821d1b69001605d8005009a03dc80781511dae200c00a8666809b001485e80491dae0544807401587b20e4c8078e65201a40243a0900a800b0054002804b00de146c85e80cb009a16cc32383d318c5013602590bd01ee146c2d983e2800b00142cd80150c8e198433d910e800b00542ae80bb009a16cc3f8880300fe1f6407a82df00d607340a887b11a0a39c40028f80839b30e40038ecf000a3aa2035cfb102a23ad2026c0150aba02ec6858e731f0601347fa80051f6641143e4814b05be3cb2026d1410ff900160e68005042a3efa00ac01500fe42f4026804b128d0056035864b002a02ec06281fd0cc219ec33e867f01ce064c2c2880283fb00542da81fc8327064c0c7810311d507f640187d90176200c39f406b802a02ec035914102fe0bda0fcd0d9099d05fe34581aa80d71f644348170802b01ac37b806b0d1202ec07d83930a5221dc2da87f1100601fc88a87d90196007c68d84cb05be102c5f98c7f11f625944ae8015181d01ae05d806b05ea1a2c0bf81f90fb221a43d28bf3218603ec79b898883f31a2c00d8ae5222905fe035868b025645041a186850b7501ae17b864b00d601247fe8127005e041464c406b85ee01ac46180bb0fb20b7c3ff80fb072600547728ee3000e3b7c28f874107723b841ec86c0802b05447388fb100c207f40fc803f02fe02140a8903f2072107438186b90d6a030482184cb0e7a40e463f903d06d60d2c00a47ff8b421ff682281511dcd01ae4aa806b037e2d9a360c6c112c51fce3f98b0b1dc91fce0a881551ad11fc603f91151006032400d81410fb31f640a1814b1dc91f6674581511e551f26822815502a2052c6f98ee715123cb23dec67f0cf60a745598cfe8f6305447f947a18b5e395a3cfcde709de36523c9c5d919d90e2631e83888f230e6c32687468eff13a427189f68e9b132426181da882b105485c8c508e6f20f4748472fa1fa234220ac447082a1c0221ec153087a053474142a591b205440aa82a48e3b052c78c8f1b1c6a1d0478b46e9968a219236ec80d115d0ba61748a3e8dab03ec79c41b9817606e403f465f8cf6197c2ad46c78bb242320a7d1ab029e1a8c113821d028635fa360c1bf037a2d1a02ec05d00c6377a349c37f23b9002e2a5800a8d1f19f45fc458980c2162232ac89d11d1193e0018093012232cc47446178f821f6a2fcc4b3095a2bd22c8c5ed080d13de27b87ca8b13074413f87588b0b0de406385528b03176c8c145218c6218ac29c80b28a1b453401a81f30fb902ce32887e7016600d227bc20d066913662ed81f3096b0e0c69b44b38bb614ec0f88558895b18c467387d8866b194419a44a986fe1482243c2b11a01120e1bc8af488cb2fd43cc445597b2340c5eb85350e99107e1bf84ba87e3306c30286170c1e1a4a1efc5d517fa420a1edcb3d018d0ec62a9855500b216121cec50522a10e0631d863d156d0dd61b883810fcd0946003825104a63b1a19ac2b122e50cc62448ef8865b19ec3418346864f140c0928a2323a90c8e2708c8885d7046473e8fe90496401a169c4db156d0a8e048808d04e10a8607b8442840f02b418985051626081c0c7421989c63d6a103c1032205079e93e8bef031907960d787d483bf139464941cb83ca460a0e0c031184d05b610c895082d3437c0008469196a19cc33b81b50a6219e48ad833709ee000c31784cb0c460cac17780190f3e08d41ea8ccf0b0216da09fc49916e904e62328cfc81bf16c45f540d38b622b42052c1a302d1020632688b680d70cb45ab405b855e20fa029c1df05e5009615382a9136d004632980250022002c02d80530a6e339c11d83730bb627443f382ad1cae27e409b87a72239014e005853700b608ec2ed82ad002204dc782918300a61e845d1826d014a0a8a02dc00b00b6081c008837b004a002c02d8a5b0f62247414e849905a622d460481150662218a02dc00b0102))))) (q (q (q (ReplayFast.packedGroup 6 0x199a00ac0a901b2014c861867f0cf61a2c32483d30a92030400a84d1053a128407640d980a6430c33f867d0cf61a2c33380d90152041c2a98631217e14ec895857901b9041e05481e90c92254460c90c30d16247433d80530cfe19f41b383770a9203042688495094203b44c38997022a16f4878876d057a12bc55b40ed940a315a060c395218619fc339867b0d16192433384c7018102a602990c30cf61a2c333855b01522f841be863101bb0bdc383867081b3430c34586f71185014e02984cb01b2015402582a481b3199c32490c30d1619ec339867f072a130c02980c1072e19f437b80dd01b200f408190d90e7622b206cd0c30d16199c029867b0c9219cc33f8395098603042a9874d09961bdc06c909a81d30d6435140dda18619cc029874d03e9036606681af022600d2060c37d0a9218dc84b82f7140a1f9a029c4cb07360e5c861867f0cf6192434586f70ab602a45f086ab07a618cc02990d9196a22fc3de82452306083417982e880a70f4486186730cf61a2c33384c90986132c1e783d31ff211a4060837901b22f8417b8633196a014a06cc5490e5d03061e890c30cfe19f426484c3099606340d7909a815314ec5f0409f886a0b14565406388ba496a01ec12b024e041c25c400f801e03a46d9803d1e1e050c39d8eb2807b00f475981511f5100f60748db30db6003e076800f02b23e8a007c0ef1caa3ea4007810f1f4e018c7d0803d0826105c37f8fa4807b043c7d384491f5205ac35d87670eca46b435b875d01de00f472a406381de395408787411f4d00f606c80c901ba04c404f400f821e3e9c7d5800f0a323ea2007cfab02b23e8c0078e55010a018c0878fa7089605ac06c80cb007a03043b180a8807b00f40878fa7089605ac0748db301ea3e4c13b8f8d02c61d9c3b291ad0d6e05ec0d38fa482f7043c7d3817b086245747ac417b8826107445983551f41058e0b5810f1f4e036406580a988f6104c20b8cfd1f4900f67d7816302f5003e0ac8fa31f5600f47d58fa5069e06740788f9300c6043c7d3844b02d603640078f8d10161cc2007cfa501e203bc0878fa7015249cc6d98895001e3d62054c34f021e3e9c225816b191900f60788f93021e3e9c225816b01b200f435686b322b21a44054847b0bfe0d2420988b31f5d00f60878fa7089605ac06c80cb007a11ec2098cfc815305ac0878fa708960e2a01ec063021e3e9c225816b0ece1d8c8d6803d1982030201ec0f11f2603bc6d9810f1f4e032c13e8faf007a102c1a4923d0dcd00f60788f9304ee3e340778db3021e3e9c054842d04be3e8444a803c82b305640bdcf9301ea03b20acc10f1f4e17fc3018faf02b23eb20b5c10f1f4e3ea41e283b9075a0f0c6d98fa11f463eb407a816b1f2617fc7d7413182623aca0b1c10f0bfe3e9a0acc0cb0ed104c60bb817b02623d12087c0f701db36cc074c1551f51038e0c8822d122d02e6259914d0b6a3c12055c0ab04e9025e43e895f02362a7a03cc8ff023626b203ac9790b261fa42f4405f8fce0bc2021c62b0206176c02187971cae154c1bb805f0e3610cc14a833f07ee180c11a405f8cf2017c56a916080bf18ac311823500be0fbc86f842725e613c41fb8467075e163c643840680bf00044628cd3036d010e021805f03e2091202fc04324da040c0d685c70cf218bc31586230c5a104c2ed824707c60ddc1b887a71e0e0c6c18e806100be09d41648cb90082109c9758c6f07ee101c0d180b880bf49b418e80610122104c0dd80a90866097400083f507ee0cfc22380ed04f217fc203884f0f0e0d44202834f0b16068c61440438c5633ac33c81030bb6091c0218273163a058c0dd84331102000465c831f07ea0c6c0ac8199062a31cc04b81cf058620d418c85c10506017c3ac40438cf219dc2ed854f22fa010c03a82710a5e4b2c2214075815218ac6758075217a066203ac1030e36176c3158ceb008602a4123807501c619dc2a7843921be0fbc03c80e9235242f419f8f07063e09041fb815909e20c7418284490e6503a6978806f080d01e638d827b0cee153c21c90df035a171c03c85df067e336466f8cd7058e3354037806306960e9482c8ca524f60e3a071c6770a9e10e486f871b035a171c850856f0d3e272c0718cd919be1e2466b8ca50ada03ac2be40e38ade01e685e807880eb1c6c89c841100023c1c18f833f07ea46740cb80e9080e1a7c2e084530b120c72021c5db0cee153c8be8103035a171c20980c901aa065402180311a7244f4979871b036a1eec21c8411233a0d1418f833f063210141fa8407113e272c03a80e900be4a5461440438bb619dc2a7917d03e218ac67581030cf2188c316824700d6010c38d80e30872043c1ad8347068647b426b40e3832a0354064862b0c5a44e4208836500020fd418f833f070e35440da87bb233a10340748d2301c6347418e410f8a9e1c6c06a80c90cee45f421c835b10ee043c0ee87bb040e3c1c18f833f048210141fb832f1621081e06490bc83bb4b34087c6230c5a1352021c54f0cee040c20985db0a5e110c8ce83ef0822101c16484f1068a3c1c18f806308ae010c1418caa82070c4c05681dd162621b4081810f04620e748a2913f01aa277c1228616821f2c4c189886d0206043c0968d3b11a1043e103867316260c4c4368103011e08ec035837121ca) (ReplayFast.packedGroup 6 0x7d43f381db05de131c1f5874907d1004e01980151bd2014c1fd802300ba003c15f83a303ae49cc27b8e6f203600e4587926b12861ab43578ff1204e459c3108279040a0804009836d0826102465d80a08067016c0298015180e01740db8651004601a400e8033229a076c02f9205098e1eec07c83ea80d30174029833507f6008c03481f30a42315a034c05307f6017427b901b002a301c01181f5240a01542f989d71db640cc63484a7205d016e029802300ba0cd4328919b05de315c157805b03ea1a04341805504161f3c1ac8eda80bb014c00782bf002a023c0488083011a024c0018e6f1bd23f748138f5101b609fc02e80691e4e40cc0cf80ff129d02563a98b0e80bb005402983fb00ba003c04880031fba09fc6f4808d1cde036c0478f510126409c030800500d2028432784cb205e40c427480a480d3033c02983fb0be501760498003019e024447085f31965014e011801507460754029855d0736215415f805d00d2023c048808d0126000c7378de91fba409c8108f5101b646fc2278745235a433c3948f2705ca40440d08d9680d3014c29b802303aa215400a81b7220e0e6c3e580df07cd014e5f6802280931a7456940238d560044002802300a6156c34087cf13fa18ec50b85a317ae178429a80491346461457089d280a7001435580110046168c5eb804906f227f44f88367142e178429a8a0701b22bb424b8725012a273c3f281570f1e1db4257811502e1008e2d186ab0022001408c8015004617b406040238d5600440028bc717ae0124034801525ca48142f9847d108e008c33d86810f9e14c41c085a100a5030606080e91c1e08847c440e9844e088c6d640c1a00e37641128f7a809300143558011002a45344468e5706ce0de4299853717ae08340608095009203668c28a1713e22bb42f084230b8503062ed914d026e395c29b820d002214cc8c28273045a01244fe863b142e32145eb40498232305a00ac005002a1aac008804900d30244046806900eb176c45d4069800602340488bff03522112024c04900ea0df41e98015000a069407a82fd0602039c034867b0d021a0c8dc8343226207e203ac0150ab61a043e786ab111a00140088425230a338c08c84548093005402480750aae10944494075809202ec00a86ab002200141ee837d034a03d403784f300ea19ec340832d0a620b847f68f6d1faa093472f40758aaa32c41198521041d01be09b8940809302ec00a86ab002200141fd806f217a06942ab855b111a1a043e78049053e3dfc4fe89a31366047c11f825080df2f5c06580f701ea17bc7bf80dd13e20f4c204841880a7296c2df869d18360ea41ef8a1715da1f9200ac053009642f4062882501b2154c34087cf0d0619ec62b825f050e296c03783fb019617bc07b807101760014074853103260054320859d1a1e30cc3bf4015823201d400a907480eb0ea4175807508ee0302074c053009642f4062882501b2154c34087cf0cf601bc1fd80cb0bde03dc038800517ae14c407640d980a6012c85e80c5104a315c06580c900e202ec03783fb000a0e8c1e9837706f21f2c0eb910310960b9c06c8bd706f622642c98ef502de164c7818ecb1da63b0c74f81970521036652d90bd109603dc06480bb1f8a2f9448e80d90c82196206cc171023225e406c8d8301d1014e03783fb0096001402983d301ce041c08690bd05fe212c06e410d80960f4c073831717ad041e025805307a6039c00290bd00e20bf488d80bc81db09242ce40e98b42241a073c029005e1d3a06cc0d920ce3c0c0868e7c81bb028400740d99f9641d42b69060814302843ca40c18902283a03ac5a113e1014e0378053066a00c41fd804b000a02ec85e8071019603dc46781370bb609c422d822d081602a434785ef0f9e425401e8075023225e476e407586f601d476d40a981760c5c5eb800f083227c40ff8ae880a700c4014806f009600140298651027a1f9c17980bb00e20c040178245066631644674053800a0bf200ac5ed06f62f5c08c85a1139e2f3473d4005a186199c324868b000a0054201813d05ed005600290c30ce619ec32486670dee014c11980a900de0fa400a87cb099e0b7c60140a9a21e224c2aa40538dee19244a890c300a623ac34580bb01ce27ba034c55b0aaa0df40d280c51049014e00290c30ce619ec32489510dee0054692855511a200141f586f707d20ddc32490c30cf619cc00a837d0d1619fc69280ed15961f044a880e701d2315200ac3e906fa0ddc1f5845f091e03140fc87cb104a13140ed8554800b014c861867f0cf619243458667000a0c5400a84d10d9e42fc25085550aa603b41be82f721b60bca00ac0c1098e430c33f86730cf61a2c324866705be04f416b86370a7600540488019018a277485e829b03ea291a00ac53b0cce430c02983950dee19244a8867f0cfa19cc34587cb0cbe03744f2806b11a20a7407488c2800b01a400a864912a204ac00287f280d3430c345801501b219ec029864912a2199c33f832505b60b6409584d1217e12842a980ed07a60a740a74015a18619ec86f80530cfe19f4339864912a21a2c0548015064a07ec06e841b0e5e441c03480ed139900560548053218619fc33e86730cf61924060870700b603742a991070512005206ec631217e14ec338912b0af10306861868b05ee)) (q (ReplayFast.packedGroup 6 0x5c623181710f8e0e8489980d502fe04ac1098f8482ff3adc6b18ebf1d7a3aec760814d0a323a0c20a886909de3a5a0b8c3d702c3358c0aa8ebe82a7150c46b410fa302200c260404181720102061c161115d010602086f321f6095c0b8815302fe122408781ab1772047c06141ab88f221ea061c4dd018601cc5c6417f849e0c4427f868b0efa05c437985b90a22123407c81ab03ce08c487d8211133a192433081fd0a9a1b72087cb9f021e12245db847500e6047c08e80c282e31bcc01bc68b062200dc316817482a71a2c18890fb01722b9432486610b362a8c0398257156213841108175155211d41b483cd0e961dac3fc8ab881731a2c82540ab933a1a0401c40418de6157487d864904ae0104055803702a634bc3a380b92266084c268403786221a2c0ba8505006d054e87d855d0c9208c48d88153107a134c268863723fe44ca0a9c24f21f621a40b880bb02a605fc89888cf046d06560a888ae82a74b9407882248133054c04c40ab8de601042ae849f01721a2c32483110c5a05d425086350c6243ec12b80ab0e5e1ac484c855917ca47a2055c55d093e02e405584a1113202ec15240b98d16035497283a119b902ae250868b21f6131c0a092e519b90106055824f066e43ec2ae8257020602e410783110bb600e40ca85ed036201cc08e8e0d1b7e07fc02041b18aba1a2c87d8adf190e07fc1068fd08157157408190fb04ae02e41888c5b0362176c24f84a100d602ac01a41b18aba1a2c3248661046243ec12b81030172083c18885db007208cc268823b036205fa11dc2130282042c31b8545046f22bc0a8816484670c442ae868b0c92198411881030bb600e40ca848921f6095c05c820f04660354234846d213643043a3810b21d218dc155854515be321c457816503fe054c6e14233996a06aa118c62d0cee00da0cad0fb129216e4288887f0a2620840ca42279d7a001c75c882d1d6d089643482130282255c0b84037849e43ec01b86230622100400081e72285088e080877321f9088633b899d07f9082e324820a84370c4487d84ff0efa063407d8869054908360d5820d02a24504762420d82aa370a105cf150932422c1e880fe83a343ec10841a187822c041df83b51f6905f69268b36828b457c40b814482c3059421e8161028e1f4a0b2cb3b17aa088410d8ea282c310f463c414393ce0a3452040ff89321d1a07ec71d1e3a050c76840e19232284c48840db8726200c4ea40c39c0e200c77c4093823e0ae2048c569166d020e696892a807f40bc15f808f012202340498f551fce39e401f8f3f05be0b6c7e79045223e07440d080831dfe03f40be80c302ca0f1c36b91f9014a157441b4083a05e00fc79f82d701223f9c16f82db192e023c88f808d1cf200a469e82bf01061cd4468850309321ce440a40839f9e3e1c65086e1164100fe0468e7901223f9c0478f55005240bc15f872901fe1b2c8e29165007e3bfc04182d9208a447c3c58281164205dc94e8f868107023c7aa87290da244dc36586b7238a067c07f809320d6023473c80911fce0314041802b1f9e09fc1608ca10dbe1cec1238e0b046e036c37283f3231900fe15f808f1eaa1ca436891370d961adc07f809320d6023473c80911fce40bc0be803f01c20584838911f05b23f3c3758837069e0d342ae90652152415a103c553220e19441d88357006900f61bf84930e0a015401e4205867e010c14e42038c2a08061048656807b00f426041fb83d60aea08ec4e709c22eda03cc079023a047c47a41f980ae049c2a190fc83bb13ec3168af5194e30c48c090dd151d075e4c5867d0ac9073e27f8c6c837705b478a819704ad06e60f481150a9600420d6c705002106a63648c4c81cf006c07341a786f217e20d2c5371125068e29f85f0833b14dc3d0404b809630ba0cbc3790939065662080d0827f0a5c09f41738c0205ca0c9c5d51261034e06984248323125c4f3805f09c2055c3bb417b8b5e3f6a0b7c98b0cfa430a0b5c5cf02c718e417640438ce6010a058c535016105662e68c3c829f0dbc3b0413184061b1a096c7970a19046e14a807f23020a82089c28d03d61cac797410f800a2e12086c3010b95041e4bf8010800b16d400240f583fe18141f8879b0c1a1b62076c121057103a616b82fc81c713ec29540d980aa1eda060c0ad221a1f1a056c7c721520d7c2ac40a78a721562052c0cf0be902862eb85bc813f2f9c1bf8813018d02564bc8c7680d3047408d8a8080bf063c2c180f3013d017624280a680b73ab476082171ae9014e2828313015a038c09640418dc62c0a01cc51b037100ce147822f0ba219ac31c837b0f3a1ee42fb90930dda2b342f185e523be1a5436186110c2a172412c830d0082451a009c5cd0baa29ba007c05307f6008c00a8005066a06dc007805d0072004c1048bdb17ae158c034805f1366016c7348033006a01544eb8007023e27f202fc01300a6003c00283fb04122f5c2b18561002a087c02f406980a60cd4011805d00262f6c035825e80b7014c00a83fb00260824002800f17ae158c2b0805b00bf377c6f583970be5016e0098053001e00141fd820917ae158415f83a3012a17b47ef40338ca2076462f81da802700e4029800f057e00541d18de90066004c73780951fb900e600a81b700a6008c02e83350ca201444128c57221a) (q (ReplayFast.packedGroup 6 0x340b48d48801b00340e08651006200a400d802f0aea04f4201846900fe04ac15888cf0aa227e409b9161196a19cc53891ba80ff12841588031227a3522006c01b222a04f40188029005e19442018575107a0032037c375188501a660f802280c317dc79a86c505520af44e981eb1479017e7f08a6080b719441cd80d30b62347c073836f06fa068c00a90cb0f963fe4062848e808b46140818ea0808319342fd4037800e0bf2013c4fd14c6176408d4007800e00dc0138041008a28e44ff868b0c9219842da89e70b5e010487d8045147201e4484805b09fa138402f81bf1401017e0d489c680b7279c2708c470bb243ec167811b1ae6009425883bd07563be40608ef0808b32dc09540418082145c34586490cc216d44f3848909ce11e4698804480a3016c0d84045a1f601dc4e386fd1211010634586490cc201042da8a1113fe192414b8c0903ba07e2020c4a30256047c34586490cc243ec2da89e709c2311402089bb00ee4102020c4e1094611d41b48ef91dda03ec8de90e90355009e01b80070082009c022811f21f61a2c3248661142216e410d851304261df407d8a8f174e16e4284868b09fe1af410d83110b6a3c342a689e7032230d402f84e11336060c3694045a1f61a2c02286490cc22edc4de89e90436174c61590b2808b1924330820b0b5e095a020c68b0c9219842da868b0c92198400390fb008216bc12b89fe80830c4400389e709ce088401b868b02ea010487d89bb10de27aa020c11f0946279c27385170d161924330859b21f6104c239836919121dbc34b83cb070e33ec0208385066101064f384130a2e12248644037800e26d2013c68b0c9219842da85af006d001e05c8006801b0c0c09390fd21be05a460040078de6010434590fb0c921984003811503a2003428d854f13aa164c04b845103fe0c7454181a108ba1f1c88685e9008a17844258fd11b860efc7dd400d822a003401380f106b2262c21b89d4804f003408a868b0c92198487d8051004e262c4ea8437019205040858060804f01440e8800d017622bc01390fb0b26025c03784e100d224da037c1330d161924330824f017604dc2cd81ff0c8a0c741a1831522620b2c250810b0e3218dc34d85330ae6150c1c381a080a3003405d81d100fd009e00680bb03a2065487d80f1016a02bc438801b0e6e4b940a0400d822a00344cf82a5001a43ec0288649004e093c4cf8337022a1a2c324866121f64b94902814100621284030913d0742025c31b85410a860cf415580f90211014600685db00a2258434586490cc243ec01784b30f4a050406a87bf1a120d62028c115133e0a92006c06f03a2045400680510186332c88a407f822a030a028c00d03a243ec08a91cb00a100360e881150d16192433090fb001a009c02881150c92006c88a88af00c2026448540618942054c4ea40518282032403f8236804f18d408591ff00c24302006c1150c9200344858e4f028e19a2006c49913aa134c18584d0800f43ec108868b0c92198402090fb02c2009c0d8800d060e001c0568051218205c4269405180a21c6c87d86490362128405b830f015e03240d540b7849e1a2c05b9131068502de87d864903620a92056c00721f619240d8800d02ca02b4860863102ca093c19d83070d1603c414f8acf0bb610dc2ac40ad81e2023487d864903620c1c345801b0942100c8fa80af099a04ec2ee856b0ff61e041558c871af205547804007a1f6093c32481b1001a0c1c00380b7067602b42ed829904e634cc86081ab0932035402280e502f2346c60940e5854a06cc294896b2366047466840ada1f6093c32481b1001a0c1c00380b706761a2c330920525ca06ac00d84a1080602b426688690a8615040bc833d060e0d8c28a81310a460aac607895c816f43ec1278c3f0c9206c467d868b0cc21514056806b25ca06aa056c4a121c5001e87d8649036200340b280ad099e133431a8006815b192487d81b1015a233c3d282a4815b1a2c87d8137068606d419540078c921a2c33090fb049e06c418387710a9e12840038869098a050489880d506860c3c2c6823d114a17cc1558c87039a3b541258ecc801b267c8c0829500fe445428d800d0192006c0a080fd042a3aac0a58e80804f192402090fb00b605fc013405b87ae04ac1d0913309322bda013c041004e058432490fb13aa0a9426384cb016e04dc02d90fb0d16198405b80ad08c60c1c072802f021618dc2a2858081cb1a2c87d814101aa0114567843b0a52141a05bc307016e050406a835d074102de01888cf074248140b240ad8192032c0af814080b743ec12780ad098e009c231868b0c92198402d80af016e07bc07888cd03f902b600d801f00c3445c0a0405b849e118c26384cb060e009c4ea80610d161924330813703fa0cdc38d826900b63074056833d050a17b429485070826039410b8073190e3aba072cd731ade35c408e80e483fb0c1c0b28343226205c60858770804f1a2c324866121f61efc1a980cf01aa11a40b88307004e06ae0a082a4804f1284268810b004d05c618180570ae90586324804102e2460418e81ab06a6058411191c282c346040b041aba302192487d81fc82e3192402090fb02e206ac0fec161036303fc09541ab933e0a54401851b001a3ac4003822704a63a8a0b8c17102ff01fc88a80cb12e9) (ReplayFast.packedGroup 6 0x1c2c047809983d215a459a408f8a6e28240138bcb0b5a022432d87a90746004408384bb17660d9c08f842905f23d3a013c00716ca009c2d7864701170ffc045402794122f142d280270bb2176c5ce8bc914da11d42f0828d0c121e643c682551669009e0038abb16ca28241498073178a169404481c717821a24047847108ea2e7401384fd040a1a1c6ea829d2622099c215408f96ca2824149863d011e2474566408f8b9a2f22045c1c71781022650483a311aa431c27584e717662f2c5e080070d1213ec24c8ccf0b2a0a5c5b2904b196e0dcc5e2821d05262cd41668af90fce02e40cb40878c9a2212042c5e1142d01fe3c9801080f713fc34691c903ca1162029c11500a501d6556892d013628a2031c14b02aa3642023d12b01ce0e6201ac8611142021c0448cc90e461afc0f081e9006a021c04581ad11a613e44654035806a22c40de87f711de011c03188491142021c04488611b4a2072031c10311ba231c476808b010a25143ad869523be174c04380890b9218744504047808e0c4c03a85c7227e09142e3912b011602246298cc70a1e1c4466640478d12022c0428089008e171c91b8c15198e44e4388852c808f00d4210807b00c643fc03f8047030a44ac15283e10ded011e85b808f008e1d24565801f07ca021c0458188811f23940438085011238f428e84f3197638ec724856d0ac2390c1ea8e4680ff13fc79c407b8d1220ac031c86100ea01ec08f8063110613844a9888e80f70214044807f115220c403d888a80ff13fc344898b052e061c0c285312146147203dccc90e42062c0c94075884243fa031c71f199100d600388ee8033006427a402182fa2afa000c499211604dc025850300421264193807b00ea003c00082ff062e0c94583900f02aa376a000c49910b20dcc007807f0042140c16a891d093200040918075026e0c9c0258035011e1d1c19c81e314be176c8a68f0d00222d041368063008a2d4417e828b19de2b32047c64d093204dc01083270246003c03f8035009601d438a407f893203344a48c03026a193484d407b80f603bc0c740018042012c0078499186e188c3a384010002446c137832523b6462c268831904c205a43c38cb5033e0cfc03e838c80eb140c00784990c92262c003874700ea0c9463d40759e2a140c4c5800f093219243a38353024601fc3838339033a06ea010c503001e126404788690d520494091818300ea192478a84d30fbe0d4c03f8035067219ec01040758d52060c0918125011e012c007849901320274326883b014a42d40db88c1056607640f18074814b003c04c809d014a0c5c19280a9160e33a2054c08f0d520494091883b0c9a060c007849911820acc0ec826a814b48d405e409d8d52012c40180a5015e02640078869009602a404e40af852e1aa4091804b114a2f92054c04b014a16dc04c83ba813b17b404e40a5801e21a4047804b107a1c543054099801e0bf203fc137159d01c67918de3029a40a2026c2fd2059012e1bc804a805300ac0148098809701344ea804b00aa3c543c2800f09320f5c433810100e201fc204914a80ff1f0c33e8b3905fe312c2f58cc30f8619f459c82ff0f0a02a2038c04b13aa126402a88670202013400787c30cfa2ce417f8c4b01ee1bea026c007009a1f0c00782fd0d1d01364ea804b00aa003c24c807100fe001c17e804c80ff2754025807100aa1f0c33e800f09322ce417f804d90ce0404625404b8f8619f4007804b16721e1478a829700fe012e0258f150f0a151a025c1370f861a0478a878513aa19f40078275110e14f406482131896012c00382fd1895012e59c82fe807f012c0db40318a3608d2010c1e31175003e060804d001e176c09b890f006204f416e8020806300fc0608815009a20f2010c0b51a6d003e01f80c1102a152414b854503e6013400785390a7612646a485db016a04dc28d80af014a28e4059806b2196232406280030fae0a8c2458021051630340188c870f3902ce3288173090d02be2a485db0a06031c3d682a2814b013401f80c1102a1cd441e404d807e030440a84991a9219444eb83791e2a029439a813f009902961bc8f1513ae1e1401f80c1102a14ec2ed81370395003e01f80c1102a14ec2ed8137014a1e144eb83791e2a02bc00740a58ca200fc24c80c11a921c9c09e88150a7614e405a85b709b202cc0d288c911ce029406e40c18cee1f3c3158ce7008619cc2ed803f026e12645a184b906e63a3400080c30182345416d839f122a05a465a81b50546458c3f0855e8187000424c80b9018306dc889807a8173000431580c0816b00fc24c80b506fe0dcc1bc80b90ce618ac2b2904b1d1a0004060cd1505b61bba05cc5db016a00fc09b8499102a35242a4890f032d02de0068126816b00fc328813709321f0c78a90f713aa1a0433e86770cc2205418180af8a8a072a01fc633056200fc6738f15024e2752046cf15024d00fe158862f007e023416e403f815e0ac424c803f0d4230244148126807f0ac4157862f026e176c16e83792306000c2a7803f140a43ec44888b511b606fc3fa40af8c66339a056c2b1072244045f24099806a1f140934097957e1d0c0df892080ff00444ac4031971206fc4b4401b827a0ac4017865102190036006837902550036250813d056200c400d8029005e194420185750382)))) (q (q (ReplayFast.packedGroup 6 0x153c2db8875003227e431a84bc803307c400c850b095a15fa054c48906f600cc6f4902d078a01fa01ec0130a0200f203fc0c503d202cc1bd865b0f521c2c64f80c3195e028c376405d983e07d42db81d9105d004e0008013006601742758a2b155e23e44da405d8026296c062837b0151004e1bf85d9018a07a43298033062e004c5d3805d038a0d02009c1030ace004c55f8fc315fd004e009891d03bd004e03f84e50025034e53085e6818f00cc26f8a61146d031600880c50ef6210c34940c5802217641bd8653006634dc1b380c5018e19ac26f865b0e261ea2063caf300660dec32980110bb234dc1b386a5018b2b145dd837b1d12195c3d4876b0645030e30a8643056e2a32060c4eb006501be037803281570c4c05540bf8b3e00ca05ec4e7006502e623a803281430dec05040ad8b9a011a045c37b0171021e2ed8b17186e069c64d406f8b3e169c5eb4067976e047c55f4059877200ce01980bf01161bdc2d78b8c8067019c05f808b00de00cc87d8b48806701bc019808b00ce02f40ad910f0b5e14dc21788a700b214948b58b2f0912216c1fb8499104d01be0e3808b157e02fc5c28033017a10bc887837f03d22dcc2e982bb166d00ce05f8b8d00ce022c05e910f018201bc46780bd0116443c0f4815b0c9600fc29b85af085e279c019829d183e425c1448c0680df02f4045910f00ce14dc0f4815b0c96030401f910711a2199433f867d085e01642d781f1140a00cc1d8806f0c6a1d7c04380ad05c606340e440c18116412c33f867d0ce6019c4f380bd221e146c21780590a6e16bc0ad864b220e23440608d490fde1d54144812d1172050c14e814481830abc58c8a05040d019e045800700ce030404580bd221e07a45848a95057617345a54067954a2e2c0e1896b01862b7c15380c1017a022c0338229221d030e2e98a5302062dea060cb8d017f2a945c785cd017e2b7c033897d0d3615c44f340bf971e15740458aa50c7a279c64385a10b9a290c3cc8607052643ec5a740bd8d021a0c33a867b159e279c5c78aa5163e07dc52b40b39e922afa045cb910c72019c1bd80bd0116179c37887a9002a2c12045cb910166022c05e83a7006a2d2c08181bd12cd02e67e181b90aed02ce5c8808b172218e403380bd170e02fc56e80150f52179c1d3810312ce02cc05c40bf958a0dec03386f11f8615dc1d381e9022a040c2a5896701662df205ec37b0c72019c2e68a430dda1ea4321801515bd02e60078b7c816b00d434681cf10d6045c01c40b386f6136c6cd8698815f0dec34c405f802a1ea43b5820900be324c30c8d171761029e0f485e717be15a413140878a6e021c3af85528123024455f40a18ba6029203fcbdf193e32b2035c01518c101a62ea81fa808f3cd430f86f880870dcc053403589fa010c78640338a3646042ac400b802a1ea431c85e70cda002a00ac0150066003c19481ad03d2011c52b80351549011e10484eb0cb500d6100860f0c7202bc1684033802a003c104803314e606b42ea81e9014a2afa019c2090cb613940198015001e08043078639196e06b402d8b7b03d2295c0508aa48067082432d85970401005610086410412196c68982090cb633dc1cd8033026e00542ed853700fe039c0a78a0500d500ce1048e9b0402190432d80331a260824100860f0c2a005432d80a503d218e42de90f101322b3429b807f006a137c1e28a65022627fa01aca571e5e279a019c2091d3618e4100860f0b7e1a9c00a82bf14562a6c42f8ac502ce327484080330bca066c22680eb064202fc01a4015802a082410c865a802b082432d82010c8218fc05a8cf71a260e6c02380150b6214dc069802306fa01a40d182350aa2081a00ac5b10029011e10482010c82196c6898cf700760e6c1c680b3195205740958359008e3a6205ac2090cb602cc10482010c82196c6898cf7061e1a3430980b501be1df205accf7007618e42718bbb12f617343ab88bd0a122e648478dce814302bc05040b389c62cb201fc62f007e3252057d0f10f56080c15b40a983d202960b1860f0c36476201ac03524a902764ec8b3681372eac52e822f1649026695d8a4905262692045caa500ce279c52b81eb0baa0daa044d01b1156408201cc5db00861c5a013c6d50d0a00e2005c0271796002c5c180890de62d92044c0271796192c0058b830b6a022a01dc0271796002c0028b82804f2aec01d898100162e0c013837b01122ecc522802706f63f0c57c800b17060af436287b30cae1904598805b178900ee013837b0075009e013904f14d900ee0138a6d00762cc432b87a90e161eac2ea8639056e186c2de403b804e29b42ea800b17062f0401d8663176500ee26d85fc804f009c2d48a08804f009c5d9803b02062604047c4e303d902260908d9b057a10fc5fb403b802207a45ce891d02d62f22013c00b00962e0a005ca09004e2f2c2d680890cb61ea4385800b007607a46e08aba8077002c5048027179616b4044865b0f521c2c0088abb1dfa29b40818c4f1301002e5048027179616b40448af9011e2aec04c80110bb2026c4c081ed1766041c005837f0a0214e4007803a8137009c5e580990022023c5e28a090b5a022432d87af0d4e040c53691cd05e9026655d8a09004e2f2c2d680890cb61ea43858098811f2aec5048027179616b4044865b0f52) (q (ReplayFast.packedGroup 6 0x42401285350cda176c2f680f7003a171402480d6805f04b42ed830f012a243c0d3803b00f600e401a8109006e0a2c02285f3003a03dc03680d701221684303863b08c90076187802519fa03dc1fc8ef703960074017812e812b00dc00881e9057a00d401d80f7004a0424387869d0162029a03dc0370a2201ec065812d08fe1bec06781a7007204ac01d80351b1602545f68025088a091c28b80f70bda3bec7628d7902763bbc2a7836f01e6103c10f8ef707f201b209dc41d102225dc380407b825a11fc01a85ed027614e4207807a827711fc2ed855917c20dbc207846e825b04242db80bf01e7176c01c803701ee17b46a28b1702563c0a01bc7d1006e001c07d40378b720454188868d006e0d0c44b877d09fe0c440c681af0d1a1af42768ba723e21d4201bc8970efa03cc34684ff0d7a252444d80370719045e81584ef1e9903e605f8117141606fc48140818b3604b4040864707fe04ca040c37922160204099859b05fa038a040c37f06f204b42cd8461091a03e40798b27010104d68d182fe82670de4577406380c63d040a48e0c825b0de405f81171429038e88581b70066000c0968de50266407c22e83530e5a434c60484991896132c08080e3067219ec658412da21606dc0198003023204b46ef845d06a61cb48698c090b2a126462584cb0aea428c43c803b1bc221a43cf40338066442c6f48155205d00ce816902f0a5231d401984cb204100ce1d6803282670edc0194131878600ca096c3b3006501ce039803282531384019411d88f200ca08cc3c90065045e2d58032807f188c01f40b78cf2088202bc057016d044e326846a818f11dc06840758c7a01d461040c583b60aca035c0c3018a01ac18480c6821b04a4008407b872e11ba005c00b00f502a600580a880ff002c03f409b8016026a03ac00b00e90216005808480c3002c030410b8016256204ac00b012904260058bd6820f002c32a40fd80162d4207dc00b12f103de005811881e3002c58340ef80162f1a075c00b1d4103960058a7681bf002c42e40dd80162c5206bc00b172d034e0058a5c81a3002c55640c780162a62062c00b1521030e0058a8a8183002c50d40b580162062057c00b108902b60058b70814f002c5d740a580162cfa051c00b17a502860058bbc8123002c592408f80162caa045c00b146901e6005894c80ef002c4c8406d801627c2035c00b1451017e00589b280a7002c4e24045806a002c8c2402580162f62010c5bd0f7243c48ef8052802b002c0224013801629ea008cac70017002c008891d001e022a008c00b0026012c00a8f4b0016004c3c2801103d2296c01240158016004c3c2805f0021002e0058015004201dc036866b06f601ac5ef8abf05a6324a035c015004201dc03685db00d607a41bd85cd014901b62ed806b03d20dec7448ac50cae1ea438580a51f860af457880a30242040c49f406b855a031202fc85503aa0fea010c37b00d61ea4010863914863f84562402586f61bb40528c8a80430dec31c806b0f5200845d880d280430dec005806b0f5e1a9c34d8bb7002a00946348af30042040c3e68b9303022e52010c5ed18d20054329812b05fa0d6476e401580be002c00a87a90e160dec036808f00f213ac26d803301222cdc010805b056a462425289830f462612047c0150f52017c036870b0c72290c59485e9249901e600a87a900be01b41bd863903da24745f485e680bf023c057808f00f2017a047c00b0431022e00a87a90c723a6c2f34079923a00543d4870b0c72040c053801080db2f7c05a400b801632dc03680779d36002c012863900ee1ea438585e70c3619ac53c8f2f191501de1bd801500d6195c32d8d1f0c1e031a036c00b006a0c5c00a87a900da040c1bd80ad001600d418b80150f5201b4081837b0c722fa45ef808f14862eea005c01103d2009448e800b00f2174c03b8c3d151901de2e9807680f32bac0ac8bac80ef0dec0b1400b802a1ea431c800b14862eb2005c5d3001501b63c28076804b00941bd8639185628644d285d10d9a1bb43d48643002a271a012c025009601da012c02513fe30ac50c84db0b9a01b203bc00f002500960128077001e32dc4cb800a80ef01dc01280150f5218e452189fa80ef3f846158025002a1ea45ef89da804b0c5c03b802504b62842012c9b5004a022c050878500f102860508010811700cc06285a7018501e668f8f4b06f601e40e94077862e022c6158035002207a44da8639004a0adc36280770bed022e04581770181022e55f89bf1202022c5db812106f615da050c1e9014227ca061c1e91f86271a060c317121200e450840bb8812280a05ac6391916179a056c63901ae179a044c12523a901f61b4803280f729dc5e38a29158624b4556900118f900e627f8f0d020600e403d8295016a0c440db81e7151d00e608184ff1e1a176c003807d055a00443f6803880fb25240d384ff1e1a022405d826500f902a65958c05156901f6068886b03320cfc03e92270b710226189909480a715a492681e900a5021e33580ac80ff2b1c1548b3e807b19448938636803300cc2a983bb011214e429b87c68027031428d8013018a0064467803d052e0e0c6a9403d803200f452d865305fa0dec31c8489018201fc32d8cf124b1006632982fd036e0c5c01e8013018a00cc04384890152) (ReplayFast.packedGroup 6 0x2862004c003000e1a248258a150026176427e811b0bda00242038d29000227fc09b812901320a748024013800a000a008c00113fd003e001800f157e2edc00883671f16040c2ec8a73085e2f3c05f8bbf000e2dac31e8c9d0bc22f42008c00f00222edc0498abe802317542e98a7302062e92007cabf131200040058121001e0ae4009836703d20042009cbbf11c50046001863d02f62f445e7866b0bc2173404380bf0572016460d400f8b9a2f42006c0731ae5002e00381bd16bd001e003800380020044009800d008a003c0058015003a00dc009800d000601e404780ed01de0d9c1c481e904710056077800b006e18f400180608027003400180fb18090036006811f01410036005800d0072003e0018c05166e02a407784dd008d003600980c100d20292005c00300160284008863b004a19ac2fb86c500ee4624052400b8006002c05080a7014a00340528011180a0454189802301de18ec3848775031a055c0128f9f0075002e67180a50006003c0058010801f0294006c0c1002600940fb8010801719bc01040038b9a0092000c00d00160bf4007800d0002302451c80fd09123b640a89028800332dc0068015002e003c00c8123003e00040018bfb07b619d400d806e80030034007801f052e03f424484990032048c000801500aa00ac8168cf300b9007e00c800d002a003c005854f0aa2007c01481330102038c17d8031026900a6026880305fa378c08c9028803f0034007800b08e203f43be82ff064a03c40198131201d006600a80d90003003400a8055002e003c00584990bb6000409b850b0052200c17e81b71a9204242db80bf003200cc0164015801e003420f800f002a005c006800b0932007c14b8595024e043c17e8105036e352408485b7005d007e006800f003e00ac016c48901fa00fa00ac929001a003c000800b004a005401a802d05fe122449480fd022a33bc03f806a805b003400780350002002c016899901fa122400f8017007900fe791814b205100f608782fd00e100d6006800b10e60034007801f00160c9417f80f110063192017c0bf0065007e00b800b1806007c3418137008600bc1bf8999042630b406a92f3088100be00f8679001a00f401789f901d2007c0058101007a00bc326867f001e003401f818504261e9407f87d50076102401a403f803e19e401e802f0016300c080864d104a470201ec01f0d06003c00684b4805f0034005801f0d06300c080800f104a019200fc017003e0dfc1c18029801604044348213024e0324014402b8016003417e402980021faa00fc7c3002f003c00584990a0612dc00b8b5b0c4a14dc0284017802e015408084b70119006e00584990c9a27e487e80c4802f0034007883d096e1a042a9855909f619dc24c85b70c9a1de408984d121fa0ce41cf80cd0a29003e19489d7001612643c8800d0212275c08a804b0f0a002c01d80170c7a003c15e8c4d011607ac029401781ca00bc02f80c30b422b5c07a400f8cda0034025878501ca1c32006c00d02da19240058499001e014407f88590e5a0dcc06a821322e9003e003800b05ee075a006c6490016412c2d78537008219ec339867f02de20cc2a985550052005a005c00b02da003c003829d196e003414b8f150f8627542448f9706061a0408a86df14b633d400f80e1012e006c461401f813a3014059401b83d61f8a006c00b001a05b406d85af0382003c003829d196e194424c838306e6150c2a79135197a126c0158857007a15940eb867f005100360058651001e1264330816f0cf619cc33e867f163245ac3e18c31005237440cb400b801e1264005801b06f2460400f801b06fe002c006800f181213ec346805710a2048c4a487df05b9007e1bf80e506e60de409980fd07ee007c29b887922760fb40fa80df015e041c05a81eb1ecd007e07e80250cd604242db80bf1c1234d403980851835006e78a82970016194400784990036007c02486810bb21f3c25f8127238204f429b807d048600fc01d40498932003c328800b1e2a006c2ac855b0a6e275478a800b024e04f407381c107b203dc2f68062803f19d4088401b919e07d409381db0cee12fa005c499070602242ca801f001e002c3c287cf00b619f433b8685007604240778587081e009407b85ed00da02c41fc808280170e0c00d80550976165400780eb022a013c012866b091203f403a8061001500fe2db80f9009100360068595007e0494085403f801a006e1c189d4801b003451c8c0900f6006c07e848922de12648ea911507ee237c09e82dc80370034604810a801b19440078499007e048c082800d003614dc46783e28037006c01f407d893204e405d403f80f6003c24c812700fa204c4cc809f03d20c0401f805c80fb003c09380e500460454048829717ba0dcc04a807d09350256339867910a24542048c00f01ca004403fcc05166e071c06e407d81be3014451407b8932120c02d89d706f2006c433404580f20484047402f818e2afa011c505014e174c27f8503014200ec03f863b015a1414053866d021a07a403d80c100460114017407b81422d6403e8e3e80db034c03680d103ee0242024c02501fa12247f2906907f2026a022c477014500d624480fd022e4092017c59b19c100762ed807b025a0c3c04a890f034e00bc136822d007600d401c8037008a))) (q (ReplayFast.packedGroup 4 0x400e80070bb6004c00b855d02520024001800b006631a42c8400b802604a4005401d8002001400b80070bb6004c039800f00060ff4019812b006900662448026800f000400280150046001c00c8a650026047c094801b80423b4200cc015000a001c0f585d50032005438782b70c3625f200cc013002e166c37a8073045500560028015002e0044560401595ae0094149855d0036404c0008ad7004a16841498039157e157400d8023006234fc6a08033002a2b142e680190c0d006e0008017003604a455b400b8002002a00bc0010076007408f802b002e071c033403b802e2afc01cc1c70049007600e8025003a071c00b8abe8043200c0398dd4803b007400b800f838e0004009800e803b000400b802b003a1374000802b010e0082014c11d017200a2005c00b12f500de000802a806b0d646b9402780e600247034003804e000a003c007013100ce43f80028063001c3c1402f800e27ba016c00712b500ae0038b5e8053001c5a94025800e2a6a011c007053900860038b6e803f001c5b6401d800e2daa00dc5b5000500667e38798802f1bdc001401580162492008c5af0005002609480bd176d00160088005142230ac4da8a190b9a12aa002c003000a004400186892096285400489f30ba600546158ad2802b02fc05c86a7152e) (q (ReplayFast.packedGroup 2 0x6a000c129002a047c0058017000a176c00183fd001a00cc000400b802e0044003800f003d0006000812a801300045dc400780020014003800b0206004c00480ab003a02dc01980290031002e0058001002a00240158121000a005c00385db002604ac00e800d000600ba00ec001025200aa005c02d0013) (ReplayFast.packedGroup 1 0x4c00b8011000e001401b800114ea000a002c0050526000c00b8011000e0022001c015000a047c09480010046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37218 : (runProg 6 (evenMask 217) (s37218,get4 s37218 0) p37218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 30] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h87 h90 h93 h107 h108 h109 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s37218 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4127 u84 84) u90 90),(R Z7727 u108 108),(R u1 Z5 1)⟩,⟨Z938,(R (R Z5165 u84 84) u109 109),Z938,Z938⟩,⟨Z1894,Z6012,Z1894,Z1894⟩,⟨(R u56 Z2891 56),Z6867,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4369 u93 93),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5317 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,Z6272,Z2067,Z2067⟩,⟨(R u126 Z3207 126),Z7039,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4914 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5499 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2391 126),Z6580,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,(R Z7169 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u114 Z1757 114),(R (R Z5683 u109 109) u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2649,Z6753,Z2649,Z2649⟩,⟨Z3762,(R Z7535 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4190 u90 90),(R Z7752 u28 28),(R u65 Z24 65)⟩,⟨Z982,(R Z5197 u90 90),Z982,Z982⟩,⟨(R Z1948 u46 46),Z6081,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2948 57),Z6893,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z270,(R (R (R Z4419 u63 63) u93 93) u127 127),Z270,Z270⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5356 u90 90),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6400,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,Z7067,Z3326,Z3326⟩⟩,⟨⟨Z459,(R Z4939 u90 90),Z459,Z459⟩,⟨(R Z1579 u63 63),(R Z5537 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6648,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3594,(R Z7251 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5069 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,(R Z5734 u117 117),Z1814,Z1814⟩,⟨(R u56 Z2673 56),Z6794,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3833,(R Z7589 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4240 u117 117),Z7788,(R u1 Z41 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5235,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1975,Z6148,Z1975,Z1975⟩,⟨(R u57 Z3020 57),Z6923,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4536,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1352,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1352,Z1352⟩,⟨(R (R Z2188 u108 108) u122 122),Z6460,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3384,Z7104,Z3384,Z3384⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4965 u63 63) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1655 u80 80),Z5587,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u114 Z2587 114),(R Z6700 u108 108),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3644,(R Z7289 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u16 Z773 16),(R Z5097 u84 84),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1834,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1834,Z1834⟩,⟨Z2735,Z6816,Z2735,Z2735⟩,⟨Z3877,(R Z7614 u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7825,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R Z5273 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z6212,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6988 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4696 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,Z5454,Z1376,Z1376⟩,⟨(R u12 Z2257 12),(R Z6520 u108 108),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3472,Z7138,Z3472,Z3472⟩⟩,⟨⟨Z615,(R Z4994 u109 109),Z615,Z615⟩,⟨(R u65 Z1703 65),(R Z5625 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6734,Z2620,Z2620⟩,⟨Z3677,Z7499,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1863,Z5930,Z1863,Z1863⟩,⟨(R u56 Z2826 56),(R Z6842 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z4066 u93 93),(R Z7663 u108 108),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4136 u84 84) u93 93),(R Z7733 u28 28),(R u1 Z12 1)⟩,⟨Z958,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z958,Z958⟩,⟨(R Z1919 u109 109),Z6028,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6876,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4382 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),Z6288,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3302 126),(R Z7043 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),(R Z5509 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,Z6592,Z2401,Z2401⟩,⟨Z3563,Z7203,Z3563,Z3563⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5041 u63 63) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1771,Z5691,Z1771,Z1771⟩,⟨Z2656,Z6757,Z2656,Z2656⟩,⟨Z3789,Z7566,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4200 u93 93),(R (R Z7759 u28 28) u108 108),(R u65 Z28 65)⟩,⟨(R Z992 u28 28),(R Z5206 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1953,Z6104,Z1953,Z1953⟩,⟨(R u121 Z2957 121),(R Z6897 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z289,Z4431,Z289,Z289⟩,⟨(R u57 Z1242 57),(R Z5368 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),Z6416,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3337,Z7086,Z3337,Z3337⟩⟩,⟨⟨(R Z488 u76 76),(R Z4947 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5547 u93 93) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6664,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3610,(R Z7256 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5076 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1821,(R (R Z5746 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u56 Z2684 56),(R Z6802 u108 108),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3859,(R (R Z7593 u28 28) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4251 u63 63) u127 127),(R Z7799 u108 108),(R u65 Z63 65)⟩,⟨Z1077,(R (R Z5246 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6160,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6931,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4576 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1360,(R Z5418 u93 93),Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z6476,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3390,(R Z7108 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R (R Z4971 u93 93) u109 109),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1659,Z5593,Z1659,Z1659⟩,⟨(R u114 Z2596 114),Z6714,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3651,(R Z7333 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z5104 u84 84) u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1838,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1838,Z1838⟩,⟨Z2744,Z6822,Z2744,Z2744⟩,⟨Z3907,(R Z7623 u108 108),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4319,Z7835,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R Z5287 u109 109),Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6228,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3124,(R Z6994 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4716 u117 117),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1388,Z5462,Z1388,Z1388⟩,⟨(R u12 Z2261 12),(R Z6536 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3500,Z7146,Z3500,Z3500⟩⟩,⟨⟨Z623,Z5000,Z623,Z623⟩,⟨Z1723,Z5636,Z1723,Z1723⟩,⟨Z2630,Z6739,Z2630,Z2630⟩,⟨Z3696,(R Z7508 u108 108),Z3696,Z3696⟩⟩,⟨⟨Z864,(R Z5138 u84 84),Z864,Z864⟩,⟨(R Z1868 u108 108),Z5960,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2851 u63 63),(R Z6846 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z4084,Z7687,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4171 u84 84),(R Z7739 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6048,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),Z6884,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4392 u93 93) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1198 56),(R (R Z5338 u90 90) u93 93),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2081 u120 120),Z6359,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3317,(R Z7049 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),Z4924,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R Z5514 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2432 107),Z6604,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3569,(R Z7223 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z703,(R (R Z5056 u63 63) u127 127),Z703,Z703⟩,⟨(R Z1790 u43 43),(R (R Z5707 u63 63) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2661,Z6763,Z2661,Z2661⟩,⟨Z3806,Z7577,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4215,(R Z7766 u28 28),(R u65 Z32 65)⟩,⟨Z1038,Z5215,Z1038,Z1038⟩,⟨Z1962,Z6124,Z1962,Z1962⟩,⟨(R u121 Z2961 121),Z6903,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,(R (R Z4467 u63 63) u127 127),Z295,Z295⟩,⟨(R u121 Z1277 121),(R Z5377 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u46 46),Z6432,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3353,Z7096,Z3353,Z3353⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4952 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5561 u93 93) u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6675 u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3615,(R Z7268 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5083 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R (R Z5764 u109 109) u117 117),Z1825,Z1825⟩,⟨(R u114 Z2695 114),Z6807,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3863,(R Z7601 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4270 u90 90),(R Z7808 u108 108),(R u65 Z67 65)⟩,⟨Z1086,Z5253,Z1086,Z1086⟩,⟨(R u7 Z1992 7),Z6184,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6957,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1366 u28 28),(R Z5426 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6492,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3428,(R Z7124 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),Z4981,(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨(R u1 Z1674 1),Z5598,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2605 114),Z6719,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3663,(R Z7360 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1847,Z1847⟩,⟨(R u62 Z2781 62),Z6833,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R (R Z3971 u63 63) u127 127),(R Z7629 u108 108),(R (R Z3971 u63 63) u127 127),(R (R Z3971 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4340 u109 109),(R Z7844 u108 108),(R u12 Z158 12)⟩,⟨Z1126,Z5296,Z1126,Z1126⟩,⟨Z2030,Z6245,Z2030,Z2030⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7005 u108 108),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4732 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,(R Z5469 u117 117),Z1392,Z1392⟩,⟨Z2313,(R Z6551 u28 28),Z2313,Z2313⟩,⟨Z3506,(R Z7154 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5008 u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u114 Z1744 114),(R (R Z5652 u63 63) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2635,Z6743,Z2635,Z2635⟩,⟨Z3713,Z7515,Z3713,Z3713⟩⟩,⟨⟨(R u114 Z897 114),(R Z5146 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1873,Z5980,Z1873,Z1873⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6852 u108 108),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z4108 u117 117),(R Z7695 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4184 u84 84),(R (R Z7744 u28 28) u108 108),(R u65 Z20 65)⟩,⟨Z974,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z974,Z974⟩,⟨Z1931,Z6068,Z1931,Z1931⟩,⟨(R u57 Z2943 57),Z6889,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z265,(R (R Z4408 u93 93) u117 117),Z265,Z265⟩,⟨Z1222,(R Z5350 u90 90),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6376,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3321,(R Z7058 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z446,Z4930,Z446,Z446⟩,⟨Z1564,(R Z5521 u93 93),Z1564,Z1564⟩,⟨Z2459,Z6632,Z2459,Z2459⟩,⟨Z3577,Z7241,Z3577,Z3577⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5063 u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1797,(R (R Z5716 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2665,Z6772,Z2665,Z2665⟩,⟨Z3827,Z7582,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4228,(R Z7772 u108 108),(R u1 Z36 1)⟩,⟨Z1047,(R Z5222 u93 93),Z1047,Z1047⟩,⟨Z1971,Z6135,Z1971,Z1971⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6918,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4508,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5392 u90 90) u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6448,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3375,Z7100,Z3375,Z3375⟩⟩,⟨⟨Z531,(R Z4958 u109 109),Z531,Z531⟩,⟨Z1641,(R (R Z5577 u93 93) u117 117),Z1641,Z1641⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6688,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3632,Z7276,Z3632,Z3632⟩⟩,⟨⟨(R u16 Z762 16),(R Z5090 u84 84),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1829,(R (R Z5782 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2722,Z6811,Z2722,Z2722⟩,⟨Z3873,(R Z7608 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4296 u90 90),Z7821,(R u65 Z71 65)⟩,⟨(R Z1100 u30 30),Z5261,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1997 7),(R Z6196 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6972 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z334,Z4666,Z334,Z334⟩,⟨Z1372,Z5443,Z1372,Z1372⟩,⟨Z2253,Z6508,Z2253,Z2253⟩,⟨Z3446,(R Z7132 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z605,Z4989,Z605,Z605⟩,⟨(R u65 Z1695 65),Z5610,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6725,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3670,(R Z7491 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),(R Z5120 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1854,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1854,Z1854⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6838,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨(R Z4058 u90 90),Z7641,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4356 u117 117),(R Z7851 u108 108),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),(R Z6256 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3199 126),(R Z7032 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4908 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2320 u46 46),(R Z6564 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3519,(R Z7163 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u16 Z653 16),Z5019,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u114 Z1752 114),Z5661,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2644,Z6747,Z2644,Z2644⟩,⟨Z3738,Z7520,Z3738,Z3738⟩⟩,⟨⟨Z921,(R Z5152 u84 84),Z921,Z921⟩,⟨Z1879,Z5996,Z1879,Z1879⟩,⟨(R u56 Z2882 56),(R Z6859 u108 108),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨(R Z4122 u84 84),Z7713,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4128 u84 84) u90 90),(R Z7728 u108 108),(R u1 Z6 1)⟩,⟨Z940,(R (R Z5167 u84 84) u109 109),Z940,Z940⟩,⟨Z1895,(R Z6016 u108 108),Z1895,Z1895⟩,⟨(R u56 Z2897 56),Z6868,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z194,(R Z4375 u93 93),Z194,Z194⟩,⟨(R u7 Z1145 7),(R (R Z5319 u90 90) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,Z6276,Z2069,Z2069⟩,⟨(R u126 Z3208 126),Z7040,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4916 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1459,(R (R Z5502 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u126 Z2393 126),Z6584,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,Z7172,Z3534,Z3534⟩⟩,⟨⟨Z683,Z5037,Z683,Z683⟩,⟨(R u114 Z1758 114),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2651,(R Z6754 u28 28),Z2651,Z2651⟩,⟨Z3763,Z7537,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4192 u90 90),(R Z7753 u28 28),(R u65 Z25 65)⟩,⟨Z983,(R Z5198 u90 90),Z983,Z983⟩,⟨(R Z1949 u46 46),Z6084,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2954 121),Z6894,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z271,(R (R (R Z4420 u63 63) u93 93) u127 127),Z271,Z271⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5358 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2136,Z6404,Z2136,Z2136⟩,⟨Z3328,Z7082,Z3328,Z3328⟩⟩,⟨⟨Z473,(R Z4940 u90 90),Z473,Z473⟩,⟨Z1585,(R (R Z5538 u93 93) u117 117),Z1585,Z1585⟩,⟨Z2482,Z6652,Z2482,Z2482⟩,⟨Z3595,(R Z7252 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z720 7),(R Z5071 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨Z2675,Z6795,Z2675,Z2675⟩,⟨Z3835,(R Z7590 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4246,(R Z7791 u108 108),(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5240,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1976,Z6152,Z1976,Z1976⟩,⟨(R u57 Z3022 57),Z6925,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4540 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1353,(R (R Z5413 u90 90) u117 117),Z1353,Z1353⟩,⟨(R u107 Z2226 107),Z6464,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3385,Z7105,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z4967 u93 93),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R Z1656 u80 80),Z5588,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u114 Z2589 114),Z6708,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3645,Z7309,Z3645,Z3645⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z5098 u84 84) u117 117),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1835,(R (R Z5828 u109 109) u117 117),Z1835,Z1835⟩,⟨Z2740,Z6817,Z2740,Z2740⟩,⟨Z3878,Z7617,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7827 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,Z5275,Z1113,Z1113⟩,⟨(R u71 Z2016 71),Z6216,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3119 u122 122),Z6990,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4704,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1381,Z5457,Z1381,Z1381⟩,⟨(R u12 Z2258 12),Z6524,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3488,Z7140,Z3488,Z3488⟩⟩,⟨⟨Z618,Z4995,Z618,Z618⟩,⟨(R u65 Z1704 65),(R Z5630 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6735,Z2623,Z2623⟩,⟨Z3689,Z7500,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z854 65),(R Z5127 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1865 u108 108),Z5942,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2828 56),(R Z6843 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R Z4068 u93 93),Z7672,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4138 u84 84),(R Z7734 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5173 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1920 u117 117),Z6032,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6879 u108 108),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4383 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5325 u90 90),Z1182,Z1182⟩,⟨Z2078,Z6292,Z2078,Z2078⟩,⟨(R u126 Z3303 126),Z7044,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4921 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),(R Z5510 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2425 u63 63),Z6595,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3564,Z7204,Z3564,Z3564⟩⟩,⟨⟨(R Z700 u80 80),(R Z5047 u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1787 u43 43),(R (R Z5692 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2658,Z6759,Z2658,Z2658⟩,⟨Z3801,Z7567,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4208,(R Z7760 u28 28),(R u65 Z29 65)⟩,⟨(R Z996 u28 28),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1954,Z6108,Z1954,Z1954⟩,⟨(R u121 Z2958 121),Z6898,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z290,Z4452,Z290,Z290⟩,⟨(R u57 Z1245 57),(R (R Z5369 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2159 u46 46),Z6420,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3341,(R Z7091 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4948 u90 90) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5549 u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6668,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3611,(R Z7261 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5077 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z5748 u117 117),Z1822,Z1822⟩,⟨(R u56 Z2685 56),Z6804,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3860,(R Z7594 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4256 u90 90),Z7800,(R u65 Z64 65)⟩,⟨Z1079,Z5247,Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6168,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),Z6948,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4587 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1362 u28 28),(R Z5419 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2233 107),(R Z6480 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3424,Z7116,Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R (R Z4975 u93 93) u117 117),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R u1 Z1663 1),(R Z5594 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2598 114),Z6715,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3653,(R Z7356 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z811,(R (R (R Z5107 u84 84) u93 93) u109 109),Z811,Z811⟩,⟨Z1839,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1839,Z1839⟩,⟨Z2772,(R Z6829 u28 28),Z2772,Z2772⟩,⟨(R Z3918 u93 93),Z7625,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4322,(R Z7838 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,(R (R Z5288 u109 109) u117 117),Z1123,Z1123⟩,⟨(R u71 Z2022 71),Z6232,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1389,(R (R Z5463 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u12 Z2262 12),(R Z6544 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3501,Z7147,Z3501,Z3501⟩⟩,⟨⟨Z625,(R (R Z5001 u63 63) u127 127),Z625,Z625⟩,⟨Z1734,(R (R Z5637 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2631,Z6740,Z2631,Z2631⟩,⟨Z3708,Z7510,Z3708,Z3708⟩⟩,⟨⟨Z875,(R (R Z5140 u84 84) u109 109),Z875,Z875⟩,⟨(R Z1869 u108 108),Z5964,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6847 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4092 u109 109),(R Z7688 u28 28),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4172 u84 84),(R Z7741 u28 28),(R u1 Z17 1)⟩,⟨(R Z969 u87 87),(R (R Z5183 u84 84) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1924,Z6052,Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z6885,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4393 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1200 56),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2082 u120 120),Z6360,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3318,Z7051,Z3318,Z3318⟩⟩,⟨⟨Z436,Z4925,Z436,Z436⟩,⟨(R u126 Z1546 126),(R (R Z5517 u93 93) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2434 107),(R Z6616 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3570,Z7227,Z3570,Z3570⟩⟩,⟨⟨(R Z704 u80 80),(R Z5058 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1791 u43 43),Z5712,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2662,Z6768,Z2662,Z2662⟩,⟨Z3820,(R Z7578 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4216,(R Z7768 u28 28),(R u65 Z33 65)⟩,⟨Z1041,(R Z5218 u117 117),Z1041,Z1041⟩,⟨Z1963,Z6128,Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z6905,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,(R (R Z4468 u63 63) u127 127),Z296,Z296⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5378 u90 90) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2167,(R Z6436 u108 108),Z2167,Z2167⟩,⟨Z3359,(R Z7097 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z493,Z4954,Z493,Z493⟩,⟨Z1633,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1633,Z1633⟩,⟨Z2507,Z6680,Z2507,Z2507⟩,⟨Z3616,Z7273,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5086 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1826,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1826,Z1826⟩,⟨Z2700,(R Z6808 u28 28),Z2700,Z2700⟩,⟨Z3864,Z7603,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4274 u90 90),Z7810,(R u65 Z68 65)⟩,⟨Z1088,(R Z5254 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6188,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z6959,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1368,(R (R Z5427 u93 93) u117 117),Z1368,Z1368⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6496 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3441,Z7126,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z561 12),(R Z4983 u109 109),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1689 65),Z5601,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6720,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3665,(R Z7384 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5113 u84 84) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1848,(R (R Z5852 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6834,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨(R Z4052 u84 84),Z7632,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4350,(R Z7845 u108 108),(R u12 Z161 12)⟩,⟨Z1127,(R (R Z5297 u63 63) u127 127),Z1127,Z1127⟩,⟨Z2041,Z6248,Z2041,Z2041⟩,⟨(R u126 Z3195 126),Z7007,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4904 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R (R Z5472 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2316 u46 46),(R Z6552 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3509,Z7158,Z3509,Z3509⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5011 u63 63) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u114 Z1746 114),Z5656,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2637,(R Z6744 u108 108),Z2637,Z2637⟩,⟨Z3715,Z7516,Z3715,Z3715⟩⟩,⟨⟨(R u114 Z909 114),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1874,Z5984,Z1874,Z1874⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6854,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z4114,(R Z7701 u108 108),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7746 u28 28),(R u65 Z21 65)⟩,⟨Z976,(R (R (R Z5192 u63 63) u84 84) u127 127),Z976,Z976⟩,⟨Z1934,Z6072,Z1934,Z1934⟩,⟨(R u57 Z2944 57),Z6890,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z267,(R Z4414 u93 93),Z267,Z267⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 Z2117 121),Z6380,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,Z7059,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z452 12),(R Z4933 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1574,(R (R Z5524 u93 93) u109 109),Z1574,Z1574⟩,⟨(R u16 Z2461 16),Z6636,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3589,Z7243,Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5065 u84 84) u109 109),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u107 Z1799 107),(R (R Z5728 u109 109) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2666,Z6773,Z2666,Z2666⟩,⟨Z3828,(R Z7584 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4234,Z7777,(R u1 Z38 1)⟩,⟨Z1049,(R (R Z5231 u93 93) u117 117),Z1049,Z1049⟩,⟨Z1972,Z6136,Z1972,Z1972⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6919,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4510 u63 63) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6452,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3378,Z7101,Z3378,Z3378⟩⟩,⟨⟨(R u107 Z532 107),Z4959,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1643,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1643,Z1643⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6692 u108 108),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3633,(R Z7283 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R Z5091 u84 84),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1830,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1830,Z1830⟩,⟨Z2723,Z6812,Z2723,Z2723⟩,⟨Z3874,Z7611,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z88,(R Z4306 u90 90),Z7822,Z88⟩,⟨Z1103,(R Z5264 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z6200,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6978 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4668,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,Z5447,Z1373,Z1373⟩,⟨Z2254,Z6512,Z2254,Z2254⟩,⟨Z3456,(R Z7135 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z606,(R (R Z4990 u63 63) u127 127),Z606,Z606⟩,⟨(R u65 Z1698 65),(R Z5613 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6727 u108 108),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3671,Z7494,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z847 65),(R Z5122 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1856,Z5902,Z1856,Z1856⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6839 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨(R Z4060 u90 90),(R Z7646 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4362,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z6260,Z2052,Z2052⟩,⟨(R u126 Z3201 126),(R Z7033 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z387,(R Z4909 u84 84),Z387,Z387⟩,⟨(R (R Z1443 u76 76) u90 90),Z5489,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2386 126),(R Z6568 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,Z7166,Z3521,Z3521⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z5020 u63 63) u127 127),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1753,(R (R Z5662 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2645,Z6748,Z2645,Z2645⟩,⟨Z3739,Z7521,Z3739,Z3739⟩⟩,⟨⟨Z922,(R (R Z5153 u84 84) u117 117),Z922,Z922⟩,⟨Z1885,Z6000,Z1885,Z1885⟩,⟨(R u56 Z2884 56),Z6861,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R Z4123 u84 84),(R Z7714 u108 108),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4129 u84 84),(R Z7729 u108 108),(R u1 Z7 1)⟩,⟨Z942,(R (R (R Z5168 u84 84) u109 109) u117 117),Z942,Z942⟩,⟨Z1897,Z6020,Z1897,Z1897⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6870 u108 108),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4376 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5320 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R Z6280 u108 108),Z2071,Z2071⟩,⟨(R u126 Z3209 126),Z7041,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4917 u84 84) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1461,Z1461⟩,⟨(R u126 Z2394 126),(R Z6587 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,(R Z7178 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z684,(R Z5038 u117 117),Z684,Z684⟩,⟨Z1760,Z5688,Z1760,Z1760⟩,⟨Z2652,Z6755,Z2652,Z2652⟩,⟨Z3784,(R Z7561 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4194,(R Z7754 u28 28),(R u65 Z26 65)⟩,⟨Z986,(R Z5201 u90 90),Z986,Z986⟩,⟨(R Z1950 u46 46),Z6092,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2955 121),Z6895,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z287,Z4422,Z287,Z287⟩,⟨Z1235,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1235,Z1235⟩,⟨Z2140,Z6408,Z2140,Z2140⟩,⟨Z3333,Z7083,Z3333,Z3333⟩⟩,⟨⟨Z484,(R Z4942 u90 90),Z484,Z484⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5540 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2488,Z6656,Z2488,Z2488⟩,⟨Z3596,(R (R Z7253 u28 28) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R (R Z5737 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2676,(R Z6796 u28 28),Z2676,Z2676⟩,⟨Z3854,(R Z7591 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R Z7792 u108 108),(R u1 Z45 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5243 u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1977,(R Z6155 u108 108),Z1977,Z1977⟩,⟨(R u57 Z3033 57),Z6926,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4546,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1358,Z1358⟩,⟨(R u107 Z2228 107),Z6468,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3386,Z7106,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z548 12),(R Z4968 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1657 u80 80),(R Z5590 u109 109),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u114 Z2590 114),Z6712,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3647,(R Z7322 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z5100 u84 84),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1836,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1836,Z1836⟩,⟨Z2741,Z6818,Z2741,Z2741⟩,⟨Z3879,Z7621,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4313 u93 93),(R Z7828 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R (R Z5276 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R Z6220 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6992 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4707 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,Z5459,Z1384,Z1384⟩,⟨Z2259,Z6528,Z2259,Z2259⟩,⟨Z3489,(R Z7141 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z620,Z4997,Z620,Z620⟩,⟨Z1706,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1706,Z1706⟩,⟨Z2625,Z6737,Z2625,Z2625⟩,⟨Z3690,Z7501,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z856 65),(R Z5131 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u108 108),Z5950,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2829 56),(R (R Z6844 u28 28) u108 108),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z4080,Z7680,Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4142 u84 84),(R Z7736 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5174 u84 84) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6036,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2935 57),(R Z6880 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4384 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1195 56),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2079 u120 120),Z6352,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3306 126),Z7046,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4922,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u30 30),(R Z5511 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6596,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3566,(R Z7211 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5050 u63 63) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1788,(R (R Z5701 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2659,(R Z6760 u108 108),Z2659,Z2659⟩,⟨Z3803,(R Z7568 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4212,(R Z7761 u28 28),(R u65 Z30 65)⟩,⟨Z1023,Z5210,Z1023,Z1023⟩,⟨Z1957,Z6116,Z1957,Z1957⟩,⟨(R u121 Z2959 121),Z6899,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z293,Z4464,Z293,Z293⟩,⟨(R u57 Z1248 57),(R Z5371 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,Z6424,Z2160,Z2160⟩,⟨Z3351,Z7092,Z3351,Z3351⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4950 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1606,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1606,Z1606⟩,⟨(R Z2504 u80 80),Z6669,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3613,Z7263,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5078 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1823,Z1823⟩,⟨Z2686,Z6805,Z2686,Z2686⟩,⟨Z3861,(R Z7595 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4258 u90 90) u93 93),Z7801,(R u65 Z65 65)⟩,⟨Z1082,Z5248,Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6172,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6954,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4633 u109 109) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R Z5420 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6484,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3425,Z7117,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z555 12),(R Z4977 u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1666 1),Z5596,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2599 114),Z6717,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3656,(R Z7357 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5108 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1844,Z5845,Z1844,Z1844⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6830,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3923,(R Z7627 u108 108),Z3923,Z3923⟩⟩⟩,⟨⟨⟨Z141,Z4328,Z7842,Z141⟩,⟨Z1124,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1124,Z1124⟩,⟨(R u71 Z2023 71),Z6240,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R Z5465 u109 109),Z1390,Z1390⟩,⟨Z2308,(R Z6548 u28 28),Z2308,Z2308⟩,⟨Z3503,(R Z7148 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z626,Z5005,Z626,Z626⟩,⟨(R Z1735 u50 50),(R (R Z5646 u63 63) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2632,Z6741,Z2632,Z2632⟩,⟨Z3710,(R Z7512 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z885,(R Z5141 u84 84),Z885,Z885⟩,⟨(R Z1870 u108 108),Z5968,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6849,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4096,(R Z7692 u28 28),Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4176 u84 84) u117 117),(R Z7742 u28 28),(R u1 Z18 1)⟩,⟨Z971,(R (R (R Z5186 u63 63) u84 84) u127 127),Z971,Z971⟩,⟨Z1925,Z6056,Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z6887,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,(R Z4404 u93 93),Z247,Z247⟩,⟨(R u56 Z1201 56),(R Z5340 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2083,(R Z6364 u28 28),Z2083,Z2083⟩,⟨Z3319,Z7054,Z3319,Z3319⟩⟩,⟨⟨Z440,Z4927,Z440,Z440⟩,⟨Z1553,(R Z5519 u93 93),Z1553,Z1553⟩,⟨(R (R Z2451 u109 109) u127 127),Z6620,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3572,(R Z7238 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z705,(R Z5061 u84 84),Z705,Z705⟩,⟨(R u107 Z1793 107),(R Z5713 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2663,(R Z6769 u28 28),Z2663,Z2663⟩,⟨Z3823,Z7579,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4221 u109 109),Z7769,(R u65 Z34 65)⟩,⟨Z1044,Z5220,Z1044,Z1044⟩,⟨Z1966,(R Z6131 u28 28),Z1966,Z1966⟩,⟨(R u121 Z2963 121),Z6906,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z297,Z4488,Z297,Z297⟩,⟨Z1296,(R Z5380 u90 90),Z1296,Z1296⟩,⟨Z2171,Z6440,Z2171,Z2171⟩,⟨Z3372,Z7098,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z499 12),Z4955,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1634,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1634,Z1634⟩,⟨(R u57 Z2518 57),Z6681,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z7274 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z5769,Z1827,Z1827⟩,⟨(R u114 Z2706 114),Z6809,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3866,Z7605,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4276 u90 90),(R Z7812 u108 108),(R u65 Z69 65)⟩,⟨Z1095,Z5256,Z1095,Z1095⟩,⟨(R u7 Z1995 7),Z6192,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3092 u64 64),(R Z6961 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1369,Z1369⟩,⟨(R (R u107 Z2240 107) u108 108),Z6500,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3443,Z7127,Z3443,Z3443⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),Z4986,(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨(R u65 Z1692 65),(R Z5604 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6722,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3666,(R Z7393 u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1850,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1850,Z1850⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6835 u108 108),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z4054,(R Z7633 u28 28),Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z164,Z4352,Z7848,Z164⟩,⟨Z1128,(R (R Z5306 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u56 Z2042 56),Z6252,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3197 126),(R Z7012 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4905 u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,(R Z5483 u109 109),Z1427,Z1427⟩,⟨(R Z2318 u46 46),(R (R Z6556 u28 28) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3512,Z7161,Z3512,Z3512⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5016,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1749,Z5658,Z1749,Z1749⟩,⟨Z2640,Z6745,Z2640,Z2640⟩,⟨Z3733,Z7517,Z3733,Z3733⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5149 u84 84) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1876,Z5988,Z1876,Z1876⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6856,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4116,Z7703,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7749 u28 28),(R u65 Z22 65)⟩,⟨Z977,(R Z5193 u90 90),Z977,Z977⟩,⟨Z1937,Z6076,Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z6891 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z268,(R Z4416 u93 93),Z268,Z268⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5352 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2119 121),Z6384,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,(R Z7064 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4936 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1577 u63 63),(R Z5527 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u16 Z2463 16),(R Z6640 u108 108),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3591,(R Z7244 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5066 u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u107 Z1805 107),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2671 56),(R Z6775 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3829,Z7586,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4236,(R Z7778 u108 108),(R u1 Z39 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5233 u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1973,Z6140,Z1973,Z1973⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6920,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4514,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5398 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6455 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3380,Z7102,Z3380,Z3380⟩⟩,⟨⟨(R u107 Z535 107),Z4961,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1650,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1650,Z1650⟩,⟨(R u121 Z2547 121),(R Z6696 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z7287 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z5092 u84 84),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1831,(R (R Z5788 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2731,Z6813,Z2731,Z2731⟩,⟨Z3875,Z7612,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4308 u90 90),(R Z7823 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z5266,Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6204,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3102,Z6980,Z3102,Z3102⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4671 u63 63) u127 127),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1374,(R Z5450 u117 117),Z1374,Z1374⟩,⟨(R u12 Z2255 12),Z6515,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3469,(R Z7136 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z609,Z4991,Z609,Z609⟩,⟨(R u65 Z1700 65),Z5615,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6731,Z2613,Z2613⟩,⟨Z3672,Z7496,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5123 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z5910,Z1857,Z1857⟩,⟨(R u126 Z2818 126),(R Z6840 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4062,(R Z7650 u28 28),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4364,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5315 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,Z6264,Z2057,Z2057⟩,⟨(R u126 Z3202 126),Z7036,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4910 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5490 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2388 126),Z6572,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,(R Z7167 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z657,(R Z5031 u109 109),Z657,Z657⟩,⟨(R u114 Z1754 114),(R Z5668 u117 117),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2646,Z6750,Z2646,Z2646⟩,⟨Z3754,(R (R Z7527 u28 28) u108 108),Z3754,Z3754⟩⟩,⟨⟨Z924,(R Z5155 u84 84),Z924,Z924⟩,⟨Z1888,Z6004,Z1888,Z1888⟩,⟨(R u56 Z2885 56),Z6864,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R Z4124 u84 84),Z7715,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4131 u84 84),Z7732,(R u1 Z11 1)⟩,⟨Z943,(R (R Z5170 u84 84) u109 109),Z943,Z943⟩,⟨(R (R Z1918 u109 109) u117 117),Z6024,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6874 u108 108),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4380 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5322 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z6284,Z2074,Z2074⟩,⟨(R u126 (R Z3210 u122 122) 126),Z7042,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4919 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,(R (R Z5508 u63 63) u127 127),Z1464,Z1464⟩,⟨(R Z2396 u109 109),(R Z6588 u108 108),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3550,(R Z7184 u108 108),Z3550,Z3550⟩⟩,⟨⟨Z695,Z5040,Z695,Z695⟩,⟨Z1765,(R Z5689 u117 117),Z1765,Z1765⟩,⟨Z2655,Z6756,Z2655,Z2655⟩,⟨Z3787,(R Z7562 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4196,(R Z7757 u28 28),(R u65 Z27 65)⟩,⟨Z989,(R (R Z5204 u90 90) u117 117),Z989,Z989⟩,⟨Z1951,Z6100,Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z6896,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z288,Z4424,Z288,Z288⟩,⟨(R u57 Z1239 57),(R Z5366 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R Z6412 u28 28),Z2151,Z2151⟩,⟨Z3335,Z7084,Z3335,Z3335⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4945 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z5541 u63 63) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2501 u108 108),(R Z6660 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3609,(R Z7255 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5073 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R Z5743 u117 117),Z1820,Z1820⟩,⟨(R u56 Z2683 56),Z6799,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3858,(R Z7592 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4250 u63 63) u127 127),Z7798,(R u65 Z62 65)⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z6156 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z6930,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4551 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1359,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1359,Z1359⟩,⟨(R u107 Z2230 107),Z6472,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3388,Z7107,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z550 12),(R Z4969 u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1658 u80 80),Z5591,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u114 Z2592 114),Z6713,(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3649,Z7325,Z3649,Z3649⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1837,(R (R Z5833 u109 109) u117 117),Z1837,Z1837⟩,⟨Z2743,Z6820,Z2743,Z2743⟩,⟨Z3881,Z7622,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4316 u93 93),Z7832,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,(R Z5285 u109 109),Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z6224,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6993 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4708 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1387,(R Z5460 u117 117),Z1387,Z1387⟩,⟨(R u12 Z2260 12),Z6532,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3498,Z7143,Z3498,Z3498⟩⟩,⟨⟨Z621,(R Z4998 u117 117),Z621,Z621⟩,⟨Z1712,Z5633,Z1712,Z1712⟩,⟨Z2626,(R Z6738 u28 28),Z2626,Z2626⟩,⟨Z3691,Z7507,Z3691,Z3691⟩⟩,⟨⟨Z859,(R (R (R Z5137 u63 63) u84 84) u127 127),Z859,Z859⟩,⟨Z1867,Z5956,Z1867,Z1867⟩,⟨Z2837,(R Z6845 u28 28),Z2837,Z2837⟩,⟨Z4082,(R Z7683 u108 108),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4144 u84 84),(R (R Z7737 u28 28) u108 108),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R Z5176 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6040,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2938 57),Z6883,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4391 u93 93) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2080 u120 120),Z6356,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7048,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4923 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R (R Z5513 u93 93) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6600,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3568,(R Z7217 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1789 u43 43),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2660,Z6762,Z2660,Z2660⟩,⟨Z3805,Z7571,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4214,(R (R Z7764 u28 28) u108 108),(R u65 Z31 65)⟩,⟨Z1032,Z5211,Z1032,Z1032⟩,⟨Z1961,Z6120,Z1961,Z1961⟩,⟨(R u121 Z2960 121),Z6900,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,(R (R Z4466 u63 63) u127 127),Z294,Z294⟩,⟨(R u121 Z1276 121),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2161 u46 46),Z6428,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,Z7094,Z3352,Z3352⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u16 Z1614 16),(R (R Z5559 u93 93) u109 109),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6672,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3614,Z7265,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5081 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,(R (R Z5752 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u114 Z2694 114),Z6806,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3862,(R Z7596 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4260 u90 90) u93 93),(R Z7804 u108 108),(R u65 Z66 65)⟩,⟨Z1083,Z5251,Z1083,Z1083⟩,⟨(R u7 Z1990 7),Z6180,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z6955 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4636 u109 109) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R (R Z5423 u93 93) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6488,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3427,Z7119,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R u1 Z1672 1),(R (R Z5597 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2602 114),Z6718,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3661,(R (R Z7358 u28 28) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5110 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,(R (R Z5846 u63 63) u127 127),Z1845,Z1845⟩,⟨(R u62 Z2780 62),Z6832,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3966,(R Z7628 u108 108),Z3966,Z3966⟩⟩⟩,⟨⟨⟨Z157,Z4332,(R Z7843 u108 108),Z157⟩,⟨Z1125,(R Z5294 u117 117),Z1125,Z1125⟩,⟨Z2024,Z6244,Z2024,Z2024⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4731 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,Z5466,Z1391,Z1391⟩,⟨Z2310,(R Z6549 u28 28),Z2310,Z2310⟩,⟨Z3505,Z7151,Z3505,Z3505⟩⟩,⟨⟨(R Z646 u93 93),Z5007,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u114 Z1741 114),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2634,Z6742,Z2634,Z2634⟩,⟨Z3712,Z7513,Z3712,Z3712⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z5144 u84 84) u117 117),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1871,Z5976,Z1871,Z1871⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6850,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z4104,(R (R Z7693 u28 28) u108 108),Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4182 u84 84),(R Z7743 u28 28),(R u65 Z19 65)⟩,⟨Z973,(R (R Z5188 u84 84) u117 117),Z973,Z973⟩,⟨Z1928,Z6060,Z1928,Z1928⟩,⟨(R u57 Z2942 57),Z6888,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z259,(R (R Z4406 u93 93) u117 117),Z259,Z259⟩,⟨Z1203,(R Z5342 u90 90),Z1203,Z1203⟩,⟨(R u57 Z2089 57),Z6368,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,Z7055,Z3320,Z3320⟩⟩,⟨⟨(R u12 Z444 12),(R Z4929 u109 109),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1554,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1554,Z1554⟩,⟨Z2454,Z6628,Z2454,Z2454⟩,⟨Z3574,Z7240,Z3574,Z3574⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5062 u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u107 Z1796 107),Z5715,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2664,Z6770,Z2664,Z2664⟩,⟨Z3826,Z7581,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z35,(R Z4224 u109 109),Z7771,Z35⟩,⟨Z1046,(R (R Z5221 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1968,(R Z6132 u28 28),Z1968,Z1968⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6913 u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z298,Z4494,Z298,Z298⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2180,Z6444,Z2180,Z2180⟩,⟨Z3373,Z7099,Z3373,Z3373⟩⟩,⟨⟨(R Z519 u43 43),Z4956,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1637,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1637,Z1637⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6684,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3620,Z7275,Z3620,Z3620⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5088 u84 84) u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1828,(R (R Z5773 u63 63) u127 127),Z1828,Z1828⟩,⟨(R (R Z2717 u84 84) u120 120),Z6810,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3868,Z7607,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4284 u90 90) u109 109),(R Z7813 u108 108),(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R (R Z5257 u63 63) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),(R Z6195 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6964,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4656,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1370,(R (R Z5442 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u107 Z2241 107),Z6504,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3445,(R Z7128 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4987 u117 117),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5609 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6724,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3668,Z7490,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5119 u84 84) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,(R (R Z5868 u63 63) u127 127),Z1851,Z1851⟩,⟨(R u62 Z2792 62),Z6837,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z4056,(R Z7639 u108 108),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4354 u117 117),(R Z7849 u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5308 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),(R Z6255 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3198 126),(R Z7031 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4906 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5484 u109 109) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2319 u46 46),(R Z6560 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3517,Z7162,Z3517,Z3517⟩⟩,⟨⟨Z652,(R Z5017 u117 117),Z652,Z652⟩,⟨(R u114 Z1750 114),(R Z5659 u117 117),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2642,Z6746,Z2642,Z2642⟩,⟨Z3737,(R Z7518 u108 108),Z3737,Z3737⟩⟩,⟨⟨Z917,(R Z5150 u84 84),Z917,Z917⟩,⟨Z1877,(R Z5992 u28 28),Z1877,Z1877⟩,⟨(R u56 Z2881 56),Z6858,(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7708 u108 108),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z7750 u28 28) u108 108),(R u65 Z23 65)⟩,⟨Z980,(R Z5196 u90 90),Z980,Z980⟩,⟨(R Z1945 u46 46),Z6080,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2947 57),Z6892,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z269,(R (R (R Z4418 u63 63) u93 93) u127 127),Z269,Z269⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5353 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6392,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3324,Z7066,Z3324,Z3324⟩⟩,⟨⟨(R u12 Z456 12),(R Z4937 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1578 u63 63),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u16 Z2472 16),Z6644,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3593,(R Z7248 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z716 7),(R Z5068 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1808 107),Z5733,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2672 56),Z6793,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3830,Z7587,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4238 u117 117),(R Z7787 u108 108),(R u1 Z40 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1974,Z6144,Z1974,Z1974⟩,⟨Z3018,(R Z6922 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),(R Z4524 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1341,Z1341⟩,⟨(R Z2187 u122 122),(R Z6456 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3382,(R Z7103 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u107 Z538 107),(R Z4962 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1653 u80 80),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2548 121),(R Z6699 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R Z7288 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z5095 u84 84),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1833,(R (R Z5819 u109 109) u117 117),Z1833,Z1833⟩,⟨Z2732,(R Z6814 u108 108),Z2732,Z2732⟩,⟨Z3876,Z7613,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4309 u63 63) u90 90) u127 127),Z7824,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,Z5270,Z1107,Z1107⟩,⟨(R u71 Z2012 71),Z6208,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3115,(R Z6982 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4672 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R (R Z5453 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2256,Z6516,Z2256,Z2256⟩,⟨Z3471,Z7137,Z3471,Z3471⟩⟩,⟨⟨Z612,Z4992,Z612,Z612⟩,⟨(R u65 Z1701 65),(R (R Z5616 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6732,Z2619,Z2619⟩,⟨Z3675,(R Z7497 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z851 65),(R Z5125 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1860,Z5918,Z1860,Z1860⟩,⟨Z2825,(R Z6841 u28 28),Z2825,Z2825⟩,⟨Z4064,(R Z7651 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4366 u63 63) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5316 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,Z6268,Z2061,Z2061⟩,⟨(R u126 Z3203 126),Z7037,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4911 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5493 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2390 126),Z6576,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,(R Z7168 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z5032 u109 109) u117 117),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u114 Z1755 114),(R (R Z5671 u63 63) u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2647,Z6751,Z2647,Z2647⟩,⟨Z3756,(R Z7529 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z926,(R (R (R Z5156 u63 63) u84 84) u127 127),Z926,Z926⟩,⟨Z1893,Z6008,Z1893,Z1893⟩,⟨(R u56 Z2888 56),(R Z6865 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R (R Z4125 u84 84) u90 90),(R Z7723 u108 108),(R (R Z4125 u84 84) u90 90),(R (R Z4125 u84 84) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37218 ok37218)
