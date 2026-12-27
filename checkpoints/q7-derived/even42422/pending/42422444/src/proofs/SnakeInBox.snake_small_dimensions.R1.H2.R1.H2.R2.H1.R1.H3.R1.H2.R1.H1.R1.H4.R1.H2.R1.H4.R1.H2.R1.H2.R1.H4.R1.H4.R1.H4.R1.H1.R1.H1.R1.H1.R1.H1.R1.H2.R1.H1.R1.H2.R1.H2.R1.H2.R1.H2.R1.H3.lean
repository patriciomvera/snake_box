import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s32070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116978477548142603) (lf 8560036937906308562980) (lf 57349)) (node (lf 126455045701766) (lf 123156845822036) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027448519) (lf 1026930673317609544) (lf 14027448519) (lf 14027448519)) (node (lf 991349) (lf 675616911396012040) (lf 991349) (lf 991349))) (node (node (lf 1207006483456303114) (lf 102263641784378) (lf 1044949475108126800) (lf 1207006483456303114)) (node (lf 1531963) (lf 1117004865827602484) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 8412724223781565628506) (lf 16711885001) (lf 16711885001)) (node (lf 3187075) (lf 882796790993436680) (lf 3187075) (lf 3187075))) (node (node (lf 86871553228934) (lf 1117012562409111563) (lf 86871553228934) (lf 86871553228934)) (node (lf 46734412161093) (lf 126450682986550) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425541) (lf 1103473177566429196) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408183) (lf 6125012663782550487052) (lf 3408183) (lf 3408183))) (node (node (lf 253975) (lf 8265123215508996046876) (lf 253975) (lf 253975)) (node (lf 128107668906181) (lf 1008916280579457096) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930565173291) (lf 1103512761596231716) (lf 59930565173291) (lf 59930565173291)) (node (lf 3506533) (lf 7231844335302459260950) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1204359) (lf 119858311290970) (lf 8560226089090658467876) (lf 1204359)) (node (lf 10994736881380117200906) (lf 123156845903968) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085556937) (lf 8412697194487219961932) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986667575) (lf 747678904554258440) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433745) (lf 126456723234918) (lf 7969930296323065118788) (lf 1433745)) (node (lf 9224227823600260169882) (lf 1035947767908483124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 9150621013826612281444) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 111063023042568) (lf 3260681) (lf 3260681))) (node (node (lf 118759605141652) (lf 136347495776267) (lf 118759605141652) (lf 118759605141652)) (node (lf 1026932878649892996) (lf 1117015860944044086) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61029808136231) (lf 1130534358286712852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 936849886958714892) (lf 3211591) (lf 3211591))) (node (node (lf 106113677910173) (lf 112161729380404) (lf 106113677910173) (lf 106113677910173)) (node (lf 120410282221763) (lf 12885770324) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 1130531060959739942) (lf 15906676941) (lf 15906676941)) (node (lf 3482023) (lf 7969849206241004863510) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 112155286732811) (lf 8560172046994641551398) (lf 2483134469)) (node (lf 1062944631225090188) (lf 7113982004) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 126450683002964) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 936831191234035720) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1543675923) (lf 112155958018059) (lf 8781695132953935151192) (lf 1543675923)) (node (lf 105565935583390) (lf 1008908577555300406) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332287299617) (lf 137999446966280) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 1044942872669356040) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539877081226) (lf 900805692213346332) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035941177349128326) (lf 900822185693216826) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394310) (lf 1130531059885998102) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178833) (lf 828752501322055700) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 11543593014) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531337228) (lf 1035953271506518116) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909417) (lf 134706147819630) (lf 909417) (lf 909417)) (node (lf 3375485) (lf 7674593216869081333786) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1368199) (lf 12886040630) (lf 936853188446388286) (lf 1368199)) (node (lf 12550824099) (lf 918844280247222324) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 136347495776340) (lf 1777753) (lf 1777753)) (node (lf 2105533) (lf 882793492458504200) (lf 2105533) (lf 2105533))) (node (node (lf 29139004465171) (lf 119855827861590) (lf 29139004465171) (lf 29139004465171)) (node (lf 4765294659) (lf 109956934729782) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 134703730999304) (lf 7181475939) (lf 7181475939)) (node (lf 3178785) (lf 5534689831825006821388) (lf 3178785) (lf 3178785))) (node (node (lf 103914386137229) (lf 1026926278626541596) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166948361) (lf 1035930175722405946) (lf 48933166948361) (lf 48933166948361)) (node (lf 860261) (lf 1130496975696117792) (lf 860261) (lf 860261)) (node (lf 3440987) (lf 7305766418486741418004) (lf 3440987) (lf 3440987))) (node (node (lf 6778298403) (lf 12886311018) (lf 6778298403) (lf 6778298403)) (node (lf 8707800064226900869260) (lf 1117002666804412488) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 1130517868967493702) (lf 2056437) (lf 2056437)) (node (lf 112159246352395) (lf 8560036935707285307424) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 548869) (lf 11543166987) (lf 936849888569327652) (lf 548869)) (node (lf 2617548809) (lf 119858310889558) (lf 2617548809) (lf 2617548809)) (node (lf 16040714439) (lf 1117002666804592712) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 747674506507681800) (lf 2040053) (lf 2040053))) (node (node (lf 95118293049477) (lf 1035930178205564986) (lf 7674728344649111994430) (lf 95118293049477)) (node (lf 1414164371814629402) (lf 125351037141044) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107586587) (lf 1026940568922259546) (lf 6107586587) (lf 6107586587)) (node (lf 3260675) (lf 972868784883023880) (lf 3260675) (lf 3260675))) (node (node (lf 12416458903) (lf 1035951066443415563) (lf 12416458903) (lf 12416458903)) (node (lf 97926090784102505085681668) (lf 123151745466422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 1130514566540247052) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391803) (lf 6272613637970259607564) (lf 3391803) (lf 3391803))) (node (node (lf 12819112095) (lf 8412724189696705167388) (lf 12819112095) (lf 12819112095)) (node (lf 1044949476249747652) (lf 1117002671636545608) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 58830516477995) (lf 134702523793446) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424615) (lf 7969732112650693017622) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335435) (lf 126455381057638) (lf 855785095410728998) (lf 1335435)) (node (lf 6862972516324592599178) (lf 126455380787302) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008921229322191048) (lf 8412724216084984234060) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13872496543863466164312) (lf 909808493555515400) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695883) (lf 136352327884920) (lf 8781695121958818873412) (lf 1695883)) (node (lf 12953559213) (lf 1035951066443415604) (lf 12953559213) (lf 12953559213)) (node (lf 6510305367) (lf 138001460928574) (lf 6510305367) (lf 6510305367)) (node (lf 3244301) (lf 130854232637448) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 94568469659676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98530627489893313900199942) (lf 1117019159478976566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 1103473178237517846) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408201) (lf 7231799298206673846292) (lf 3408201) (lf 3408201))) (node (node (lf 123708011454623) (lf 125355869110324) (lf 123708011454623) (lf 123708011454623)) (node (lf 981897982156300426) (lf 125357211287638) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1957999) (lf 1130507971483648042) (lf 1957999) (lf 1957999)) (node (lf 3473779) (lf 8781541974282720559126) (lf 3473779) (lf 3473779)))) (node (node (node (lf 10000375941) (lf 123154362794036) (lf 8560181054193896308774) (lf 10000375941)) (node (lf 11745452199) (lf 102261695397940) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1026940568519524436) (lf 48933972254741) (lf 48933972254741)) (node (lf 9187586568371679461560) (lf 101165404733448) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5570256915) (lf 112157300195339) (lf 5570256915) (lf 5570256915)) (node (lf 106115691421881) (lf 109964048269366) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345441489) (lf 137999849668616) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293463) (lf 972886377069330440) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 1008892084880850972) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 9150485882748046737466) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1130494776270176282) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 7231871355800711905300) (lf 3375445) (lf 3375445))) (node (node (lf 11208532131) (lf 981886984891613242) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 1117019164310962278) (lf 114912724082829) (lf 114912724082829)) (node (lf 860241) (lf 1130517868430622782) (lf 860241) (lf 860241)) (node (lf 3473789) (lf 7305793443383040573466) (lf 3473789) (lf 3473789)))) (node (node (node (lf 106507) (lf 9060401206) (lf 909834889216999492) (lf 106507)) (node (lf 1387172460461703204) (lf 1008916274136809524) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287348809) (lf 119853881704534) (lf 53332287348809) (lf 53332287348809)) (node (lf 1941725) (lf 972865486348091400) (lf 1941725) (lf 1941725))) (node (node (lf 46732801122309) (lf 126450683002887) (lf 46732801122309) (lf 46732801122309)) (node (lf 6644359235) (lf 109958276907062) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 138002668584968) (lf 15504023779) (lf 15504023779)) (node (lf 3326241) (lf 828743704692031500) (lf 3326241) (lf 3326241))) (node (node (lf 8117414157133615939724) (lf 900805693153017884) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729796874249) (lf 981886980462428218) (lf 57729796874249) (lf 57729796874249)) (node (lf 860233) (lf 1130534359092019232) (lf 860233) (lf 860233)) (node (lf 3162463) (lf 7453376399873705295892) (lf 3162463) (lf 3162463))) (node (node (lf 125905692565637) (lf 1008916279237279816) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 1035937872303800392) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1130534361642156102) (lf 2056439) (lf 2056439)) (node (lf 136348502523915) (lf 8560145022098342395936) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 548899) (lf 109962706608200) (lf 7674701308757696561188) (lf 548899)) (node (lf 7046750217) (lf 11543593046) (lf 7046750217) (lf 7046750217)) (node (lf 5436465225) (lf 1117004865827668044) (lf 5436465225) (lf 5436465225)) (node (lf 8121147495) (lf 891789696731021320) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 109964048785480) (lf 7969930293024530235454) (lf 6346382602072256233604)) (node (lf 105015911276715) (lf 119852807929908) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 1117012562409242714) (lf 120410684874907) (lf 120410684874907)) (node (lf 3416479) (lf 855777391849848840) (lf 3416479) (lf 3416479))) (node (node (lf 14563942549) (lf 1117015860944044043) (lf 14563942549) (lf 14563942549)) (node (lf 125907840344261) (lf 136347495612470) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 1130488178797658132) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522875) (lf 7231871351402665394188) (lf 3522875) (lf 3522875))) (node (node (lf 855771900802187414) (lf 1026906484061798428) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1663051) (lf 1026932878112227404) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 1130511269750145062) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3441003) (lf 7674593214670058078230) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597603) (lf 136350985551883) (lf 936849888703545382) (lf 1597603)) (node (lf 837765199679471754) (lf 12885344308) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1008921229322158224) (lf 1026932872340865100) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956300009) (lf 693636807732150280) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1433759) (lf 1008916276754251848) (lf 8560226107782356140102) (lf 1433759)) (node (lf 1564735) (lf 1117018059967332404) (lf 1564735) (lf 1564735)) (node (lf 6510272543) (lf 134700106678280) (lf 6510272543) (lf 6510272543)) (node (lf 3211535) (lf 936853181466918920) (lf 3211535) (lf 3211535))) (node (node (lf 102814874558611) (lf 94568469839900) (lf 102814874558611) (lf 102814874558611)) (node (lf 98531217821735768159698950) (lf 105565599203386) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 1103489670912180246) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260747) (lf 828747003763834900) (lf 3260747) (lf 3260747))) (node (node (lf 106113677893777) (lf 12886310966) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535388921925) (lf 1008926176184107098) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960551) (lf 1130531061228175402) (lf 7449960551) (lf 7449960551)) (node (lf 3408249) (lf 6125039693076896153626) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221666949) (lf 126450682724363) (lf 8560262118987189125158) (lf 13221666949)) (node (lf 16040452263) (lf 12885590068) (lf 16040452263) (lf 16040452263)) (node (lf 12544308434414017740820) (lf 1035951066443415636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 25502318700) (lf 936833390257324040) (lf 25502318700) (lf 25502318700))) (node (node (lf 14161191059) (lf 5772050443) (lf 14161191059) (lf 14161191059)) (node (lf 141300197695649) (lf 119859653066806) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214430691536) (lf 16443179016) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3244315) (lf 972888576092618760) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 1116978477548355612) (lf 88521223397525) (lf 88521223397525)) (node (lf 44535120453641) (lf 102260353433658) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274597) (lf 1130511268944838682) (lf 7047274597) (lf 7047274597)) (node (lf 3490133) (lf 8560036929110215540756) (lf 3490133) (lf 3490133))) (node (node (lf 11476983971) (lf 109964049088584) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301381) (lf 8486421118188385828936) (lf 121510062301381) (lf 121510062301381)) (node (lf 974947) (lf 1103490773510832196) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 7969930273233320935450) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155211) (lf 126453166161974) (lf 1071964475802632260) (lf 1155211)) (node (lf 30239992635415) (lf 1117002666804314164) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 123152416637014) (lf 66526963769429) (lf 66526963769429)) (node (lf 974911) (lf 855774093314916360) (lf 974911) (lf 974911))) (node (node (lf 85771907383428) (lf 7114244107) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235326147) (lf 1008918473160097846) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 134705744510984) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 7453151215494289850380) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 918820093004709916) (lf 2214846491) (lf 2214846491)) (node (lf 114912455614661) (lf 1008908578226700346) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 1130507971080994852) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342687) (lf 7674755343157132083220) (lf 3342687) (lf 3342687))) (node (node (lf 1026915284114751620) (lf 1117002670294368328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 8412697192288196706376) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 1130531063778312272) (lf 2056419) (lf 2056419)) (node (lf 900805696441352220) (lf 7969903254934091546656) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1204357) (lf 11543863380) (lf 7674737337554715590692) (lf 1204357)) (node (lf 860169) (lf 119858311020634) (lf 860169) (lf 860169)) (node (lf 12396644407632502292552) (lf 1035940071327055948) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 974935) (lf 1044912086343319560) (lf 974935) (lf 974935))) (node (node (lf 1216014782356865030) (lf 12886007894) (lf 7969885260326791331908) (lf 1216014782356865030)) (node (lf 9224227824150620029098) (lf 7114244148) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224362949183415074970) (lf 1035951066711900256) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 1044928579017981960) (lf 3383707) (lf 3383707))) (node (node (lf 118757994446996) (lf 126450951569419) (lf 118757994446996) (lf 118757994446996)) (node (lf 1026932878649893058) (lf 1117012562409111606) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 1130496974890811412) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 8560036924712169029644) (lf 3547567) (lf 3547567))) (node (node (lf 1297089471455674396) (lf 1116978477548781596) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 99739700883462732043010058) (lf 119859653066836) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742797) (lf 1130514568285077542) (lf 7315742797) (lf 7315742797)) (node (lf 3375473) (lf 891813891356016662) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1409359877) (lf 12886007860) (lf 8560145025396877279270) (lf 1409359877)) (node (lf 103915460010125) (lf 119852807667764) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1117004865827848268) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 101165136265224) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805715085) (lf 109958276907019) (lf 7969930299621600002122) (lf 10805715085)) (node (lf 106115691405487) (lf 900822184887795766) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 137998775795720) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 891820483057057800) (lf 3326223) (lf 3326223))) (node (node (lf 6862900449933387776138) (lf 981870486713958428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 927851487757353094) (lf 1026926280639807546) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 127008828350631) (lf 1130514567211335702) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 828750302298767380) (lf 3391821) (lf 3391821))) (node (node (lf 15101075617) (lf 11543429174) (lf 15101075617) (lf 15101075617)) (node (lf 12249124497688531386436) (lf 1117012567241195610) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407076245678) (lf 134703463465030) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506553) (lf 6125057707475405668378) (lf 3506553) (lf 3506553)))) (node (node (node (lf 188423) (lf 136347495333899) (lf 8560172049193664806954) (lf 188423)) (node (lf 3959857203) (lf 125357211287604) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 125351439925332) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056381) (lf 747685501624123400) (lf 2056381) (lf 2056381))) (node (node (lf 12013756563) (lf 7114227723) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620231151776) (lf 12885770294) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1153045214162190496) (lf 138001863180296) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391773) (lf 1071971067906097160) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186389) (lf 9150422815860589019164) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933703852101) (lf 102261695610938) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121032807) (lf 1130517866014703642) (lf 8121032807) (lf 8121032807)) (node (lf 3277145) (lf 891813891221798932) (lf 3277145) (lf 3277145))) (node (node (lf 15235113123) (lf 119859653738586) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323533) (lf 1008916274136907848) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 1103512763743715396) (lf 811059) (lf 811059)) (node (lf 9060122635) (lf 828753601639006240) (lf 9060122635) (lf 9060122635)))) (node (node (node (lf 1155085) (lf 136347495350283) (lf 1044943977549987910) (lf 1155085)) (node (lf 11437512784544503578646) (lf 1008918473160097844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987481672) (lf 1117018059967332438) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 17249018049) (lf 1044925280483049480) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256777031044682629126) (lf 1008926172358901850) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14161633475) (lf 1117004865827602486) (lf 14161633475) (lf 14161633475)) (node (lf 107598678058756990325784612) (lf 1130484879725854732) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473717) (lf 8781316788803793485836) (lf 3473717) (lf 3473717))) (node (node (lf 2080595991) (lf 1008892084881113116) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035271) (lf 9150620990736868098106) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 1130514568150859812) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375461) (lf 5903651740395191353366) (lf 3375461) (lf 3375461))) (node (node (lf 10847144912192639614982) (lf 112161729626188) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 647239) (lf 8486511190180933402696) (lf 647239) (lf 647239)) (node (lf 1859763) (lf 1071984262515638376) (lf 1859763) (lf 1859763)) (node (lf 1008892084880637963) (lf 8781695102167609573408) (lf 1008892084880637963) (lf 1008892084880637963)))))) (node (node (node (node (node (lf 90117) (lf 1116978478823964700) (lf 855785095276511268) (lf 90117)) (node (lf 126455515504774) (lf 126455380754516) (lf 126455515504774) (lf 126455515504774)) (node (lf 16040730831) (lf 9150611991234194735176) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 693631310173929480) (lf 958565) (lf 958565))) (node (node (lf 95118293082253) (lf 102260353220619) (lf 1071971072872398928) (lf 95118293082253)) (node (lf 34638576115755) (lf 5772050484) (lf 34638576115755) (lf 34638576115755)) (node (lf 136354476007624) (lf 8486511200076538052698) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195139) (lf 891803990382395400) (lf 3195139) (lf 3195139))) (node (node (lf 10805764245) (lf 1117012563684425818) (lf 10805764245) (lf 10805764245)) (node (lf 55530505183301) (lf 7114227766) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 1130494775330652172) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424567) (lf 6272586616372495335436) (lf 3424567) (lf 3424567))) (node (node (lf 516127) (lf 8412697168098940895260) (lf 516127) (lf 516127)) (node (lf 128107668971721) (lf 1026930679088971848) (lf 128107668971721) (lf 128107668971721)) (node (lf 59930564976683) (lf 1130534359360454692) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539301) (lf 7674566193072293806102) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335431) (lf 123156846174304) (lf 8781587017975575740452) (lf 1335431)) (node (lf 102816082665643) (lf 1117015864433901664) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724066449) (lf 8486484170782192386124) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130791) (lf 101165002031112) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 12885770247) (lf 8560226106682844512324) (lf 1695889)) (node (lf 12953559227) (lf 119853881704500) (lf 12953559227) (lf 12953559227)) (node (lf 15101305037) (lf 1117018059967381604) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 114361557975048) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 136348770959466) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1035953265466703926) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1130488178931875862) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 8560172032700990390284) (lf 3227975) (lf 3227975))) (node (node (lf 123705863954589) (lf 11543429172) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410416439491) (lf 136352327729236) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676909) (lf 1103512761730449446) (lf 15906676909) (lf 15906676909)) (node (lf 3506545) (lf 7674728322658879438870) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630618117) (lf 5637570571) (lf 7453376409769309945894) (lf 4630618117)) (node (lf 1062952877763674252) (lf 136347495350324) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14698569875) (lf 7114244180) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360920) (lf 972859988789870600) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1812111379) (lf 981896878281670732) (lf 1812111379) (lf 1812111379)) (node (lf 864796144299262110) (lf 1026922976333217846) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401054597152) (lf 134701180551176) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211543) (lf 1071964470836232200) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 918820090991263772) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 900822185827434554) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1130534358420930582) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211601) (lf 7305649324896429572116) (lf 3211601) (lf 3211601))) (node (node (lf 3422855203) (lf 136350985551926) (lf 3422855203) (lf 3422855203)) (node (lf 114912724082885) (lf 125357211336804) (lf 114912724082885) (lf 114912724082885)) (node (lf 909393) (lf 1130511271360757822) (lf 909393) (lf 909393)) (node (lf 3391869) (lf 882806692369694746) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1630343) (lf 109955995058183) (lf 972881985465417790) (lf 1630343)) (node (lf 12550824083) (lf 109956800512052) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 1008926169741606998) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007277) (lf 891800691847462920) (lf 2007277) (lf 2007277))) (node (node (lf 46732801122323) (lf 119852807929867) (lf 46732801122323) (lf 46732801122323)) (node (lf 5033730115) (lf 1008916274136809526) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 138002265882632) (lf 7181492323) (lf 7181492323)) (node (lf 3211553) (lf 6051198665889813790732) (lf 3211553) (lf 3211553))) (node (node (lf 6936696433977169445004) (lf 1035933477881298972) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259970569) (lf 102261695627322) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032805) (lf 1130507970812559392) (lf 8121032805) (lf 8121032805)) (node (lf 3473755) (lf 7305793440084505690132) (lf 3473755) (lf 3473755))) (node (node (lf 3557072901) (lf 136352328155256) (lf 3557072901) (lf 3557072901)) (node (lf 8707854109071898132620) (lf 981894675970048072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 1103509465343000646) (lf 2007267) (lf 2007267)) (node (lf 9060384779) (lf 8781397864592202580000) (lf 9060384779) (lf 9060384779))))) (node (node (node (node (lf 548871) (lf 11543863350) (lf 972878685588357156) (lf 548871)) (node (lf 7046750245) (lf 123156845822038) (lf 7046750245) (lf 7046750245)) (node (lf 1071971074416656582) (lf 1008918473160163404) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007269) (lf 765688905285599240) (lf 2007269) (lf 2007269))) (node (node (lf 112710479093893) (lf 102263910383674) (lf 7969876249829001691198) (lf 112710479093893)) (node (lf 1414162721943142426) (lf 126450682986548) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6107521051) (lf 9150612001129799385178) (lf 6107521051) (lf 6107521051)) (node (lf 3285391) (lf 1044926379994693640) (lf 3285391) (lf 3285391))) (node (node (lf 14563942551) (lf 123154362876000) (lf 14563942551) (lf 14563942551)) (node (lf 97926681079912863791333380) (lf 125351037157430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 1103512759985618956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 7010483400919983849484) (lf 3440955) (lf 3440955))) (node (node (lf 10671579287) (lf 8486511165991677591580) (lf 10671579287) (lf 10671579287)) (node (lf 1044953874296258756) (lf 112163071623244) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13355938164705535475786) (lf 138001058676774) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3457383) (lf 828753600967917590) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597579) (lf 11543592971) (lf 882806693175001126) (lf 1597579)) (node (lf 783720904639398026) (lf 1117019162968784998) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8265082710607389065360) (lf 8486511192379956658252) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693419988264583272) (lf 936830091722391560) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302663) (lf 918844284206678088) (lf 8560199086184591867974) (lf 1302663)) (node (lf 12953559197) (lf 123152416636980) (lf 12953559197) (lf 12953559197)) (node (lf 794715) (lf 138001997799494) (lf 794715) (lf 794715)) (node (lf 3260685) (lf 882809985133166600) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 94568469676060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217785703672605851654) (lf 136347495776310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 1130494776001740822) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457353) (lf 7305586274501646270484) (lf 3457353) (lf 3457353))) (node (node (lf 10805813393) (lf 11543593012) (lf 10805813393) (lf 10805813393)) (node (lf 981896882577490058) (lf 126456722931798) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449960551) (lf 1130512369530224682) (lf 7449960551) (lf 7449960551)) (node (lf 3506547) (lf 7969930271034297679894) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074117765) (lf 123151745187851) (lf 8781559997477323096102) (lf 11074117765)) (node (lf 12819226795) (lf 1116994970222805044) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623812) (lf 119853881704532) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445854496202495295672) (lf 882790193923571720) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10134659219) (lf 1117004865827602443) (lf 10134659219) (lf 10134659219)) (node (lf 106115691389089) (lf 112163071557686) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622460577) (lf 134701583253512) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326231) (lf 1044943972181000200) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 1026906483658768412) (lf 18143888187405) (lf 18143888187405)) (node (lf 40136939708425) (lf 8043699252721969889338) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 1130496975293464602) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 7305658332095684329492) (lf 3391829) (lf 3391829))) (node (node (lf 11476967587) (lf 1008908582655885370) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849541) (lf 136352327729258) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657385143260479568) (lf 1044939575007182910) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3506557) (lf 7674728324857902694426) (lf 3506557) (lf 3506557)))) (node (node (node (lf 221195) (lf 123154362794038) (lf 936856486981271620) (lf 221195)) (node (lf 1387172460461703188) (lf 1026930672914726964) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769431) (lf 1117012562409111638) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941693) (lf 1044923081459761160) (lf 1941693) (lf 1941693))) (node (node (lf 10182981046450943836164) (lf 126452897726550) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13356277955) (lf 1117002666804314166) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 118755108257800) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 7010429357724455305228) (lf 3309863) (lf 3309863))) (node (node (lf 8117414155484147122316) (lf 8412616103305648078876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745161) (lf 9150566947541339553850) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032777) (lf 1103473179177041956) (lf 8121032777) (lf 8121032777)) (node (lf 3244383) (lf 7674737328758622568468) (lf 3244383) (lf 3244383))) (node (node (lf 94569074278532) (lf 1026930677746794568) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 109958277021768) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1130517869235929162) (lf 2023651) (lf 2023651)) (node (lf 94568469200907) (lf 7969876233336327274528) (lf 94568469200907) (lf 94568469200907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109962706640968) (lf 8560145024297365651492) (lf 77978150488493595035746308)) (node (lf 303113) (lf 136350985551958) (lf 303113) (lf 303113)) (node (lf 5436448841) (lf 981896874993303628) (lf 5436448841) (lf 5436448841)) (node (lf 8121147479) (lf 909804095508938760) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 109964048269323) (lf 8560226103384309628990) (lf 7526974222789667537028)) (node (lf 105015911276699) (lf 123151745466420) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126020867820241098) (lf 8486529217773582450784) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3482023) (lf 882798990016725000) (lf 3482023) (lf 3482023))) (node (node (lf 14564139157) (lf 1117015862219309152) (lf 14564139157) (lf 14564139157)) (node (lf 112713432342661) (lf 1008926169741606966) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003056068993060733092) (lf 1130491477332590612) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277119) (lf 7305658327697637818380) (lf 3277119) (lf 3277119))) (node (node (lf 1318945) (lf 9150611967044938924060) (lf 1318945) (lf 1318945)) (node (lf 58829174317131) (lf 1035940077366984780) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941613) (lf 1103490771497566246) (lf 1941613) (lf 1941613)) (node (lf 3457387) (lf 7969741119849947774998) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7158066364012550996100) (lf 136350985707640) (lf 972878685722574886) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 109955995058228) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229187940496) (lf 9150611993433217990732) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956299993) (lf 720658405899026440) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1695903) (lf 1008916274136809483) (lf 8560262136579375169606) (lf 1695903)) (node (lf 4228341815) (lf 1117019159478976564) (lf 4228341815) (lf 4228341815)) (node (lf 745559) (lf 137998641561608) (lf 745559) (lf 745559)) (node (lf 3244303) (lf 972881979022753800) (lf 3244303) (lf 3244303))) (node (node (lf 120407060603027) (lf 1116987276057837596) (lf 120407060603027) (lf 120407060603027)) (node (lf 113812943986883) (lf 105565599219770) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805324288199) (lf 1130511268676403222) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293515) (lf 7010456383720266088468) (lf 3293515) (lf 3293515))) (node (node (lf 123705863938193) (lf 109962706092086) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921869) (lf 1026940574693621850) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040902862) (lf 1130534359763107882) (lf 16040902862) (lf 16040902862)) (node (lf 3424633) (lf 6272613645666841002010) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221798021) (lf 9060565044) (lf 8781623047872106397734) (lf 13221798021)) (node (lf 16040583343) (lf 12885606452) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486509076) (lf 123152416637012) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105595) (lf 972862187813158920) (lf 2105595) (lf 2105595))) (node (node (lf 10403111059) (lf 123154362794068) (lf 10403111059) (lf 10403111059)) (node (lf 869299194305118368) (lf 123158187999286) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1013430876934635680) (lf 16845832200) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277083) (lf 1044946171204288520) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 864793393505976348) (lf 88521223397517) (lf 88521223397517)) (node (lf 57730333745223) (lf 1008908577555513402) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032807) (lf 1103490770692259866) (lf 8121032807) (lf 8121032807)) (node (lf 3539285) (lf 8781397857995132813332) (lf 3539285) (lf 3539285))) (node (node (lf 12013854883) (lf 112163072344140) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323589) (lf 918844282260521032) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 1103496271069052996) (lf 974931) (lf 974931)) (node (lf 3408255) (lf 8560226083593100328986) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1269899) (lf 7113981963) (lf 909835988728627270) (lf 1269899)) (node (lf 34638307581975) (lf 112155823800372) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 1117015860944044118) (lf 66526426865737) (lf 66526426865737)) (node (lf 909375) (lf 891802890870751240) (lf 909375) (lf 909375))) (node (node (lf 1237015) (lf 136348502523990) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 1026932871938015286) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 138004279394312) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 7674512144379207122956) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 9150503880653881835548) (lf 2214846487) (lf 2214846487)) (node (lf 119310502125765) (lf 9150593969139103825978) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835899593) (lf 1103489671851704356) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408225) (lf 7969930269934786052116) (lf 3408225) (lf 3408225))) (node (node (lf 125355869642884) (lf 1008918478260535372) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 981894677043822664) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 1103512764549021776) (lf 2056403) (lf 2056403)) (node (lf 918820090991050763) (lf 7969930276531855818784) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 1335429) (lf 11543830614) (lf 7969885242734605287460) (lf 1335429)) (node (lf 1400875) (lf 1117012565899018330) (lf 1400875) (lf 1400875)) (node (lf 114912858317001) (lf 112157300277324) (lf 114912858317001) (lf 114912858317001)) (node (lf 974903) (lf 675621309442588680) (lf 974903) (lf 974903))) (node (node (lf 1187979) (lf 123158188318816) (lf 8560181070686570725444) (lf 1187979)) (node (lf 9224227824150620029082) (lf 136347495612468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020317460381850) (lf 9150621011627589025888) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178761) (lf 104465953177608) (lf 3178761) (lf 3178761))) (node (node (lf 972878685320429716) (lf 126453166194790) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 918844288368394372) (lf 1026943867054456886) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616135) (lf 1130514567077117972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195205) (lf 882806691430170636) (lf 3195205) (lf 3195205))) (node (node (lf 158336117121054) (lf 11543167028) (lf 158336117121054) (lf 158336117121054)) (node (lf 99740291179273090748661770) (lf 123158187999316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893029) (lf 1103496269055787046) (lf 893029) (lf 893029)) (node (lf 3408241) (lf 1044936278686892054) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483101701) (lf 12885327883) (lf 7305793449980110340134) (lf 2483101701)) (node (lf 130303739076749) (lf 123151745204276) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 119852807929940) (lf 5704933443) (lf 5704933443)) (node (lf 141303956185305) (lf 882787994900283400) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14026940557) (lf 1117002667811340360) (lf 8560226109981379395658) (lf 14026940557)) (node (lf 106115691405471) (lf 918836583665713206) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510288977) (lf 134700509380616) (lf 6510288977) (lf 6510288977)) (node (lf 3178773) (lf 909834881834975240) (lf 3178773) (lf 3178773))) (node (node (lf 8043492070650799079562) (lf 1116978477548339228) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8486430125394151096454) (lf 1035933479894564922) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 1130517865746268182) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440973) (lf 7010483405318030360596) (lf 3440973) (lf 3440973))) (node (node (lf 123708011454609) (lf 119858310889526) (lf 123708011454609) (lf 123708011454609)) (node (lf 100344827885064449117683724) (lf 1026943873228505184) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407076245678) (lf 114361558278224) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539321) (lf 7305649328194964455450) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 136348770959412) (lf 8560181056392919564330) (lf 319495)) (node (lf 3557187603) (lf 126456722931764) (lf 3557187603) (lf 3557187603)) (node (lf 47834326425623) (lf 1117018059967332436) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105589) (lf 765699900402040840) (lf 2105589) (lf 2105589))) (node (node (lf 14161240211) (lf 136348502523988) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620231119008) (lf 136352327729206) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746396616225063072) (lf 108859503460360) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3440925) (lf 1044953867785797640) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230805) (lf 105563585953820) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874309) (lf 1116994970223018042) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274569) (lf 1103509462390210586) (lf 7047274569) (lf 7047274569)) (node (lf 3342681) (lf 936849887495585812) (lf 3342681) (lf 3342681))) (node (node (lf 8338730055520019054755) (lf 123158188621920) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886822541) (lf 1026930672914825288) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 1130534361507938372) (lf 679987) (lf 679987)) (node (lf 9060139019) (lf 7231871362397781671968) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 1206980094170578948) (lf 136348770959414) (lf 1071965575314260038) (lf 1206980094170578948)) (node (lf 11437512780695877238806) (lf 1026932871938015284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 126450951569494) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248821441) (lf 765703198936973320) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256777044239291965446) (lf 1008926169741606923) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15235375299) (lf 5772050486) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076771388835266596) (lf 1130488178260787212) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506485) (lf 5682272791614206427148) (lf 3506485) (lf 3506485))) (node (node (lf 4228112411) (lf 1026906483659030556) (lf 4228112411) (lf 4228112411)) (node (lf 128107668906183) (lf 1116994970223198266) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355080093896) (lf 1103496268921569316) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391845) (lf 6051225692985136201750) (lf 3391845) (lf 3391845))) (node (node (lf 127005338427555) (lf 1117004869317623884) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449731143) (lf 1008916274808094792) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 1103512766159634536) (lf 1728691) (lf 1728691)) (node (lf 1026906486276390940) (lf 828753601907441700) (lf 1026906486276390940) (lf 1026906486276390940)))))) (node (node (node (node (node (lf 155653) (lf 11543150603) (lf 882806693040783396) (lf 155653)) (node (lf 1035923583015338118) (lf 11543593044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 1035937872572366920) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 720652908340805640) (lf 958549) (lf 958549))) (node (node (lf 112710479126669) (lf 1008908580172857402) (lf 1071975470918910040) (lf 112710479126669)) (node (lf 34638576050203) (lf 119852807913524) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 1008926170412744794) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 909818389160312840) (lf 3219847) (lf 3219847))) (node (node (lf 12416376981) (lf 1026943869403299936) (lf 12416376981) (lf 12416376981)) (node (lf 55531042054213) (lf 136347495596086) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1130496974353940492) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 7010456379322219577356) (lf 3522871) (lf 3522871))) (node (node (lf 10805829787) (lf 981870487788011548) (lf 10805829787) (lf 10805829787)) (node (lf 8560262142083443769540) (lf 1035937878343729224) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 61030076801067) (lf 1130496976098770982) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359079) (lf 7969714098252183502870) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597575) (lf 125355869110283) (lf 8560262117887677497380) (lf 1597575)) (node (lf 102815948431523) (lf 125355869159524) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085556881) (lf 981896876067078220) (lf 123709085556881) (lf 123709085556881)) (node (lf 16645021926) (lf 882786895388639240) (lf 16645021926) (lf 16645021926))) (node (node (lf 1302667) (lf 12885770251) (lf 8560262135479863541828) (lf 1302667)) (node (lf 12685107373) (lf 1117012562409111604) (lf 12685107373) (lf 12685107373)) (node (lf 15101304989) (lf 1117019159479009382) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 118759604551688) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 94568469413916) (lf 50031738724379) (lf 50031738724379)) (node (lf 47834058006599) (lf 125351439925302) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798886) (lf 1130491477466808342) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 5682272796012252938260) (lf 3260743) (lf 3260743))) (node (node (lf 12953329823) (lf 119858310889524) (lf 12953329823) (lf 12953329823)) (node (lf 8043708269824413548682) (lf 119859653066838) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 1130534359494672422) (lf 15906480301) (lf 15906480301)) (node (lf 3359091) (lf 7969876227838769135638) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630683653) (lf 9060401204) (lf 7674737338654227218470) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 105565598990388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119860928987282) (lf 136347495612500) (lf 119860928987282) (lf 119860928987282)) (node (lf 9445854497302812360888) (lf 1044917583901540360) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1812127763) (lf 1008918473160097803) (lf 1812127763) (lf 1812127763)) (node (lf 105565935485086) (lf 102261695397942) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709890961617) (lf 137999715434504) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 909835981346619400) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 85767678771228) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453701) (lf 8265042167208377647162) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 1130491477735243802) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244369) (lf 7674584206371291693076) (lf 3244369) (lf 3244369))) (node (node (lf 6644080675) (lf 105565599924282) (lf 6644080675) (lf 6644080675)) (node (lf 121510062301387) (lf 1117018064799334500) (lf 121510062301387) (lf 121510062301387)) (node (lf 893033) (lf 1130512370872401982) (lf 893033) (lf 893033)) (node (lf 3416479) (lf 891813891624452122) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989884648439812) (lf 109960223064118) (lf 1071961177267748926) (lf 1188989884648439812)) (node (lf 102266595197074) (lf 109956934729780) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106603593) (lf 1026940568519524438) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007261) (lf 909815090625380360) (lf 2007261) (lf 2007261))) (node (node (lf 46731190509573) (lf 123154362794070) (lf 46731190509573) (lf 46731190509573)) (node (lf 5033746499) (lf 1026930672914726966) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 114357061681160) (lf 6913024067) (lf 6913024067)) (node (lf 3244321) (lf 6124985642184786214924) (lf 3244321) (lf 3244321))) (node (node (lf 8117288054694580748428) (lf 105563586117660) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333810761) (lf 1116994970223034426) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032777) (lf 1130514567882424352) (lf 8121032777) (lf 8121032777)) (node (lf 3490139) (lf 7674728321559367811092) (lf 3490139) (lf 3490139))) (node (node (lf 6778429477) (lf 918844286689706056) (lf 6778429477) (lf 6778429477)) (node (lf 8707854107422429315212) (lf 1008916274136924232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 1130531063107223622) (lf 2007251) (lf 2007251)) (node (lf 9060401163) (lf 891813892027105312) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 286739) (lf 102266124582923) (lf 1044936279626416164) (lf 286739)) (node (lf 319497) (lf 125355869110358) (lf 319497) (lf 319497)) (node (lf 1712209) (lf 1035940071327039564) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 101164465094664) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835717) (lf 1116994970222805003) (lf 7969885257028256448574) (lf 112711552835717)) (node (lf 105016045559963) (lf 7114227764) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558295504352788506) (lf 1035947768177016922) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3318163) (lf 1071947978161569800) (lf 3318163) (lf 3318163))) (node (node (lf 14564139159) (lf 123152416636939) (lf 14564139159) (lf 14564139159)) (node (lf 125907571876035) (lf 126450683002934) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 1130534357749841932) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473723) (lf 6125057699778824273932) (lf 3473723) (lf 3473723))) (node (node (lf 12819095707) (lf 1008892085552283676) (lf 12819095707) (lf 12819095707)) (node (lf 1044953874766045382) (lf 112163071639628) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13355938164705535475754) (lf 1130507971215212582) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3359083) (lf 7231871356900223533078) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335443) (lf 11543863402) (lf 891813892429758502) (lf 1335443)) (node (lf 837765199746654346) (lf 136350985551978) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 941365585509941392) (lf 9150593979034708475980) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988264583256) (lf 972858889278226440) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433735) (lf 109960223162440) (lf 8781560015069509140550) (lf 1433735)) (node (lf 12684992669) (lf 1117015860944044084) (lf 12684992669) (lf 12684992669)) (node (lf 6510272591) (lf 134699569741832) (lf 6510272591) (lf 6510272591)) (node (lf 3293453) (lf 891817184522125320) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 981879287236476956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821732469624815622) (lf 900825491073204282) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726957799) (lf 1130496975025029142) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162443) (lf 6125012668180596998164) (lf 3162443) (lf 3162443))) (node (node (lf 12953329821) (lf 136350985551924) (lf 12953329821) (lf 12953329821)) (node (lf 981897982089117834) (lf 12885770326) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 909419) (lf 1130514568553513002) (lf 909419) (lf 909419)) (node (lf 3252619) (lf 8781623039076013375510) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 123154631229492) (lf 7969930279830390702118) (lf 13221601413)) (node (lf 16040452267) (lf 109964048269364) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486623764) (lf 1117012562409111636) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056411) (lf 891797393312530440) (lf 2056411) (lf 2056411))) (node (node (lf 10403094675) (lf 1117004867103031372) (lf 10403094675) (lf 10403094675)) (node (lf 141300197744825) (lf 12885590070) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441441) (lf 138000118136840) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162395) (lf 1071965570347876360) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305635340) (lf 1035913683047727132) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 48933703852103) (lf 8265060181606887161914) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 138001058578458) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 7674593213570546450452) (lf 3424597) (lf 3424597))) (node (node (lf 12013838499) (lf 102266124976186) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 8043699260418551283784) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 1130531062570352702) (lf 974965) (lf 974965)) (node (lf 3539325) (lf 8560172040397571784730) (lf 3539325) (lf 3539325)))) (node (node (node (lf 352267) (lf 125353654517814) (lf 972885284000301124) (lf 352267)) (node (lf 11363716796102272647188) (lf 1035937872303685684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882121) (lf 1026943867054456918) (lf 66526426882121) (lf 66526426882121)) (node (lf 1810621) (lf 747687700647411720) (lf 1810621) (lf 1810621))) (node (node (lf 10537312403) (lf 126450683002891) (lf 10537312403) (lf 10537312403)) (node (lf 13624713411) (lf 112155958018102) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 134704670638088) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411))) (node (node (lf 8117414157133615890572) (lf 900805694495195164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99135754527527676485877768) (lf 8412724206189379584058) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835916005) (lf 1130494776941264932) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277151) (lf 7969885233938512265236) (lf 3277151) (lf 3277151))) (node (node (lf 125355869642914) (lf 1035937877001551944) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 1117002666804428872) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 1130534361910591562) (lf 2023635) (lf 2023635)) (node (lf 94568470110236) (lf 8560172043696106668064) (lf 94568470110236) (lf 94568470110236))))) (node (node (node (node (lf 1106053) (lf 112161729896524) (lf 7674728330355460833316) (lf 1106053)) (node (lf 860197) (lf 1008926174841929818) (lf 860197) (lf 860197)) (node (lf 6510223437) (lf 1008918473160179788) (lf 6510223437) (lf 6510223437)) (node (lf 8121147447) (lf 936825693675814920) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 12886007892) (lf 8560262132181328658494) (lf 7527046280383705464964)) (node (lf 105015911211163) (lf 125351037157428) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126020867820241050) (lf 1026943867457142880) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3514795) (lf 891806189405683720) (lf 3514795) (lf 3514795))) (node (node (lf 14564139169) (lf 125351439925259) (lf 14564139169) (lf 14564139169)) (node (lf 125907571875973) (lf 1026940568519524406) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074083391570215076) (lf 1103473178103300116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309887) (lf 7453232280287582666764) (lf 3309887) (lf 3309887))) (node (node (lf 158331889238044) (lf 1035913683316555804) (lf 158331889238044) (lf 158331889238044)) (node (lf 58829979623499) (lf 112163071803468) (lf 58829979623499) (lf 58829979623499)) (node (lf 893035) (lf 1130512369261789222) (lf 893035) (lf 893035)) (node (lf 3506539) (lf 8781397859094644441110) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1089541) (lf 102258474123275) (lf 1044936279760633894) (lf 1089541)) (node (lf 95119232770189) (lf 5637586996) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1035940071595622476) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 738672804676943880) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1695919) (lf 1026930675263766600) (lf 8781623065464292442182) (lf 1695919)) (node (lf 4228309023) (lf 136347495776308) (lf 4228309023) (lf 4228309023)) (node (lf 712783) (lf 82471224000520) (lf 712783) (lf 712783)) (node (lf 3260687) (lf 1044939574134423560) (lf 3260687) (lf 3260687))) (node (node (lf 120409073885339) (lf 105563585675292) (lf 120409073885339) (lf 120409073885339)) (node (lf 127007083520195) (lf 981890284366020666) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 1103490770423824406) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342667) (lf 7305604288900155785236) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454621) (lf 112161729380406) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336231399437) (lf 1035947773948379226) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902830) (lf 138001461477438) (lf 16040902830) (lf 16040902830)) (node (lf 3449251) (lf 7010483408616565243930) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 7113965579) (lf 8781695105466144456742) (lf 1105927)) (node (lf 1466419) (lf 119859653066804) (lf 1466419) (lf 1466419)) (node (lf 5973401671) (lf 1117015860944044116) (lf 5973401671) (lf 5973401671)) (node (lf 2056429) (lf 1044919782924828680) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 125353386082388) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231151800) (lf 125357211287606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214430691488) (lf 138001460477960) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3293467) (lf 972891874627551240) (lf 3293467) (lf 3293467))) (node (node (lf 103914654638235) (lf 8264979100320919928860) (lf 103914654638235) (lf 103914654638235)) (node (lf 48933166964745) (lf 1026922976333430842) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274569) (lf 1130512368456482842) (lf 7047274569) (lf 7047274569)) (node (lf 3178841) (lf 855785094202769428) (lf 3178841) (lf 3178841))) (node (node (lf 15235080355) (lf 12886310996) (lf 15235080355) (lf 15235080355)) (node (lf 114912724033677) (lf 9150503904843137646664) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 1103509465208782916) (lf 974899) (lf 974899)) (node (lf 3441023) (lf 6125057710773940551712) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1400971) (lf 9329000502) (lf 936857586492899398) (lf 1400971)) (node (lf 65424633159703) (lf 112155958018100) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769417) (lf 1035953265466703958) (lf 66526963769417) (lf 66526963769417)) (node (lf 210014640652350) (lf 936838887815544840) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 47832447049751) (lf 136347495612427) (lf 47832447049751) (lf 47832447049751)) (node (lf 14161600707) (lf 1035940071326974006) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 134706147213320) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391797) (lf 7969660049559096819724) (lf 3391797) (lf 3391797))) (node (node (lf 4228128799) (lf 85769021194268) (lf 4228128799) (lf 4228128799)) (node (lf 128106595147973) (lf 9150611983537613340730) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093924) (lf 1103490771363348516) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490145) (lf 8560226080294565445652) (lf 3490145) (lf 3490145))) (node (node (lf 1368103) (lf 1026932876770050124) (lf 1368103) (lf 1368103)) (node (lf 647243) (lf 9150566955237920948296) (lf 647243) (lf 647243)) (node (lf 2056371) (lf 1130534362313244752) (lf 2056371) (lf 2056371)) (node (lf 85770967367708) (lf 8560226086891635212320) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 1597573) (lf 11543863382) (lf 8560181053094384680996) (lf 1597573)) (node (lf 1342104577679573002) (lf 1026943871886327904) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 123709085573325) (lf 1117004865827684428) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798679) (lf 720657306387382280) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 123158187999243) (lf 7674755369545411149892) (lf 1187975)) (node (lf 9224227824150619963546) (lf 1008926169741606964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305051) (lf 1117015860944126048) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 107764488110088) (lf 3211529) (lf 3211529))) (node (node (lf 118759605059732) (lf 1117019159478976523) (lf 118759605059732) (lf 118759605059732)) (node (lf 1026930679425286276) (lf 1035951066443415606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029942616103) (lf 1103509461987557396) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227973) (lf 891813890684928012) (lf 3227973) (lf 3227973))) (node (node (lf 158336117121052) (lf 12886310964) (lf 158336117121052) (lf 158336117121052)) (node (lf 99740291233317385788735498) (lf 125357211287636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 893005) (lf 1130517866820010022) (lf 893005) (lf 893005)) (node (lf 3441009) (lf 1071957876451164182) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630585349) (lf 109960223064116) (lf 7674728331454972461094) (lf 4630585349)) (node (lf 846771849111306380) (lf 125351036895284) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5704933395) (lf 123151745466452) (lf 5704933395) (lf 5704933395)) (node (lf 141303956185273) (lf 891795194289242120) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14027071633) (lf 112159246417996) (lf 8560262142076933308496) (lf 14027071633)) (node (lf 864796144299262110) (lf 102260219002934) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510288929) (lf 137999044263944) (lf 6510288929) (lf 6510288929)) (node (lf 3195157) (lf 936856480001851400) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539944263818) (lf 837755296490635292) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1035937878814244998) (lf 105565599383610) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 1103500666028621846) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 7305631310497920057364) (lf 3457357) (lf 3457357))) (node (node (lf 8265006124671624773776) (lf 123156845822006) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12249124497688531386380) (lf 1035951072483262560) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909421) (lf 134704134553680) (lf 909421) (lf 909421)) (node (lf 3187075) (lf 828753601236353050) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 102263909990454) (lf 882809992917844030) (lf 581639)) (node (lf 3959873587) (lf 12885770292) (lf 3959873587) (lf 3959873587)) (node (lf 5839052823) (lf 126450951569492) (lf 5839052823) (lf 5839052823)) (node (lf 2105581) (lf 101165807435784) (lf 2105581) (lf 2105581))) (node (node (lf 7748434236364146507923) (lf 136347495596043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1153027620096901280) (lf 918844280247222326) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1859683) (lf 134703462531080) (lf 1859683) (lf 1859683)) (node (lf 3490077) (lf 1071975465952673800) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186381) (lf 981890282352754716) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120437257) (lf 981886979388653626) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032805) (lf 1130534358689366042) (lf 8121032805) (lf 8121032805)) (node (lf 3359067) (lf 1044936278552674324) (lf 3359067) (lf 3359067))) (node (node (lf 1351717) (lf 125357211877476) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 1035937872303784008) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13651122103079349665842) (lf 1130514570432561222) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 102263641554955) (lf 7305658338692754096160) (lf 102263641554955) (lf 102263641554955)))) (node (node (node (lf 9887797112474035109892) (lf 918836583665713163) (lf 936859785516154954) (lf 9887797112474035109892)) (node (lf 16711688377) (lf 1035940071326974004) (lf 16711688377) (lf 16711688377)) (node (lf 15101272265) (lf 1117019159478976598) (lf 15101272265) (lf 15101272265)) (node (lf 141303889002688) (lf 101166210138120) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 84023517546408279781031942) (lf 1008926172627337306) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8338874188302428700867) (lf 123151745450038) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304034852) (lf 1130491476795719692) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522869) (lf 6124994649384040972300) (lf 3522869) (lf 3522869))) (node (node (lf 253979) (lf 1035913683047989276) (lf 253979) (lf 253979)) (node (lf 119311039013061) (lf 109964048367688) (lf 119311039013061) (lf 119311039013061)) (node (lf 136355080077512) (lf 1103500666968145956) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424613) (lf 6125039690877872898070) (lf 3424613) (lf 3424613))) (node (node (lf 95668720124038) (lf 11543429204) (lf 95668720124038) (lf 95668720124038)) (node (lf 909391) (lf 9150593976835685220424) (lf 909391) (lf 909391)) (node (lf 9224480056518695862450) (lf 1130534363923857512) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1035913683047514123) (lf 7305658340891777351716) (lf 1035913683047514123) (lf 1035913683047514123)))))) (node (node (node (node (node (lf 286725) (lf 11543863348) (lf 891813892295540772) (lf 286725)) (node (lf 319525) (lf 136350985551956) (lf 319525) (lf 319525)) (node (lf 16040714443) (lf 9150620998433449492552) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 738667307118723080) (lf 958517) (lf 958517))) (node (node (lf 112711552868493) (lf 1026922978950807610) (lf 7305793463174249873470) (lf 112711552868493)) (node (lf 1414164371814629418) (lf 123151745450036) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107586635) (lf 9150593986731289870426) (lf 6107586635) (lf 6107586635)) (node (lf 3252619) (lf 936839987327189000) (lf 3252619) (lf 3252619))) (node (node (lf 14563860629) (lf 1035951068658057312) (lf 14563860629) (lf 14563860629)) (node (lf 55531042086981) (lf 119852807929910) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 1130507969470382092) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 8781343810401557757964) (lf 3359035) (lf 3359035))) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 972891882211819716) (lf 109964048547912) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 61030076604459) (lf 101166210785318) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 828752501456273430) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1204363) (lf 126455380754443) (lf 828755801064947750) (lf 1204363)) (node (lf 102816082649251) (lf 1117018063457157220) (lf 102816082649251) (lf 102816082649251)) (node (lf 123709085524113) (lf 9150566957436944203852) (lf 123709085524113) (lf 123709085524113)) (node (lf 2039929) (lf 891794094777597960) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 136352327852152) (lf 8781623064364780814404) (lf 1433739)) (node (lf 12685107357) (lf 1026943867054456884) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 16845283336) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 127555697704968) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 105564660269084) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687899719) (lf 1117018059967332406) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118569510) (lf 1130493676490096662) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342663) (lf 6124994653782087483412) (lf 3342663) (lf 3342663))) (node (node (lf 15100813471) (lf 123156845822004) (lf 15100813471) (lf 15100813471)) (node (lf 927853687049044106) (lf 123158187999318) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 130307430383788) (lf 138001058709546) (lf 130307430383788) (lf 130307430383788)) (node (lf 3391859) (lf 7674737329858134196246) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630814725) (lf 5771788299) (lf 7969885243834116915238) (lf 4630814725)) (node (lf 1062952877763625100) (lf 1008908577555300404) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 46734814781461) (lf 1008926169741606996) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812229816) (lf 720660604922314760) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3422773267) (lf 1026932874287022156) (lf 3422773267) (lf 3422773267)) (node (lf 105015844126878) (lf 1116994970222805046) (lf 105015844126878) (lf 105015844126878)) (node (lf 123709890896033) (lf 134701314785288) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 936857579513495560) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 981870486713974812) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964805) (lf 8412616119798322495546) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076843046387410583718) (lf 1130493676758532122) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342673) (lf 828753600833699860) (lf 3342673) (lf 3342673))) (node (node (lf 2886000675) (lf 102266124795962) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323595) (lf 126456722964582) (lf 130306155323595) (lf 130306155323595)) (node (lf 893009) (lf 1130514569895690302) (lf 893009) (lf 893009)) (node (lf 3441021) (lf 8560145018799807512602) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1138699) (lf 109955995058187) (lf 891820490707484740) (lf 1138699)) (node (lf 29140480991253) (lf 981894675969933364) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 1035947767908483158) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007229) (lf 936836688792256520) (lf 2007229) (lf 2007229))) (node (node (lf 46732801187861) (lf 123151745466379) (lf 46732801187861) (lf 46732801187861)) (node (lf 5570617411) (lf 1035937872303685686) (lf 5570617411) (lf 5570617411)) (node (lf 6913024035) (lf 134704133701640) (lf 6913024035) (lf 6913024035)) (node (lf 3277089) (lf 6272559594774731063308) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615939732) (lf 1116998271174115356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 48933703852041) (lf 8265123232001670463546) (lf 48933703852041) (lf 48933703852041)) (node (lf 991337) (lf 1103509462792863776) (lf 991337) (lf 991337)) (node (lf 3539291) (lf 7969876226739257507860) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565667) (lf 109962706206792) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898083468) (lf 1026930672914841672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 1103512763877933126) (lf 2007219) (lf 2007219)) (node (lf 123154362793995) (lf 7674701306558673305632) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548883) (lf 102266125246522) (lf 1071957877390688292) (lf 548883)) (node (lf 860199) (lf 126455380754518) (lf 860199) (lf 860199)) (node (lf 5436465229) (lf 112157300260940) (lf 5436465229) (lf 5436465229)) (node (lf 991351) (lf 882782497342062600) (lf 991351) (lf 991351))) (node (node (lf 112711552966797) (lf 1116994971498381370) (lf 8560199081786545356862) (lf 112711552966797)) (node (lf 103916399583387) (lf 136347495596084) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 9150621008329054142554) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 101166478606344) (lf 3350935) (lf 3350935))) (node (node (lf 12416458901) (lf 1117015861950873696) (lf 12416458901) (lf 12416458901)) (node (lf 125907840311491) (lf 7114244150) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 1103464382010146836) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506491) (lf 828753600296828940) (lf 3506491) (lf 3506491))) (node (node (lf 12819095703) (lf 9150593952646429409308) (lf 12819095703) (lf 12819095703)) (node (lf 1044953874766045380) (lf 1008918479602712652) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 13355938164705535279146) (lf 1103489671985922086) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3391851) (lf 7305658333195195957270) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597587) (lf 136350985674872) (lf 909828290939273254) (lf 1597587)) (node (lf 837764100167843978) (lf 102258474139700) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008921229322190992) (lf 8486529206778466173004) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988130267224) (lf 1044916484389896200) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695879) (lf 109960223178824) (lf 7969930297422576746566) (lf 1695879)) (node (lf 864795044787617948) (lf 125351439925300) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 794711) (lf 137998104625160) (lf 794711) (lf 794711)) (node (lf 3162383) (lf 909831583300042760) (lf 3162383) (lf 3162383))) (node (node (lf 102815008792731) (lf 1008900885000749084) (lf 102815008792731) (lf 102815008792731)) (node (lf 98531217821735768226848774) (lf 918839889582719034) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777095) (lf 1130507970141470742) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 6272586620770541846548) (lf 3195211) (lf 3195211))) (node (node (lf 15100813469) (lf 102266124582966) (lf 15100813469) (lf 15100813469)) (node (lf 1679437) (lf 136352327729238) (lf 1679437) (lf 1679437)) (node (lf 909415) (lf 1130517867088445482) (lf 909415) (lf 909415)) (node (lf 3375481) (lf 8781695096670051434518) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074183301) (lf 125351036878859) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 12819226791) (lf 112163071557684) (lf 12819226791) (lf 12819226791)) (node (lf 102762974708232082422267924) (lf 1026943867054456916) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056379) (lf 909811792090447880) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 9060401236) (lf 12013707411) (lf 12013707411)) (node (lf 106115557171361) (lf 12885606454) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 12348989448) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195163) (lf 936859778536783880) (lf 3195163) (lf 3195163))) (node (node (lf 1279038238836817932) (lf 85769020948508) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874311) (lf 918836585679126586) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274597) (lf 1130507970409906202) (lf 7047274597) (lf 7047274597)) (node (lf 3473749) (lf 7969741118750436147220) (lf 3473749) (lf 3473749))) (node (node (lf 15235063971) (lf 1116994973712973882) (lf 15235063971) (lf 15235063971)) (node (lf 130305886871693) (lf 8412634141893413404744) (lf 130305886871693) (lf 130305886871693)) (node (lf 958563) (lf 1130534361105285182) (lf 958563) (lf 958563)) (node (lf 3359103) (lf 7969885237237047148570) (lf 3359103) (lf 3359103)))) (node (node (node (lf 614411) (lf 126450682740747) (lf 1044942878038360132) (lf 614411)) (node (lf 1387172460461588500) (lf 109958276907060) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287332425) (lf 1035951066443415638) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445858999802391134396) (lf 101166075904008) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10537312389) (lf 9060565078) (lf 10537312389) (lf 10537312389)) (node (lf 14161584323) (lf 981896874993221686) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 138003205521416) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 7305577262904345001996) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 9150485866255372320796) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 8486511182484352008250) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608659657) (lf 1130496975964553252) (lf 128108608659657) (lf 128108608659657)) (node (lf 3318163) (lf 8560181044298291658772) (lf 3318163) (lf 3318163))) (node (node (lf 125355399856260) (lf 109962706370632) (lf 125355399856260) (lf 125355399856260)) (node (lf 663631) (lf 8265123239698251857992) (lf 663631) (lf 663631)) (node (lf 2023603) (lf 1103509466014089296) (lf 2023603) (lf 2023603)) (node (lf 837755296490422283) (lf 7969885240535582031904) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 1138821) (lf 11543412747) (lf 8560172045895129923620) (lf 1138821)) (node (lf 7046733833) (lf 1026940573351444570) (lf 7046733833) (lf 7046733833)) (node (lf 6510223433) (lf 1026932871938097228) (lf 6510223433) (lf 6510223433)) (node (lf 974951) (lf 972854491231649800) (lf 974951) (lf 974951))) (node (node (lf 7527046286980775231620) (lf 12885606407) (lf 7674737355146901635140) (lf 7527046286980775231620)) (node (lf 102816351084699) (lf 126450683002932) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126020867820175514) (lf 9150612004428334268512) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3547567) (lf 936842186350477320) (lf 3547567) (lf 3547567))) (node (node (lf 101165808402580) (lf 1117018061242564708) (lf 101165808402580) (lf 101165808402580)) (node (lf 125907840311429) (lf 119853881704502) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 1130494775867523092) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 7969741114352389636108) (lf 3350935) (lf 3350935))) (node (node (lf 1297089471455674396) (lf 9150620974244193681436) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 58829979639883) (lf 12885606484) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742821) (lf 1103492970520854566) (lf 7315742821) (lf 7315742821)) (node (lf 3285391) (lf 855785094336987158) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 12885327879) (lf 1071957877524906022) (lf 872488965)) (node (lf 130303739125925) (lf 5771804724) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 9150621000632472748108) (lf 5839167571) (lf 5839167571)) (node (lf 136905775456441) (lf 747680004065902600) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7600842271574581133446) (lf 1035937874518523976) (lf 8781695123058330501190) (lf 7600842271574581133446)) (node (lf 1432179320012849182) (lf 105565598990390) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 12913153246644708950046) (lf 134700240912392) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3293455) (lf 1071961172301299720) (lf 3293455) (lf 3293455))) (node (node (lf 120409073901723) (lf 85767678754844) (lf 120409073901723) (lf 120409073901723)) (node (lf 127007486189767) (lf 1008911882130292794) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 1130512368188047382) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375437) (lf 6272613642368306118676) (lf 3375437) (lf 3375437))) (node (node (lf 15100813457) (lf 11543412790) (lf 15100813457) (lf 15100813457)) (node (lf 44535388872717) (lf 119859653197914) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040706222) (lf 134703329247300) (lf 16040706222) (lf 16040706222)) (node (lf 3473785) (lf 7674566195271317061658) (lf 3473785) (lf 3473785)))) (node (node (node (lf 73735) (lf 9329000500) (lf 909828291207708714) (lf 73735)) (node (lf 3691421747) (lf 123158187999284) (lf 3691421747) (lf 3691421747)) (node (lf 5973401623) (lf 1035953265466703956) (lf 5973401623) (lf 5973401623)) (node (lf 2056413) (lf 738678302235164680) (lf 2056413) (lf 2056413))) (node (node (lf 14161207443) (lf 126450682986507) (lf 14161207443) (lf 14161207443)) (node (lf 9445602264933595545760) (lf 126456722931766) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214430625952) (lf 134703328296968) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3326235) (lf 1044949469739221000) (lf 3326235) (lf 3326235))) (node (node (lf 86322065875085) (lf 8412553052910864777244) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 1035930175722389562) (lf 57729259986953) (lf 57729259986953)) (node (lf 860263) (lf 1130514567479771162) (lf 860263) (lf 860263)) (node (lf 3227993) (lf 882806691967041556) (lf 3227993) (lf 3227993))) (node (node (lf 12013887651) (lf 12886310998) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301325) (lf 109956934828104) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 1130531062973005892) (lf 811091) (lf 811091)) (node (lf 3473791) (lf 8560027928508030550048) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1663115) (lf 136348502523958) (lf 972886383511928902) (lf 1663115)) (node (lf 11437512784544503578662) (lf 981896874993221684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987498056) (lf 125351439925334) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17249018081) (lf 972867685371379720) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256632915856606773254) (lf 136348770959446) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235342531) (lf 112157300195382) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280612) (lf 138004682096648) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 8559955859918876213260) (lf 3424565) (lf 3424565))) (node (node (lf 270367) (lf 1116978477548601372) (lf 270367) (lf 270367)) (node (lf 119311039013063) (lf 1035930175990972474) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108541542600) (lf 1130512369127571492) (lf 128108541542600) (lf 128108541542600)) (node (lf 3514795) (lf 8781587009179482718228) (lf 3514795) (lf 3514795))) (node (node (lf 6912663591) (lf 1035940076024807500) (lf 6912663591) (lf 6912663591)) (node (lf 7449731147) (lf 8412724213885960978504) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 1103509466550960216) (lf 1859795) (lf 1859795)) (node (lf 85767678558219) (lf 8781587015776552484896) (lf 85767678558219) (lf 85767678558219))))) (node (node (node (node (lf 1138823) (lf 119858310889483) (lf 7969930278730879074340) (lf 1138823)) (node (lf 1342130965958639626) (lf 1035951071141085280) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573321) (lf 8265123241897275113548) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798647) (lf 738671705165299720) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 126456723202150) (lf 8560199085085080240196) (lf 1302673)) (node (lf 9224218816401005428890) (lf 1026940568519524404) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853197) (lf 1035953265735155812) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 108863999754248) (lf 3227913) (lf 3227913))) (node (node (lf 118759605141654) (lf 1117019160754192486) (lf 118759605141654) (lf 118759605141654)) (node (lf 1026932878448541828) (lf 123152416636982) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 1130531059751780372) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 909828289194442764) (lf 3162439) (lf 3162439))) (node (node (lf 10805829789) (lf 109962706092084) (lf 10805829789) (lf 10805829789)) (node (lf 120410416455883) (lf 126456722931796) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693645) (lf 1103509463195516966) (lf 7315693645) (lf 7315693645)) (node (lf 3457393) (lf 7305766419586253045782) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 109955995041803) (lf 7969876236634862157862) (lf 1409392645)) (node (lf 1062952877763674276) (lf 126450682740788) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6107619411) (lf 125351037157460) (lf 6107619411) (lf 6107619411)) (node (lf 141303956054201) (lf 909809593067159560) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1204243) (lf 112159246434380) (lf 8781623070961850581072) (lf 1204243)) (node (lf 105565935583406) (lf 981886979388424246) (lf 105565935583406) (lf 105565935583406)) (node (lf 6510223393) (lf 134700912082952) (lf 6510223393) (lf 6510223393)) (node (lf 3227925) (lf 972885277557686280) (lf 3227925) (lf 3227925))) (node (node (lf 8043618171440365453450) (lf 105563585691676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035941177416278150) (lf 1116998273187381306) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805189808295) (lf 1103509462121775126) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490125) (lf 6125057704176870785044) (lf 3490125) (lf 3490125))) (node (node (lf 1335331) (lf 125355869110326) (lf 1335331) (lf 1335331)) (node (lf 12249124496039062568972) (lf 123158188081248) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449944145) (lf 134705745166440) (lf 7449944145) (lf 7449944145)) (node (lf 3219847) (lf 7305658335394219212826) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 12886007862) (lf 891817192172601406) (lf 1237127)) (node (lf 3691405347) (lf 136352327729204) (lf 3691405347) (lf 3691405347)) (node (lf 7986667543) (lf 1117019159478976596) (lf 7986667543) (lf 7986667543)) (node (lf 2105565) (lf 855771894291628040) (lf 2105565) (lf 2105565))) (node (node (lf 1220629) (lf 136348770959444) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 109956800512054) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 138001997414408) (lf 6913040483) (lf 6913040483)) (node (lf 3522845) (lf 1071984262045827080) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 1008911880117026844) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745221) (lf 1008908577555529786) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 1130494776672829472) (lf 7047258185) (lf 7047258185)) (node (lf 3391835) (lf 1071957876316946452) (lf 3391835) (lf 3391835))) (node (node (lf 3557072931) (lf 126456723505254) (lf 3557072931) (lf 3557072931)) (node (lf 8117504253868195217548) (lf 109958277005384) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 1103496271203270726) (lf 2023669) (lf 2023669)) (node (lf 12886007819) (lf 7674593220167616217120) (lf 12886007819) (lf 12886007819)))) (node (node (node (lf 1207006482449645572) (lf 102260219002891) (lf 972891881070067792) (lf 1207006482449645572)) (node (lf 16644571321) (lf 112157300195380) (lf 16644571321) (lf 16644571321)) (node (lf 16711950553) (lf 136347495776342) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 855775192826560520) (lf 3162371) (lf 3162371))) (node (node (lf 10671546515) (lf 1035947767908483083) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 125351037141046) (lf 1613893) (lf 1613893)) (node (lf 130307766132963) (lf 747674511809495052) (lf 130307766132963) (lf 130307766132963)) (node (lf 3359031) (lf 7231799293808627335180) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 1116978477548617756) (lf 4228112407) (lf 4228112407)) (node (lf 128107132035269) (lf 109964048384072) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930565173323) (lf 1103509463061299236) (lf 59930565173323) (lf 59930565173323)) (node (lf 3457381) (lf 7010483406417541988374) (lf 3457381) (lf 3457381))) (node (node (lf 1035923583015338118) (lf 119858310889556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 8486529204579442917448) (lf 14027448523) (lf 14027448523)) (node (lf 2007157) (lf 666609712007053320) (lf 2007157) (lf 2007157)) (node (lf 85769020735499) (lf 7674593222366639472676) (lf 85769020735499) (lf 85769020735499)))))))
set_option maxRecDepth 524288 in
private def p32070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x454c0fa868521a600b400c81eb19891a168d98d2302e234920fac1f302de34240be868683e708348a281f503e633348d386848ddb1ef437651b7816602d416351a787ee0fec340468580b6451403680990d621a1437781c70c9a17c42f4821f0b0e338c34091210a42152c8d351638c9a36b48908daa998b081c1068cc4a2a31b9434fc7ad0d3d1a1e1068cbc8d031934671912119bd019e8a2800b237e019c340818f1a12454c6a48d5f02e204146648d1700ae05148b446818016019c69581810d01019e327806700d601b46a48d85031a458a340c00b1a5601648a291bf0c9e026435786b30d021a1c37086c5236e45446af51b7a36e016407c84af033546fe32683f707f646f66cc91211b2903f602c8099232203f28dbc0bf018a46da8ddc269226e0a228dcc7d10e0d46de8ad8d48a36b181c134913b0c5546ce0b981791a8946c66cc85211bb946be3df86a6a1c3177432890e10f4946b68678778a2af17748ab8778a3571efc37751a9836a0b728d3c5ad145146960b881472347026403e91a18d5e1ef43524b778c9e16b45bb46eb87fe1baa8cfc3f707f63772347c72701321a3c35c519d8d0e466e3598098a333026419586b3232f1eb4391518980b601746ca46eb80e21934375517f85ca11741985163a1a6092c8a7c02d04613426039914e801745140058d0922c545863278189058d457e03b83ff016d34268b781f3049e0184327864d22c20b1c0fe80a5016605bc0c68031037e0eb48bf80592302465c8c48d651a12355c0a383fd22bd465e32c865702d219346828d4b1ac236b40a3848b125945fe0c780a503e645fc696400b849e01843cf800aa2c71964329864f230606248b15195a32202628c7d18f0131464e3d686c4a3231b143d686b2a31f1ad436380f6a31b170c674518b8b8635628c0c06b00da352a360c7bd0d81457e02c915ea29b453434d400b801645f6127917b80c207f2005c6590caa093c038917b047e4514326801b005a00c48ad9183013e02cc0b7809501220eb41d781430016063c8be400b805a456c0df806d230201648c5800a8da71e5c369518b8426338c8c4c06d07ee461e2c39185843e1bbc3428d478d620262005cd47001635e28c1c24f22b9460632c8655049e45ec11f864f058e45fe016915b00621934059818f075a348c69c8587091628628becd2d1a9636b4035800b818a0ff4245800aa2f7193c0e88230a2f3146419851778e3e1b828bac24f058d45ce0a99166a2e31efc367516f8cb219543278243048e01d412581cb04611c7e3de871e8e630fb402e817d01321abc35986810d0e1d04391841909520ca2345c6cf0f7e1ac2005c12b0d9e1b4c342868b0d621cc404c800b073145b636987970e6145ae3708196a2d3065404c914d0dc1459e327864d027b01cc09e51658cb2194c327916385ba0afa8b0c64f03120b2c161515f818a026435786b10d661a0434286870dc21b3c3628197025612a407c515d8c9e0b1a8adc18d21a5456637187bf0d79455e3e887a483e7193c03a81f28dd70f241d4468d8d1a1baa8aac7d30f1f1f143c7514f8c9e19348a741f3849608b20f6c1ed003607ca8a9c64f22a30b2c15f514780e6453a8a2d1472289453e0698140a29b1ef4357514b8c9a0fe41fa91499bd244846f651478c9e02ac05682c6a28b45141278da5041a33da8a2ccf7041a084c6d2879f1b05450e05082c6a2830184127879f839207f2349c6930f3d4346307867521a218a289fc06305d60cf289ec01d006207aa3e7c6750d331f3c34c87c18f821942869c64f0c9a1c1603981408583183c86942bf858202c415f46978d2e1c12348c2890e0e1c2434c86910de61ebc38082690c56082c13b5137a26e1c1a0eac1d303aa17f20d8c2ab094e06c234ac6950f7144ee3d886f58f8a1bd289cc605086e113237fc7d10dfd44de3e886f2a20f09ac37bc651220e1bda316c6010c5944d636d874d8f6a1d32899c7490ebb1f443ae51318c9e0a6c14e8261045544be3da86f6836306c40428168a25b0aac337512b849608a2219c249045510a621480a3086544a63028465086e112a893c019005e0c6a892c1cd03964472891c29b223a01d40e5824b045543be17990eea24301dc20282f30759447e88f8ed5069e3b22325c6770c95447e88c8ed706a63b1a14fc64f054a0a7a88ec64f053d446e154866ea2330d941a68ecaa22f018c19c40018012001400083ed069a116419480f90e4a1b1e3cb86c6a22b018c20291138676444629485330bf9443e05480af006544362cd910b8c0613f4884c6510efa441e3da87c6a20b07340e785fca207018c2028338a203018c3218623068143fe33c864aa1fb188c32450fb805e03c23b4c7bd0ed143e604e80ab037943de23d864aa1eb182432550f3816206f2878c57d0aee188c32386530bf943be03b84050749133e26784c70cdd43b62458ce2a1d301dc17690e8a1d71004031837105d60cea874c3c307fe0e92873c5a50be61794872c4a7055a19ba871c4a70cdd43863e887c0a1bf16641ca858ea1bb180431584f721b71ec43bdc7c50ef54366251866ea1af0e5424650d5883e109c05b50d38c5619d4868c7af219f1f443e750cd81b604ea865c25103f9432630086150c59431e300862d0baa09a2862c1d104920812314c6010c51430e20984171859) (ReplayFast.packedGroup 6 0x37928f5cd051b5e122c3758dac9ae3371c2c38d71073947268f98da88d731ae404c51498c9a45228d9c64d1b8a44842458dc6a33f122c8b1518788ba35ba6dad181230e04b40628db4a30f19cc8f3514b875e0ea26c1c3af083135be02b80f89ac7032c0784d418bc246cc6ae439d8b0e0e72697c3ad1b592d8e34f8744840b02cc05885b716c6477c0058d6f1a8246040b780b3014a015c32682051a5e35746b491e7030e350c062914b01321ac435987bf0f5a1b3c391812d091637b489083ad1bd20b7c176845d06520d2c6ed4d2f80ae35045b18d6f001619cc102d1df230205bc6b18d4f1b9e36a40c38d371a5e026435887bf0dde1cbc102858709160e746b8c011043d08160b78d3701321acc3d68723040935be5b180b3016216dc00586530cb2064c16c91df1a8219543278d711ade35746d98d83047e07245b180b1015607f26b7cb63016602c405580a50c9a084c0fe8d6f239200c40e4858723d535c65b182131ae145e68cf8de907e637b28b2c6af013137963758dc69b070a144e24d719bca35c25b1c0b3016216dc5b14d5f850a12fc59b4d378c9a0fd41fc8dc7224237125b1cb63031e02c4052864f1a6e36946e78d5f1b6608c40e582091b05357e6a08d5d00d605bc02b914b01321ac43df86ef050a071c10e4d3796c6063c10691fe9a6708346a44d278a4247ea5b1cd5f016202943278d2b16c634b411881cb0412349a5b1cd5f016602c45b18d5f1a5647c48b28d411a4601ac0b780571a66461c69c4d339a82348c035816f0166029402b864d22420eb469b82df05da1484699834b2331459605880a50c9e06fc0e382311a59357e1068d5e8f4f1f143d385dc9abf02c40598d5f22f14586326864f15a20acc59a4d5fa2ca357c058916123ff19cc6c65165a3fe08340c980b3016245942db8066a4070bac18d5201816602c42db51ff832603cc6a08190a3fb14642dd51f78cae194c036806900de35846828dad22c61bac22e84d71b5e12fc47346b58d6a02626b2d1a100f5350610680b1014a193c6b28d411b0a08c40e58d129a8308346b681230bc205bc05980b100ae01b404c86b30f5a1c8c6a08d990b0e45e62db8da49a2f00dc01c8d03238a345a6bbc057007a0d8c0324d41841a35b46a080b3014a015c3269121075a365416f82ed08ba0ca41a58d909adb19346b64d65816602c46b283fd0b6e452a6b2cd770e461eb4359816f00ae359403780989adf477c6f28d6e9aef35dc6b24205816602c405580a50c9a371c89083ad1b8a00c416f845d22f208126b2d1df030a05bc05980b10156029402b864d0c9e07f40168031027e0eb40a18d651b5a01b48b44d77a3be350409185e1016202ac02b8d770b0e37946b78217040636c428c853522fe36aa6f2c0b101561e7a6bbcd41016202ac02b81fd0406072428c917f1aee37a46c18535042e37f26bbc53d23ee35dc10b8de49a83083409185e11a1205bc02b8d2b23be47c4696806d01321acc3d6872323fa34e42c38d4323ee08646a051fd816602c405580a500ae193489083ad1a6e00c416f82ed040a34cc28c91fb86960caa8fcc51903fd47de05980b10a6216ea8fac3fd229547ce3398db28e271e5c38951f18c9a0fd41fc8d39224234da8f7c3f5013147b68c986d08de31dbc37851e7a3ce35728f5c3ad1af147a605a8430a3cf0a146d9471d8f5a1c728f2c1cb04851c9e38b8726a343468404c51e3809608d48f0c1cb03d51a2e14280990d1604a28efc075229933ee0278cfaa3bb015c03d806523b71a7c35451d9850a08728eac06d04391a463008690a3a7434c066816ca29b193c8a647098f8a1c228e7c06308020bac19c46ad8de21dbc35651bb81ce2e828a6c1d1049208c26dac6731a8535363158ca98ca21ec43e287c2962f0d443afc099229a01922f0c5e1162e0acc3af4b638b6e350a34ac6950ea117862f08b178c9a193c5b484b316c517862f0875f8c9a473c58b46918c1e18aa2f0c64f04ba17840ee8691057e32a48dd8a5c8d2317843488db522ca35340c4915b22e600b400c916f03d51a4630d864d04fa474c3488aa28e0f1f143af45e18c3609748ea91d90c0e0a24383870b0fa21ed4379870304d209dc0f281f723a617842f8865523ba476c3268c8d096631ea8eec64d191212cc63b51db8ada14428ecc64d15472a8c2598a98a3ab186c300869123aa18ac3d887c50e12470a8ebc379085947562f085f10caa15342b18511155d1a46300825d0d21474e32691d1992212cc63f51cf89662c3a3d9c7b50f651ade35b8098a39b353c6848d2e8e971f143a551cb8c0e096413551c98c9e2cf659e82b315b1471e12c8268845b01cc327822f045a00b405890d29a13062c68451c580e6193432780cd02ae04fa8e1c25d05660a228e0c253237f100c2db46bd8d7a1efc34e51bd8c02096414487070fa21ebc31551b39a96161c6ab41f3a366002c0f98d8b041a334a8d9c64f04a646cc16350eda1da32f28d9c1f3031245928a9c403016d35b61fc83f5237935160c682c69a27084c6b64d1184a616da67ec0cd22b507ce0f9915300cd33ee0e481ea99f333f46888cf9028a33ea688c14b028e344267ecd131a8a052467e41f58c0e07d28d3c64f04fa0afa0f9c1f322a7094c3278d25858e094c05985b68d0f0fa42db41f584b246ea0f9c1f302de)) (q (ReplayFast.packedGroup 6 0x44102864d0c9e353c6d4807307391a1e00882050c9a193c6ab8dad073b453c0a0421d9aca031e02b806f0d1e4572008c01123ea004406382510d0d031e008820d1ad9019e6d98075229a46fa008c011018e002c03340c78022094c6ce4011802201ac02b864d02fa026435887bf0d9e1bbc3978daf1956031c10e8dcf1b8a44846b8421d82fa36c2063ccab1b5e031c0be806b00ae026435887bf0e5e1abc3de86a50022193410e8dc91b9e0e746e380770dd60ffc6c88d06843b32ac0be806b00ae026435887bf0dde1b3c008821c995732ac8ef8db51b4d373603083790a6a0cfa6daccab23be36a46d7817d00d6015c04c86b10f7e1b3c00881230cb2194c8b082d9021236d26d7c0c702fa01ac02b8cab01321ac43df86ef0d9e09446d792131b92100c2dd8531043237326d8c06b043936be12891df1b5e100c2dd8531043236c2655d20523d605f4655801100d6015c04c86b10f7e1b3c377820d1b1a0876142821c995732ac9088dea9ac30ebc2164cab9b32031e1f780c6957f0a141398abe80cf083403340c78b86031c6b091df00d6015c90b817b01321ac43df86ef0d9e048c6554d61818e47ea655cdb323ce4852063c2050c9e35848f8801100d6015c326864f2416477c6938407081205f46558ddd1b8a031c6d5520b82fa4814035805701321ac43df86ef0d9e482c909c2852429482e8f8920b0b6e09346f5520b881234da8f8c17d23e2482c8ef9212a41747c48fdc5c3237d47c68fd8d1123f6349c0be806b00ae47c404c86b10f7e1b3c3779215050a48128f8d1fb00d6015c04c8deb234a09348fe91f0a3f7482c8fd817b242d47ee8fd91df2416484e035805701321ac43df86cf0dde484c90a8285242f170c6e75215802201ac10ec12d001a0872909c5c31b6547ee05a82050c9e0b1c905820d23f63632905c17d016a081432782c7080e02d4035805724160262906c099240e1ac2063c285018d0e76172839c98d332142578c6896bb19343278b67095e2d72063cb690132160c2c486710d621efc36780c70259482e6b291f18d661eb439186b10f7e1b3c8ae919d23e2371a064c6731be9031e06480c721c1481e3df872e875301dc1d451fb8ce636928d9c057236547c60bd801100d6003c172812d050a481a8c8c099232203e28d9c06500120ca28b1c64d1bcb01dc1d64ddb86ba10626e1d1510335349e12885b6824f09cc07e40118022049c6938ddb1b9e01dc8fa817d00d6015c32680990d5e1ef4352800b0b8637246e18de4a29716ac6c1c35100ee015c3268d829bb705f403586731bb5360e8ce832f05be12a46c183aa9bb747d402b80990d661eb439186af0f7a1d04352864d224237a490580770c9a47ec6fa8dc387fe36468a5919e9a4f00440938d911bb6373c03b864d016a0eb417682df224247d40be806b00ae026435987ad0e46349c69b91630a42019a693c0111b9e015c8d98d8d1a4e370a6edc0770c9a02d41d682ed05be44848fa817d00d6015c04c86730d661eb439191f500ae37a46ed834b09660ca26c8c01123e2373c3268127224247d40be806b00ae026435786b30f7a1eb43a08d911a6d019e0338d8a9b231c8c03b864d2416483487483ff075a0b7c2d78d90a41b081432782c71b91482690483aca417015c1a880770c9a12cc255832908320b7c1d783aaa40b08346c64b778b5a16bc5bb81251329373e8a28dcea3f3026435787bd0d4a01fa8f8c01123d719cc8dfc20d1b49080e0308202a33f00dc03f41278022122c09391f11b8e093c6974127891600446f682050c9e19cc093515d87d6015c172915ca33b015c8aec35106553676102915c9acb14642da40119aca004412880b5014e122c0be806b0c9a367489083a907860eb416f85b30a3234dc8b1c05707f246746c8c0570e460cac1a5820d1b2137ae1068d849b3b09446974d658022094405a80a709161934697912107520eb41d782df1aca36661068d9c9acb482c69bc20d1b2934be1068d98824f0b1c6e34011a37e35e4697848b02fa049c03580571bd60fbc04c86b10d661efc3d686ef0e4616dc6f583ef015e10246ee8351043a015c0df8011038e0cac8fc8d989a5f122c69791a5241a458a697c64f1b5a01d48a69204824f0494093806b00ae34bc8cf840d23d6094c6f28d37006e3592904c025016d467e697806b0cae193432a919f00ee101c1d483ad075e0b7c17683e700f247ac1298de5241246ca8f5cd79233f34bc24582050c9e371c6b0c253058d34be245864d0c9e0a146b08023003e009405680af046234ba6bcc4070b6d3586245864f050a35848cf8075229a093411881cb1af246963278075049a08c4018864d080e0eb26bccd791b313586142848b024a049c03580570c9a0fe46b091a5081a100c9088dad23d601dc1d48037075e468a8d2c48b040a195c3268655240e01dc20383a9075a0ebc16f82ed07ce02e490580b7049a36ba6b0c3f9091601ac02b864d241a103420192111b5a35848f58077075200dc1d791a4a423100c907c24d0b6d483624586570c9a1954327920700ee101c1d483ad075e00c416f82ed07ce01e490591eb049a08c2905c06b24130d4439852078c9e36b403a914d049a48161188d99039635e61048d78a3ff132c21851f1891647c28fdcd0d0dd637d28f8c6731bd937966e48d070916) (ReplayFast.packedGroup 6 0x1cc09c413f80e604fa24dc64d09350cf6031833c867f018c19f468180221a0265ec2f3220532e603090c4996700446774caf802233a2653c01119bd32360088cd896ef0044664476f8022330239ac01119711c560088cb28d9b004465746c5802233ca359c5a10cdd1ac603580c3028a04a20b2c3d50859058e0b2866d02c51abe2d2823e8683018c1a046a7817a10b22f0c76f0e290b6e32f866d05a90b4e16d866105a516262f0864d16ee16bc64645838e2e1cd21cbc6a502831ef436640c980d2010403d40998192004404c8ce319aa01bc0c2916702a2050c8b98d09002232e46578cb300b205fc01f807b0d4e1efc35891ee8133004466a801119c60e5c8ef86530cb20b64064806f1a12004465c8cc100b205fc0a08cb301820fd404c86af0d661ef43d686e10d8a066c07c84a922c105060088ccd194e196432686550c9e471412189e113b227142c1858902810e5e0088cd50022338c06486530cb20b648b081230bc20e5c0378d090e5e01cc008864d0c9e332465c8cc104e605fc04c86af0d661ef43d686e10d8a32f465980cd027e050c0ca4cbd818203da655c02f063d2c5e0088cd28f3f079486e472f80b2016c695420580c21e7a064c3ad06721cbc14280c904092afe0e4875e9393004487640c98192477c00886590c9a1954327875f039208fc87689c88ebf09448bd472f819200448ef8ccc8e4707240f740c9875a032419c46ef849a16ea343c011231919c60088ce2819308140648075049a193c11881cb0022331466440c98d0e019c00880c921da042433846878ca6196416c80110c9a193c66690ed050a2cd2338c6590ca60b548b043ad802232f21cec47d09b50ce60088cd4850700441398cb8843b004467b4205802219cc67b41fd805a008c08041418ce20a0c6b240c9802219343278cc9197233548768abe80cf3334008c067002208148c14011802201dc102864d0c9e1a1c0a0802f075a02d4064401180ce081432791750022178403380c90496094c8a28deb0b0e34ba064c64f040a0b1c033c011040a015c326864f00ce353c8e680731a12050401780bf0192371c89083ad1b8a02d41f4840707fe0e746e7806d03021bbc04c40c98022019c6a7864d0c9e01cc1028141004200b42f0820d1b1a477c6d485872196373a033c0670192477c09381830c9a448403b83910022081432781fd229235540a0802f075a0ffc2e18de083fb193403b820500ae193c10e81fd028200bc05f80cd075a0fa41ff83390dde026403680691a5a34148b991f68ddf015c35987ad0d8a170c3778d3a8673015c6d98d211bea01b401c8b1683fb004402b8d23230235741fd80990d661eb439181fd22c60b7c1768d5106961174194421d8022015c68491811aba0fec04c86af0f7a1a6c0fe916305da354401e834b00c907f60088d5d07fe462a093c4071a4d03263268067224234dc03381fd0c9a01dc102864f0d0e050401783ad024e0ffc06441fd802208142039163005e434c69940678022178410e806723be34346848d07043a019c8ef8d0d0c9a193c039820502820334017802d1956015c19c8ddd1a3636b401c806d03fa47d404c41fd80c2015c35787bd0d3607f219cc21d00ce477c686864d0c9e01cc1028141019a00bc0168cab00ae01bc8f780110bc2477c03080570d5e1ef434d872f0b0e36ac68c803903fb01941a181fd016a0ce2397c6af0f7a1a6c03080571a4237a401c806504320d0c6fe85350679019e0c18d2f043a1a1c397821b0ebe0fdc033475f845a01bc10291670286015c04c86af0f7a1a941068d1700f6340c11a8d128e5f1d7c3974cab843a00442f08d4123be34346848d071a1a19343278073040a050405f8d09064645e400885e100ae34e403780990d661eb436291871956350a69cc0571b5a34e4036845d232135060c1821d0d0e01cc684864d0c9e08140a080bf064645e402b8d590bd20c8c2f8854b00de37b469c91b108ba23b210ec21d1a4e08746a0868700e60814326864f02820084017820d1b2a0d0429782191b41359624390e09a8308746938d41030634bc1f9806f0c9a193c0398205028202fc68480571ab3026435987ad0d8a08343778d2a9a8308746938687802234ca10ec2050c9a193c05480af016a10246a08141005a087410681fd1b29087632780b5015219341028d41028200b40668183080602bc10e81ff0a3214c434382191be108762018d991a5e0fa40c180b5043935060088183080610241f480b51aae356410e8d548ebf19343278073040a050405f8d090022178402b806f07ee161c6c2875f1a591cbe0c1864d0c9e01cc1028141017e342402b8db30e5e01b48fa91949a1b00446a0475f84e6463a397c0571a861cbc6d2468786a20fa405a80a900ae031c3438d1b00da00e43af4d0782fe350c69c8cab8b0e34b2397c27301ed049e68485e9064617c42a5864f016a02a43268205028200b411880bf005e459c0a18351081a0fa400885e100ae060c20583ab075e049c8e4806d01321abc3de86a50e82106425f80810e5e16ac6b491731a191cbe32684af18cd049e1a880110bc2015c3978cab00da026435786b30f7a1eb43a087230832452c2548d43024e3692655cdb30a423612397c05723e601b404c86af0d661ef43d687410e46360a377c45d01f11b3e38f869a873b))) (q (q (ReplayFast.packedGroup 6 0x135426b847d085924662b385611561242623f864a91ff137c27b48ed886e118c22648d78a4a21be3b8877890a311fc25284d4904f19e433747fd8b5a19d23cad1c50f2a1b7403488270ffa01ac4284827904e23fc035806f00da24642c787950eca452a413c86f123a128441386090c9a235c337886f123a19dc48484af11d948463c6858ea417092c1624827855a209a46bc59300de01b448c858f0f1a235c902c6050f5547ee05d842ea3f319e48fbc27d0c8d47ce179833aa3e31b7c0a743bb86060eea8f7c4f523d71df43c843bb882645248ce83ba8643181c3d543198632007419051e7817602528eec04d079a4766176831aa39b190c2f58510a39317e428a51c78ea21f1a8e2c06f00da4712437c06f00da21bc3d8878f238b24642c7c5950b1d46fe2ce87a8a37b167489545918f561e342c842ef8bee1444287805305de0c6a437c86f11ae119c476470b8e1644bc8e5518788ce461c226458f8b5a163a8d8c1b505ad467e250918ca33b1e1439b518d826a12528c5c4ed0065461e3a887b90c59460e3a6844ca303183c316517f84960b0a8bcc7b10c5945d620a859d077945ce27684eb006521be864886ea2d711c4226844b01be0bfc0b683e7032610342615167854a19ba0d9c1b3034602da8b2c0e7029d45862339136a29f1e343d54851829e214407388d6a29b044c0b3514b891a235a145c259051544ae037806922554526037806d224544de654862ca25710541de512389c21642246c4390919351612582951a89447e03880b9016d446600c81eaa22b129c0d882ab016e01c40b451138cd619b41ee5103893e1262880c2eb06e6445a3d2c5250f161e9287fc04d012543f602781eea1f71b0435250f78c1607ba876c6b70bc20ada866c3b52197010c67450c5894a05b26fac03d069637c61958ded8d9e01926f5c5a507c9378623e84d989b2197c2694d9180f636440cb4ddd82fe09cc07b4dcd819a06140a881389b93010c1db807e99e704e409e80db092514ee1c18cf28a6f00bc06780d1068214dc29d85fc9b8f0bdc17a85fc8d1701b43454dc585e20c6a6dac401067536ce1ba833a9b630fbc3964daf80be063c05b4d198a1615f23d0c04f1a321e826d6c03706ba0edc6d5c06523b601f26d4c6c122d5369e05a842a9b4b0aec05b4da1898210626cec2e10651366606581009b2b065c03e8d91a35e1b8a6c2c2f10639360e35f86a89a1b1a7c35f91931a1a01926b8ccd5226e0a1a6b7c3b700f935b601881ee9ad3100488b4d6586ea445a690c50b1a41004e36380129ab31004215423b847608e43374d518a3215ea6a7c52f0b71350e17591169a831cb48b54d3b84a616e269cc44901d534de89281ea9a67050c0784d2f81f247b40954d2d85d60d02695c2e1065509062008340847b0904335823c9a4f166c3bb4d238556059a690c2eb06ea0c7268dc50b0639346601680f09a2f02ec1ea80949a270bac18e4d0d81d6119407c42f185e20bbc2fe4d07809608ec1ed80949a0b05f43964d0384a60b1267bc0bd085533ce320857a8e6301ac3984cef803a43ea674c06923f1338e30a91bc99bf018c88940c787e6031a3e8c2f322291f3603691d88f970fd48bf47c980d247723e2c60922011f0e2a6911e8f7f193c89147bd82e635ba3dac3ed23391eb6034919e8f43013c0f5479786ce44623c9c60921ed019602b806489f3180c27c44fb8c0613ea094c06b025101fe034807e843f01b410f412b80d604aa096c06b02590cb602e832c86570174195407b80d201ea1cdc06f07350ca602e832886630174198432f80ba0cba0fcc05b03f103e602c80f881f7016407d40f780b203da1ccc06f073101f6034807c810301a4040426d8c0e09b2135c60704d509be303826e889f181422744538c0a114a228c60508a11136302844c84d3181c134422180da0882315c6010c5518be300862e8897181422544fd8c0613f227ac60309e913de30184f68f131ed43c447038f6a1c0a3bec7b50ef91dde3e287c28e731f1439c46d98f8a1b623abc7ad0ead1afe3d686be8e5b1ef48b2467f8f7a19fa38cc7bd0e591c4638c87108dfb1c6437e46df8e321b7a3bac7770ee91d963bb87648ea31ddc3a8473f8eee1cfa36ec7770db91e363d087928f171e843c5473d8f421cf2395c7a10e551dfe3d0877e8d131f4434447858fa21e323b8c7d10f091c5e38b87708eb71c5c3ad47478e2e1d1a3b6c7970ed91d663cb87588dcf1e5c37346838f7e1a0a38dc7bf0e3519463e686508f8f1f2c32847c38f8619423d5c7c90ca11ea63e386508bbb1eac2ee47a58f521772344c7a50bb9004e34480128d071a0c009467f8cfe004a358c1710d6133662008dcc99ab181c8e3443380ea10ca669c0752255192e304864a999b182487e4cc98c1243fa1d2c0770749025e0388096812b01c404a45118c1614421d3c077074d0eae03b83aa8403018410041ff80c207fa118c075046108a603a8228845701d4115422f80ea08ba14dc64f0535190e3048642892b193424a44978c9a125a24cc64d0931124e32684928677018c19d410180be0402049c0710125024603880908a1f182c28745178c16145a289c60b0a25145630585148c8b182432246498c121922323c6090c8d0a8632782a0853b193c14e42998c9e0a62660c073219904ee039813a8273) (ReplayFast.packedGroup 6 0x9a295bced5256b083482652b3815e02742b88430a5631c6c18452af90d607dc48352ad91d607dc43452ab8b6e1522954c7f101ce20f28a5c2ad22954a9e031806106ae084482252a585460b62951c4a10cdd4a867ff82111ce94a7e0308e7d253b084c7fd48b790ca07dc45b529b80c601842ad832720914a661048ed6a52f018c030929589d2151a949c0631d3e0824803529180c6083474f528f802a008c0f7448f815e027421843c5815e00941e2848f074946ce350872506a246ca6b7c175056d0e5e152829a825305f40a4848b1ade0e5c094528d894205b2945c2e1068e0ca2944d10f06751f36204833a8dab0bb41d2412981860524095400d83aa45ea003c285000e04a4002800d0d59001e36a86d30de21aac3e6800700f5438e15390e2a50f01b40358e97052a3942942c0b902a60242941c2fb0bf94a06028831ea4ff035c080527d80de161c0e39184a4f706ec21284d6a4f3101c17d83a6836706cc93652778f561e342c5527580be49ce0dc8118a4e3193c151866ea23719ec88d4241871609041c7526f8bb209b292dc4e109e9174e2e985d524b549b625284d6a4430624910526ba28a094c2da52698b36079413686f90df61dfc3a884f70bae113227dc5d7088e13ea40ec4e91039499e3d5873d078147be2cd85ad09c247bc2c552658b56138c2c55263855a16940478242a4bb0c3418a80329957006465551038c0e497282bce7d20560d2c816482d8b46090a409d027205e161c81b480f8efa1e72405c6230aff19e432241f5901e07d440588130cf615fc23f8647105a02a405380a50c4620a42dd82c70b620acc832457f8afe20ca409c57f102620ca40ec56f0a1d204e409881c8f4b07dc3d24f398826172a798c4df0c06438242ec07700e6128424b4813902612bc25988fc9047105c7d94819814e2056014917a902701dc0398497093e07d433c88230c8e118440c88150c0a10dc93287c70ea2112c18084811025208e03b80730bda126a410d0cf0ce9201e3a8844a8bbb1d442ee47ed894e0f8a2c0c7770f6246022bfc1f51016206442e87ed04ba18540388027002e01cc2bf8823100e03c407381b91e723cc40a38ee88aff180403b807508e218b43d8877724ca205441087a7105a15fc2c09056904301dc03984350872440c410485d8c2a0aac43d882310ba10e493684a110412176238807700e201cc31687b10f721d2c3ba9267089a112c0c980df098605ac2538815076e0ec478f41f584fa07d442e9263101649a4935526d80ee01cc21a843909322082935c25d0c2a20643f6926b08ce2072935c80701ce1eee13586fd0f7618b2934c80b0c2a0aac43d8823103211c431687b10e9606b4933c07100e605a40b184a101be200c41052658b3220b2782c5951e07183c7854efb9e063c141428efaa4c70aa479dc07100ea090c11e85a324953c963bf86f890bb09f40fa885d0c2a3c943d8888e9e4b203c13e81f5055201c403a877b1e4a077412185930b46222c79d8886a4c3095c135487b855601c4039887aa4bf180415982c0a3e347c43284efb80e201cc77d8f04a4bb1bdc66a52558f621bd466a4f378c2a3c2a796c7b3111d3c2627084f69e0701d47818f09028e052479b4f099e0601c403a8ee7028a3c22785c6011952223e2b3862a90f712940da816890b7158427b4803887211320fac88f1f6207d4796880310f6097405380a500e223dc46f925510b6039c13586fb0ea223b448981b9058e0acc7854f2d9e5a0aac03880750cd2090c419525b889a3ee61358f7b8dfa1d4a796c2ab00e201cc0d681689e4b01c403a823c9e03005c01481ea83eb21ec12e80a7005220cc15481f522f6216c3038f0103ba09a437e8f2d12453c06038807500e609142d1891703ca3ee41398f7a9df73c041398f251ef2052c77d41f5855201c403a885b03ea07740f282450b46245a7d8c0a5004e0402796c5950ca13c0603880731f623cb40a58f009f671eac34985ca9e5f1eac3bf84f49e0701c403a80731e063ecc0a58f2e9e77138479d524b802e00a40f74fb5a29e163279dc55d09ed3c1603880731e163c1213cc61504f13c2e9258f3b02923c2a782cf051f693cce2ce87c68d2f1bf4799427984f218b434b87baa4b310c41f1525784b2441a92ac027002e03c28edc03700ca476c3d65253835a0b5a928c1af02d1493e34a844ca307460c3d4524da38e112a799c7bb0c553c16799814b1e09492e0a281471dd5075e0eb81d90bf91ade03686b6a49307240ff5247a3ce0ab40494db385d636ca922c0c52321490e03783f50e593fc625d84bf1fe149060c68295027148fe30b8674a47b062405b523ba0da0d7483f523988120cfa91bc401085948d62cd88fea1b7157427e90db0c5548ce27084faa463488405b80732239231e91888ab060a231a918c307060222d2917cca9219148b634987b6a45737b41945229806e0ecc03e522789160e62356c07b0d5a4752912c5870735488e3ba87c69a73011469c522180ea092c05b46bd86c2112403286bd01d5487e06c8704a32301648c8521d82f204a48f680f8a437014c90cc50b03dd485e0298032838307048ea5215814602842db40978a2a16842d18096a3e7062c0698100a32b10148f940fb82e6465407d4cd3852a334a909c58d238b0ac410d8298a297129c047816c923b)) (q (ReplayFast.packedGroup 6 0x4c4475140fb89a60fe41a18025002a0c6c1d783cb059e018402f8351069e4b447118e7d199e38e496b81110302117472e84bf0e2a135c31d846100aa03ec13888f28e2b017c99c8e3889a7018c83a806325263a7a1e5cb1706864c6c1678063004a0054334865f0636128c1e8849f07964b7438a84d31eb241d48398fc50916044447c84bf1fc91c5658b8669004a005418d865f2636127c96e83cb07a2128c7518e231d423924245811111f212fc72e44d38686009400a831b094e0f44010835101e23d6a167c343004a005416784d30e2a38b498b80631cef39dc74f836120cd39de1aa83471d3938b638a84d3059e0d0c0318ea520ee4c641a5906c8e2b0b3c1a180250042005438a84a3094a0c6c73b80f11c593d3e309862c9cef008400a80f100c639dc71383611ec539de1aa83471c491c5626982cf068602bc04e805f08560f442538e771c5a1c5408c827d21f138b60318e2d1eda0d2c7b34e77859e0d0c26980af013a4bbc215471586864ab499788ce89a7018c011907f25f2134c0878715266e4af497f8e77215e0d7480c90989cef0d0c031805f255a0d9c7d38457119d1c56269810f06861c549568455119d1c5699a806100464cec1a5835125d1134e08784d8859f018401182cf20fe4be438a8f4f266a134c76a8e89068a3afc2a48e7689a73d3c1a6845509a6239408793289e9f018c02f8ec71d9238f425d845711ca134e08784d28e2b4ad410692bc859f43441a182cf0e2a468c1a5835706aa0834057809d00c2017c7a78f93207e414498a845d25214346167871523460d0c057809d00c6018402f90d1208e3d2c7c7836106d6115c98a903b20924a469a1842ca1a30834167481b8c5644ec1354715859e018438a820d20651c56031806106aa4a4481642cf80c6017c1678e9f1d4a11548d1811f03722262167d1a3068602bc04e806300be1c547648e4308ba10b440d8ced19660b3a138c27121a14c7e744820f1db51c5638a931506864c7c991931b11aa4d0422a83530d8a0b3e1678898a6830d0c991931b00c6017c6538e3d1d9619bc22b867726814c8e0319323268b0d4c1af8eb8a63f4c541a180af013a018c02f842d263e329c66e8e3d08ae4d249a2531f813a0d0c057842d262a11541a39343263e4d1c9a4c67b11314d1e64693458cde206e2d2881aa687008c46a854907aa091c40d53158cc24c5238ac34300c6017c38a8e271c4632c470d8e2d08ba0d1c71288d5113202bc04e8431059f19ec33782cf09a94be603192f926863db41b38f6aa6870d541a88f72a5f3018c97c8e26a65312f4733507f80c64ca49a1835506a241fa9a1d07706ce41d299ac06326661f0c99a834d1dad4d062b288f2a67f4cfc84c836b21354cfe1b0836321654cf61a5835706aa4292999c35526654cee02f8e691daa390c25f933988ba239299bc06300be398c76484bd1c7a115c472533580c61f0c76d533386a20d5c85e42e786860b9a95ac35506a2018495a48d5815e027446a5331841a40ea997c46d08ca236a996c021002a03c27fec20d1ff94cae012801509460c6a994c0631d3e3a941a68ea2a64f3934992c2a502714c8e03193219d960d1c760531f80c633b466e834719ad4c7634b9260a637009400a860b06394c660128015262f0f4418d5315821e135246ac3d30859231e1f68055118e3a4c036872d0d4a15f4057809d004a00542d085a3012a0e9c7078ebb076601fa463c0ad004608ac2d1857c917b231c45e830311a94c4e057809d078e10b2988d03106ae420468d9306a5270d0c031806106a24a4a987c025002a0c742d0831aa61b10b42d0857ca617079442453098686120a983c20920114c161a1857ca52740b41b490791a364a4a981c5d504d54c063d886f524c140662a4820920314af60318061208e4af48225019a0360d9c80c52ffa5fe0d9c1b490b2a5ff42bc1b590b09e87346c1048f42a5fb1ec43a58452a5f7009400a831aa3470d0c24742e7815e02742164275828e468a138c5212336465c198800f05d20b9c07e827504e218a434487aea5f338b41a68e2aa5ef02bc05685b6a5eb0d2475e52f389c2165c27b52f189d21442977c021002a129c0784e8b840e3a2a976c57d0af613a428a52eb89be13d2974d04d21421524104901e8a93142c87e45458a9217ac2a252e784123d12972c34b20d5346e01280151a354a7e106929ea5c7008400a815901e14a3e285928ea34701a401b91a29b07052c6c140fb84e603ea970c5a5011e0f9a96fc2e507314b7605580210276438c38252db8f624b6637a82689c8f4b6470281491c8d4b660a581451c05360e03e8d8301d54b5e034806f0fc238341e68ea0a5ab1f948c852d3a58e3a7a968c0631d3e0d3c75352cf80c6017c722834f1c794b360318e6b069e398a94dc907255e4a6a965c03d00ca0c2c38d869ca5534aa445652c980c64b241a8835d1ec54b260318e27068a3892963c35106ba419a962c5691d954b0e2d1866e9cef081c73b52c18ea24afe21b844a9beb0b846fa4ffd80c6018474182131ff94af60318061069a0d9c74152b380c23a1c1098ffea55b4ab4458846511c94ab6231846f115d22de45b92ad0ada4aca956d2af08d24ab245bc8b72567083495948b78ada15cc45b52b3802a008c0f782071cea4acc42f81f7113d4aee91a92b99e4a) (q (ReplayFast.packedGroup 6 0x3a7c71e80c1025207e476482211cc605cc07c91930dca10442698ec7098a12e4031805f1c7a05cc66e8ca7032e1ac40a58e1f1c21134e25c806300be38f40b980c101f2464c37286cb0e2e02ac010819702860514726813b090a0fbc25b441180c603ec74f81290442398c1a1848f1d8e018c02f8e3d02e6030407c86c700aa105c20887e70d69117e0a5807c859f01b40e3868284e300fc03e422180c607e408a8ec883f3018c1a180ab013a009400a88cf08de11242398eb906360b3c11081f9094606f413e890e8443017c23080df023107e6987806319ba329c0fc866f05a243e433b88f283f3018c02f8e3d0182018474180af015a02ac010827101f21b0c36491ab0d1a117c726813902aa0a041478ead1d2a09cc0e3822103f216c428c85bb1d99117e031805f1c7a030407c86c3235e009400a831b075e01ac22f8e1123ba0f547628ec707d6491222fc03f029201f2167c343119e009400a806308923ae418d846f00be38f406084a7059e117c03180df1cc61ac40b6445f835e4ab2167c343004a005418d806300be38f48ee83d5011e3b14763806f07d646440b981791cc64a14726412980c6017c71e8129059d0e9635f86d082ab02ac010815484e3018c02f8e3d015600840bf81791d5a39340aac155051a04e2094c06309a63b1c1388e9f01f60d0c05780ab013a00940108015022a117c6c1849d0946129409d831b074a024c7268eb91d8a3844022812888bf018c138805f1c7a11fc230845f04e219ec03184d31d8e336c2e39137114d360e13884d309ad1ac6031805f1c7a05cc06080611d0602b40558d83032e1b94371919322e2377475682c9057a0a0414686b11c99360e031814b1c2202ac04e8063004200540a18145264e0242417c14b1b29134e26980632589134e07d806300be09c42698e6301be20bc08c4877807e360a417c54d01f6018c2068e9f068611841b6872b0f6e18bc031864109920274057842d0946017c71e817300c23a0c66e8ca710ee09cc756882f1c3e19bc708803f1c4920be05680ab05920af4152882e89a7018c02f8e3d09960b3e22b8ec884e30d0c057809d0862018c74f805f1c7a115c76481151cc60d0c01280151d8e12fc13886410c72383c18e9297253509c6031805f1c7a115c9848ec881f70d0c057809d059e10c413880fb00c6134c74f8e9d068a3a8a269c0fb04e2134a70dc0631cc2399c1a28e629c1f018c7078eb91d8e0d6c7654e0f9e4e3b041a28ed689a7134c7954e0d868a3a1a35cce15068a383a167c27101f60b3c35c8e0d1e6a132c0898e1c9c1b1ae413880fb059e018c74f8e9d1cba0d142658ea28d7338b413880fb059e0d0c03181771c362c5c6688e231d3e3a741fc834505c23a8c2628e270d72383470f816126591ae602a80690d71389e0318e9f00be38e422e83f9015e02b439383310a3214842dc8ea89c3709c416780631c36044c7134e1f8992387c3374e25815e02740318055085a0ebc1e38ec507ea33a270fc0af013a0f642164e1b83260b3c07d82711e7e387c1a184d31c4a0d24717847f1c353cfe2628f349e7b017c71d83451c813c9e1a792f4917b0d0c45e4e1f81f609c41678f271392387c33784c91e6b044c795d2c91c55272605780ab00be0094010864d0e6a458c869845d13922382793c1131961386e32e86691c36135a78ed22d0b9538a61a1805f0e6a32dc71d83450692390472284c5099219047144e1f9c3e0d240898e249c3f387c78e866d0cce19643358015004619040f5911b04fd387e33583431c3e3c760898e2e9c5b09c416780611cfa044c7104271859e018c0308271041a40b40898f4a9c53386c3374e1f8c824bb270dc0af013a4c32679c4cb091d333e274850e84e30d2c07d827100c21a3e106902a84e30b3c07d834b00c2044c1068f4881f70d0c0128015063603ec167811304e1148e02f8177030238ca138c27100c2148c6678cf30d1e0d5c47cc20d1ea11a3e0c083f900c201547158e2111f238bc1e1851f1c521a3c3e54cf384e20b3c07d8523199e117417f84610a9a1904679836f0e561edc31788f299e70b3c07d8641068615f42858061041a084c79f4ccf80be386c030820d1e4d1a561068f4c8a4709c41a8834f1c5e148c28586951c3d23e6034806f1bfe0f34714469580c2081c710452384e20d4407d834f1c5e0b3c320930484e3018c13885231ed6018c71383691ede0d0c0318e2700c23d0c7a5452381f6134e08982ce879716bc29142758d2a18ba138c0fb059e0d0c8d18113098a018c653931b11aa132433784cb004a005479e831b00c6389c02f8f2b030212e40558055075e0f0c1ea8f691dde01bc1fa803704ea3cd41388cf302863652138c06300be3cac0308f4b00aa0a041468f6104e643b207dc34326360b3c057809d00c6017c0128015079603ec46a831b075e0f0c1ea82711eb23e648398f1d03020fd426984308e2b1bf413744d380c63a7c58b8055099613247f2866f25c609d47e2427181f60d0c012801506360f0c46a83cb162e4c6c167805f04e2388c71c8ea108ba123c264866f25c6392424b848b11c109c607d8343059e02bc04e805f06ae134c7cd845d04e210c2269c35701f60d0c167806100be346c247827108ba3e2c1048f8684e30bfc230847f119e23cc97e862e81f70d0c03084d301f6) (ReplayFast.packedGroup 6 0x38141f68181007e01546744271812e0f341d783431aa6070c07d80c1025209c470a83ed078909c60b980fb018204a402a814b04e20a3e8d781c4812f070c07a80fb0252025c14780c103020fe467545e188620c96262832489a707ac28a448781820f160c08cea851f02bc012806f051e458c338428f878a0a3c0378343015e027424383c919c21a342184487851e0d0c057809d08561f8434687e30602335a1e2c28f00d601bc0348343015e027465686cd1c06384c1e2931308620c96264866e851f01ac034806d015a02ac0108023064a380c705828f04520ab409c432580d601bc04e80150442491c1e48e4e838b1b0c1928d46812f04a40e180f50822045470d8e0f0c8205cc07d80c10686015426986b9012e0d1420b819b090e01b40018e93118e478c9764097838a045470d8173018202ac01080971bba09cc36491930bc21b946b781950502050c0a281391ca1025e75e804505c2383c32081151c3605cc0e28f2701820d0c02a8eb10d060b342be857b09d2025c0ca84871d6201ac3f492870fb61f6467187dc812f32bc67380ab013a008400a8143028a024404980971ca208ec24f813a8d0705cc06080550fbe121c0ca868307f23a5c1678d468d6f475437886b68d0700840a1814524823942269c129038603d420881151c3605cc07d80c100aa01a401f814b090e065c20b8ebd07f21cb467986bb060203aa243c6e50dc2464c3968325864a03e20e2c0611c1a3a020e1c1c302520d5c1a580f508220454030820d1fc23f6c94782131fa9070e07e80f5068602bc04e81c3098a10c20e1c20d02e603f40948357069603ec01c80f501820d0c24784c908fe070c0fc84b900220274030801523261b940cb8143012602441ec83d52082363c11d92ec838712e40b980fb018204a403081c31e22052c6d481f8838703d425c817308c203ec06081290686018402a8025002a0c6c1d783c309a61c5c68d882f19fe3c5478683f305ca11740fc88f30d861b2c31792070d061c9c3d88399038a070c3e584870c221e9a38bc0c11e321a3e22f90fb03f1134e034806f1e2903f6094835706a20d2c1a18061041a413c9598d1b207903d607d80df01ea49d4094845d113103d61a180af013a10c409492b50252018407a834d08b203f499a8e8709a6239423a8129069a1044479827d116d134e09480f501f6116406f9275113103f607d80f50252116407e91a3035e1fd422c884502ab039c46740fd81be134a07ac0fb01be017c08c812901f60d0c3478ed5068a0fb475f871701fa05fc07a8eb281fb030402a918f00d201bc70b8ed1079a4bea07ac34302521a3c76a83451d7e03d499581791ca6055407e471782521a3c76a841101f603041f6871700c23a2405582731d66340c2e18edc81eb1044094868f01f6030476a83ed0e2e02ac04e81bd0fca03d4675c45d232103d63478ed519d603d420b88e499d71044094868f1daa03ec06083ed0e2e02ac04e81bd0fca01540c0918e8fcb01a40358e1702a6394a38bc0611d1201541658eb304e605fc686468f825203ec1a180af013a10c406080ab013a008400a84b903020fe422e81f90d9606bc38b87f5096e121409d8e530292122c70b8ed10792024a07ed30f02523b541f680630f864cd46768ceb00c23a2465980fb01821044337863d030211743f288f30b8603f413982c0882304a407d805f0d1e38e406084111d460fb40c0845d00be4b5471c4411868602bc04e8411086133ce01f806902e6468422f4411882203ec06f805f099604720b2c0af013a0592347c129069601843478cf3251e4a7a6c1c3c3085933ce094835700c2336e106903483f3060422e80f882530d0c057809d00c604a40fc8cdb19e6360c9638d949b0733cc094806319b607e41a180af013a360c83c83691b2b47fc83a4d8380c6336c0948061205a005401182092432401a686c7db231d33ce07d805f19b6037c08e4cdb99e6336c094806300c23654686836b1b05354e012801507860c6a679c34319b604a40fc8cf31aa636569478ffc9aa7018c0308d531b0708348244d5386d24a9a66dc12919b607e2686c06300c2343266dc06300c2045466d8d0d841a411a66dc06300c20d8499847e78fce0d741b190b08fcf425c1b4909a8d7f0d8c6e841f9825207e435f46d18b36194235fc06100c608347ee41f983f204a403180610d7e04a41a1806300c20d741b48ffd041a40ec68d90488d7f083482246b1804a005424f831a882303ec06f805f022d0886055809d004200540ae9325012107e60bb8343015e0274218812901f6037c04e801504421b9420881f9248e1ac404882391ff91ac600a8023229607ac7fe44d380be04620fcc1f90072018c653834300c2017c2698f8f1b260304686868d208d134e0318ca701be0d0c02f820909a60464346c4c51c3d134e0318015004643dc6ba4411825203ec01c86e3235e0d0c057809d09a610446b0807c8823018c030841089a7018c030814b0823083478942218972066a0fcc145028602ac04e8021002a024c25183d503f2088409d809d002a024c1e484a300c6329c20885e50925104604e80150126128c06f834300be387c08c422180c6329c1a18d531f92387c1b08fce83f302740a1801501220514055806300c2008411c82a502723eec1048fbe8253018c07d834300be))))) (q (q (q (ReplayFast.packedGroup 6 0x30ea70ec46b08ea2f5a346cbff08ca2a4a2e3c5c70d19386e21c848d2266112a70cc4b318dd384e64e84ab19211e7e2b1879e9ba310dc6e84e11a4763a92706c01d03dd382e2ef866e9b2b10dc6ca4e0988e2114a703c797023d209e30488269c0b072c28a4e03860a44a2700c54b0a8615c488b4ddd884211ec2684dd181ce36526d4c3110a29365630991869b2311bc2318bea86270c4c1f34d6fa60243226aec7530dfa49826abc58f0b5a35563c687d70ce9354e18b81e90a29352e7aa86731ebd35263008605151d34c62d7923e9a37061405b4d0d8aba340e3bb87b10d2120f604b883c99ff163c2ca914e99e712bc54c47f1812e1fc2671c453196b3dec1374ca9812e22b2618c6030b2130162348c4297ff11bc2318a64955f074412482309393033407848f188de11c42318bec918f165446348d7839607ba2c8c5970b21235622688d38bb609aa463c59b1321164627085909173181407391f0916f166c651485b995218ba42ac47108c62a6a428c59b0b2a2aba427c54f25751a2e0bd868a825b153c09643cb8c2e0f2a425c069233514de20485368e6f166c39b46b9881a1ae2020c04100fd210e1ab8f2690834cf499f483f835e2142417c0c524391f2601b87c88583180416047a389421e8a0e9c1d3040110461f5841088bf00fc22f482b894e4b823f4c59724651f962ca92648fc7153c91a47938cee1e4a1ddc06b0c9a01bc6ab91211aaa01b46a591df1a9246946ae85f10bd20eea3f0c64d0c9e04fc017813d016637940c680988fb7018c4e48ca6877b0ef43ed8094845f0ea41d3803105f2463411747db8036007411580b5074d1e8e09a84968f2b04d424a85fb22391cee035806d05150ef605080a3045600c41d343bb8a42152c3ca414d87761f840a6414f829e039c46c414d8fb601ac03787e30f46181c334865d0b2601a489583bd121a103439d84db032606d43ff86510dbe05323f1c7db11491f8639e86070b261eaa39dc7db0f46164c46c873b08fa22e239dc06f00d2104c18083bd0e761d3489488f08fbf154c31547dd836a49b23edc06f00da163c2c98607229d1e8e303859300de01b43d185a11192453c2c747a38f46181c2c98915229e01bc036858e8f47164c3ed85a50f4623223edc59310561e8e8a484e10f221df439bc1e510b50efe0c982dc877720141df883f0b2601bc03485a30b4a213c42a83bb10810efe1df87df10810efe1df87dd109e164c0378069077a1cdc3c287a2877f1f74427859300de01a43ef8841082a212c3ed873d077d1f7e2d288048fb71edc2e4840d0cd219743ed47dd8b4620123edc4d108c211ec42c88470c2618a21dfc7db077d1e8e8a488548e7f1cfc3d147db860e210a3ecc02d003207ba3e6c1c904011f2e2fc85468f871a6c03247979b320482377c4070ddd1c5e02780f08d9316542ce859b18611aee2af85550aca328235cc3510fcd1a3e2d785ad1809171e2e387c28d1b171c76b87971db51a0e5358bdb01ce25aa2e3d33325fd16d62b48567180516ce2a7855f0aba301a291cc030aa62ffa243c5fd05e210ce278803288230b8c1d88398878b0b1c16282a322390b9e29787cc85930744219428d831e0b12110c5b3016a16d20b2c5af0cea1f54381878904ee1764292412d89be48d42d788d6825347b409640fd8b3e13d207dc0fb11a611ac46740fb88e2119c472409780be03ec0308097025203f41aa820d1f2503f602f80611c8638dc1a383531c763914947848681f703ec02f809702520d0c03080fd06a2123c1068f9081fb025c02f8cb501f611842088129234639041a792cf082e1904487862f0f62171c3bb40fb812e104409480fb068603f4110834b02ca0a3401c84c50992132c25c805f0e6a02bc04e866f0d1a23547c08eff02ee3584417428d80be4c6c6984165899605940bb805f015a02ac0be81831ef23dfc14682c882cb132c02f806102ca08347be416586960d0c030805f05ce05941068f8c82cb017c0308165041a3bf2173c039097220bc1d782e6844303f4265805f012e1cd4208812901f60d0c65b8e330a460f1419282210d063802110c3f900be027400a8165248e088471d83af079238c41708e3f01860514245839922da04aa341c05f012e03f426585231c6612e407d803f02963642243c2071c690f161a1866b11aa38a207ec05f012e03f47208129078a4b3c1a1805f1a3638d402f8061040e38da1e2c05f1e7a0d2c1a88fa2859f054c04942718872112a0e2c74b03871dcc26140f5804a005418d930f07c5025e09480fb082203d40e1809704e207141f68061059e3a140378061022a39640b980c119d50b2616482c2859f03ec094841101ea070c04b8271038a0d0c08a82cf259a346c1038e56859f025c07a80fb025210440e18271038a0fb4060845d02e64b520e2c3c50686045497d83af03890a3e91184c2838b00fc0608061038a1a3c72c41c580aa0a3c73283f305ca060402a828f007e01e403480c10042463c0e28273235e0b3c72f807d1cb6050c9208e46851f00fc03480c102e60a3c22f43c581820d0c24381651c2601bc1f983c4890f3b3c1f9806f090d09c604b8343004a005418d8097079a0d0c6a981c30252018413880691c2a38241a78e191a36081c7034271812e0f341d7834301ea354c0e18411022a04a407d82711cce) (ReplayFast.packedGroup 6 0x461c6264e09894e168431687b10f6e1d2c3498e09250e0f8c20692331b331654299c5ad0b95113e04280df09a60bfc22791ab190d113e31687b10e9614cc22785db0f7514ce61e84b3188d0b4618b830f05a1102e8f9811e85a30a9c168811f00be47cc96242d18576366408f40858b42134c1878317054e129c959808503b64b6c94182d1059a0a642fc826103d61442168c4a7054e4a7a0edc1d90455021615384a725664b6c269831706220c3c94185010a164b8416882cd02ce05b481d812f010a47741ea84870bde189429685330532102c0ed822a890f1404243857aa5c3134c15384a725b64a7e188848325c5121e94f92bb00421114243529f805a111494f503b80c20b24113d2b50531076e01181db044e02da243c60b253e121c887806100c602b42db854a9c0b4b8481d8e04a5c706b40b391f3023508ae11592baa5c330f462a846d17b14b6e33e9282a39301cc01491a49c0b2ff42328c72909b40cc1068ea489a74a0c426867d0b42134c2538f4900e2022c70292db1cbe4a0c15381ad0c4a4b8494f805f004a0f7497182cd053207ac8e452e3854e047c08b838302ae143c2fc91a4a5c3129c2d08f4925b601c4045929f25754b76622846917c1381670280ad044e4aea96dc2a70bee17ec222851502621efa426c5a1109a134e018801d09d6134a426d2830cfa120c25385a1054e3d24038808b010a4b6c1ee8431015e213296dc5a1094e3d24045807125060a9c0128de5109b4aec95a80b5016600b4702810105324474166815702392126426884925754b6620a841714c128e651c84a9146d4b5e27185ab0b194b5630a8613146d4b462548a9aa59f12bc2558a90845702b411552cd8c02216a964ca9d09662a4a962c29b053a01d495a52bd80e601d414e52bb854e4ad4019813123493f9e25e84bb1fcd4ad6130826300654ace039807102d506ae0d58118a20f181c8834f499e920f92956c0bb086145660759159032d4a9e17683a6a53f182c327826109da17f278ecf1d0c5d484e27185b1242648fa50cc59514314a6e2ca8a2c93f728b42cc89faa52f15b432449f98b2a27e25d2c4af17494a2627684e925114a4e2d6839521be49dc2c5821b0562175c14e812321ad412628790490a2d4a462a38543251f102488b5287a46a27fc942c4ab1401397e2d08e5ea507182c2d090e2a36b07748da52778b5a162c2e88674a4af1204666524d8c2a3df2916d22d1441491e0739261163d49160ee84e924771534289523589421e5411785a11ff948ce2558c4a9c6f38dc64244878c9e00cc1308486a1bb183c86e522d895e2842911c2ed075527e62ce89f8a43b166c51252198c263df286ec69121ba1ec42ec92d8a3e3012404851ed895631928ead12f24dd46ae25984ab18e5469688e829b049608aa8d1c601226d46862f7829aa31f40c41068ea286a70d941af8353212d46362358c42a2ab16c49329155247d3816702822aa317181c3bb5187895231128bcc43f188945b62548a82900f18443098c7a8f03496c4038780a2d7442492d4e0589da3812891c6fd2245459e1839018a29f45ec2a350e38c9e438a8a4c053063944ee21c9018a267095c3d39178a25712cc63651238baa09a287dc471163543e610d8efe9f733ee42294f879f0e1e02726c465086e3932876c7710f5d434628b8511062e462a864cf0d189d41fe792826e9ffb0a9c24f839f026a1e5424a85f70bf61efc14d851504960f3411581691ffa008c91050498bf21efa823cd5d11d9411621b90419c9a498281dc46708e62f9280cc60524993d867b090c89f93193c15381351f913ff604281ab02d13f968e286749fbb095c134479589420a9c3ca4fdb85f24a0a38ac7150ca13f3e3d5878d24c9209e151882693eb119c2388c6c9343165c4fa43bd8b322682117c3bd00ee08bc153813502d202d40599131035a0b127e4c4950bca19ba7dfc6fd04d93eee512859f13f127d62cc89f49f4f11c47d1c0e71ca53e6e2388e538ba6394a7c9c46715253e3e3e386f704d61d447c6c5db08a13e1e3a884529f03120c81941c5838a114a7bfc0e711a7234c2284f7d8c0e44da7bcd1c708a53dbe1798405074d3da627085971ecf442427b4f6184ae4b6a7afc4e10b2e49da7aac2f901b6443c6f24f518c9e459a7a5c3ff08613d266f283ff07cd3d0e05982c498cb12bc6324f3f8552209a79ec6010c062ac245dc0971175224604b88909e6b4bb428b4f2d805a00bc11880b51bc9399605880b31cc93cae06f91ca8517048c1454f27805a1c1278ccf2d0f213c5620b85690b953c4e12b826c9da30c444154423884602da012c0251da13c4630486770cdd3c362358c3e9dff165c8914efd81be452a768c0af1bc93b1625387b10f721d2c3ba916a9d2b181c92b4e938ea21e02744d1cb22761a4217dc2fb05da143a0ecc1d903961442732c23100623792731c46718e139862b286289cbf0c4440e4e5d85fe143a72dc18b01a604ea729c62d11ab1ec437a874b11a9393e2ed844c9c9b3dec2264e4783ba0bfc28a4e45817a10c2721c7770f521ec489793030c5538ee9308b2a9c5315b42748e289c6f12cc6384e3589be153c2cd8f2e996b32d42264ccf8ada333a719c78f1c631e6c2e54e2d89c21cda714c6230a81389e2d78bc69c4b3d7c2e18f5a9c3f16bc62e4c3b895e)) (q (ReplayFast.packedGroup 6 0x318c589861904ae180c8708437188d282e2598a0a9c6f01dc904439f894204d415383a11c6e4ad2164c4a1026a182401282a7059219e4938919f0b4e17ec0d8c1b123920a6c8d282bb0572008c1cf80b6859304d4153919f0bf6472414d911d04960b24616477d8efa1f8a164c135054e467c2fd911d05920a6c15884a1088217dc2f685910b2e02cc7b484970722455450f439f873e1e8a87cc12302cd431e2b092688b23164433c82a71f7709f40d682dc8b2316447dd50498c32186c4dc4ffd8c32186c51b4fbb89562e926aac5ad1aaa3df6270858c9ed3483c7004f198b5a163251cc1e5147130c61c88c30845f44742508135045e125a78ac595243916462c88025095e28322c8c135054e467c2fd911d0436267430384a1092e0e442c8922c9e1312bc54a4e3781de022c0b54e1d894204d4153843f033e125c1e781689c131df439b4a399fba3c947844a09a5723c224dac3050abe10e43c049a189c6187c2d5884983ee1492211c1050212059a20dc41b08450ee61ca83b8900f0e5418382711c361d3c091878d21f24472042c30701091efe4d08fba8ebb1d743bc47499b8e0d02346c6031ed113f674984fc877b0c1c3c042d188260ee2012c807004908ae059842a81eb184478c87e4804b03d401282d11539009611580f509560ef420580250b420c442b9850f09da13ac42443bd895603d41538a870c0a26d2115c02501ea08ac52b82d181ea12ac4d2422b81ea0a9c33c9283077a4b3c5348a79150e2a74180868d155609c43a787490f1a433c3ae929281eb0a9c51c87bf05a219e494180f5026a282469b822a941317bc2bf40f581ea12ac2578a089a6f120413e8cc899ff188c2bfc27d0afd0b4651c87bf01ea201c33c92830ae615b42a682a713f2181c3bb879b05a233fc20a853299ff181c3bb879b0cf248cc20a85cb0d1e11bc13e8cfe85a30b4469b84170a6534de2558bcc99ff0efc14742d197a60b4461a4c0b809a05aa3dfc8070f7e03d250ac30120311efe25589d8845708ac8d287bf003600c418d851291374974287443fa23a482c14d42d18b5e3c520edc115229903d61538a3905a203d433c928303b628847fe86070eee1f1c3e087d30eca1e142d6843f2526201c30387770fa62c4c30d827d0cea15fc15891a0887f0a9c51c82d101ea19e49418a210b5a181c7fe87770fa6302c578861b0cea0ac4403829d183e086c44d848b19fd0c5e3b8879883b728e42b9854d01ea19e49418ffd0c0e1ddc3cd8a210b5a172c4f9841313d103d607a8ffd0c0e28843bb87c70f821f4c3b28785100e0a9c7fe8b8f25262ec207ac0f5054e1684168840b087e412418b830f015602b416281da887f102c51c82d10c0e288415385a10b2a1ddc3e9822b0ada34dc2d68515061e076c158923f17790c5e25385a1054e41241888317013a3822168ca39054e048c09a82d10cf24a0c7fe8e37087e19e409186070eee1f4c44d8b130c3609f42d686750562494a44dc6070f8e1d9450a443f8c0e1f1c3b2843e85a304d4091860705a23ff43e387651c6e226c21f4a158872435c2598c1491372ec430387c70eca10e486b8b8e887f311c60590d7087e30f2168c13514724a0c5008a210b2a16b450a85ad0c0e04d415385a10b2a1ddc3e9840b00e62b4c44d861b1c3a19d428882b105a1285630387c70eca1ddc3cd8123142a12341c884a70b42153431d863d0b9610341f1815702a60482616c2c522612a46180912894730094403c135094248d424b4025804a201c6a483bd14722a945429161152128e64038a3925a22ab251cc025100e3524616916d077a11c49178a38985b2a1c1de9161152526d65558a79077a1f1c3e08765219e1e149494807804a201c4da8a1a93f7095c88349b58c0e27ec3e387c10f0a433c3b282a71c2612ac9498c2c900f009440389f9136a27fc238924d1efa184c5834e478cba145a4dacc470c0e45846314807804a4a1494384710872181c1538e470f8e1ea4926913b0ea21d9489787b305fe113406f89b5100e048c115913704aa18bc91d8268900f11c421c90d70c5a18bc8639245100d44de1539136a50f3ff43038a0b22c3184c8b0525988961cf43a7523b83ba48ea723c593230e18547235187936a16644e04e478872181c12b862d0f621bd43a587a704d209c426e8e46a26f08ac3df91a50a2a006c3349136877b0ef44d5513782ce05ac05c8094a22b006c018831aa077194437e82690baa44da7feca210b3227ca70ec4ed09d64aea704c2a7045616842878511061e449495d44d38b2a2812243c61b0ce9102e25385a1003a022c18b8f4885a347840f582610531059630d8164859b095c30a8276845717e427691a483b70a9c14d829d1c0a09841154025804a03d62d08ffd0f4502760388077013602a492c4085886e4062012c4d30622120c94182d125b6021401282cd0815009618b8311061e129c2d082a71c0a076c14c829d04c2098c95a8157221e0274012843101e9102e0d6840b00be047a205c1ad081601cc05280a701524452205c317061e168415381db256a102c88e42d185a2113e96792c885a31534269831111e2120c18b830f25060a9c96d8085035a0b441668e05090e17bc306829b02ae113a702c073003e4b12478ce0511e2387496e444f810a037c30384d305fe113c704929b1ef2) (q (ReplayFast.packedGroup 6 0x383c45e87e70d72210c85148e180aa12bc25588e0815702ac483c097221102ae0558021002a34dc13e8e07120e38c2884c4af115d3ebe25788f29f531f6c055802124e219bc1558138921f12bc434490ba21203f2483c1ad01e1241673e85211d3d23962d78fa8916310dc927862890d7165c3bd878f11fe12d67be81dd03c3086c11f4055a5ee025c4588055121e07844838557012e22c40f089070b5e018c02f84b5120a15cc7d79339216d12d604b88b103c2241c957930b0259078603180610ae2151202ac56700aa241c308888f0f6e1e2c92d92af120e1494271890a80ab025c458806300c201542a2856f120a2394435890b0ace1a443d790cf0f621e3c3bd860f0b3613842d687fd25e6163492f8183096a078435b525b8b56242a46dc0fb11b6118c4874ddd89463772096c617025946ce1f691b2979b023c5e644258b2e10923cfc4a10f3d3df62cb8f7c8fbb19ec3ee4d538b4a354a926c59724b51e8e25087a2a2b7168c9264f3d8c0e3cf26f4c64f22b50f863268de9228a448404c43df87c219a41ef52c986ba48ae01e80648f7b46cc1a886c70f7a003c002922a9ef318147bc52c180a2371295dc0e723954ae6028831aa5670c0430991290ea21ee47305153817a454a94fc5950b3a30e2949c07100ee0f92943c07300ee12628d0c8411d7e468476d528587ea122c96f4e05854e029405382c51c0949a68b8869ca4ab0aac0da90c4a4a310e422843ab87560262926c4ed03ce14420ecc1d90461491609980ed02d548ee81482091d3548d60198131258910fe0c4843ea46719cc8014f2780e601d488e42299e4e08a290cc077243148be0f98098a14f19cc85347a382661e8a8e9c66f23a605a2115c09f04550b0615882c0a45b014c287521d831a1c1288cc02d223133f63ed816902da01cc8ad80cd19fa014404c921985da00ca5a0cb41168a11cc5a94b4188e22d02905c3ab09d60bb428a5209818203e28e8c24b0461456e018802d0c9a1c148ad80b32393458c04c51aba356469663584af190d122638487a709120a226a4c6071a9146861a48ec8a21f19cc8424bb7888612845db8495074e04cc887516d80720192870d0e11cde08347fd4b4188ea2d0268bc04d1a2d459e05080a30b7540e675a820d2071458659f82b315b5420e841867320c1438610982071cf92ffe5ff8a8308d2298a7e4ccdb1d4d3c360b6816b033e1c1277fc08f0fd938de0d784d89c6318dc31a81010239387613282f09b4b2cc41598acc9aab12947884d0d819e03442fe4c478902190a616c60f23492f362538dea976f12842494a4584b2095c5604885910a12bc44049b5a4aa1a42403c64120d51e8e2218494899f083c10c8e7c878f28c41598a44873f105c20a8bcc83470ae46d24085810a11840d18025045f129433d81b509a9068e0d18f150c0634320d1cf15010a45b42308025054e193c117839f0cba196c0d184cf0f450e7e1178025094a0a9c3278807073e17ec2f3879f078e19ba1cfc0251c3a3f22117cbcb09c20e7c5dc822f04ae12cc588439f953612cc55241a3804a12941538135034610fc2fd879f00ee30b4056839e834700940d184d8900f118401284a514211e8e01284a5054e04d40b483c90f451e7e09a84988b23164486b46ad8142027c16244ef80861ab2212c4e10b150f3e2038e36810b021478a916083630c1c7864085810a06c41e7439f8bf60e7a1e7cc4704aa3da411784e123a108be3018a1b084a469487041b189de00942f79131045e009415384a50c9e3c442c9916717421e7c0d88bb6873f04d41cf41b1887206c2117c0250bde44c401282a7094a193c788859313aa0f3c8b3822e8f3f00941e7c2a7094a193c78885fb026a12641e792508f031dec718422f93b226d44e841b1a0320c144f7408583621efc27782a70f0208bc04284251aaa201c3cf4d5589663072117c2a7026a08ba3c0cc45234231846228619054e04d414d911d0562086c6aa41b1a2da3bfc0d891d11dfe009433d81b5188e12948e48425096631143c0839d17d947260d88a1a9dff2f2c77f8bb90966284a77fc2a7026a0a6c88e82b104361e8c1c88eff0f1a1f5c3fe91a58c32186c58851a1896631327e4c4a51f9145e69038742a2ab188c8aa516d804a20fe33b883ea2cf19dc2528ddc8f030c142af8780a2ab19dc23d914d8ae2190a898c67708fe47da0d8c2a7026a06c2786c30517a928460d784da8f3f31848b38c38810b31ac0428c268b034b0437d44ef854e0094252864f0b4e3c421cec4210739109621c91788593109420e80b6804b0b240128a1d004a0b2489884ef1e2a3c2492684af161513be4fa8f0c85930b24510879f134e0b261649131142211c450242c9859244c42cb914d23490b2689885970c060b248aa8580886713bc219479fa262165c3cf4a11a2da4684898802514223c5490c51a5a43249344dc51a1a26246841649154a34326ac8b6c5972262458630185808f3f183c270879ea2ab11ac42a8a82a29b11ac23889fca26f184c30a8b06a267325c2578c78a2630b2451182c9095e284a7b4c5fb233d311e2cb8a2c94171c643524821838e1ada3f4c61522650e7e1cf84988ebb3dec22845918eba1fa2164c2c90b22009450e479990421e62164c591059228823b6c6b50eda12da164c2c90b22282c2708597153a) (ReplayFast.packedGroup 6 0x39ee73d85871d193a4674885871d6d38fe053802903fe01dc7578e3f1d0a410c13988709d07051c0cb48199d06153431180a9014e20649554ecd80ea01cc76651ef80ea01cc152829c9d9b0a8c14e4e838ac2245a739c0a7005245ec74180171ce51476766851d1d0539ce10581ef1ce5468e05480a70b6d43462d090d0a1bb00c401782649f5f16842874dbd8b321dda51cc59714710f9e1f383e305fe0e448f74b698c9e19345b44c3d8b2a468a12dc55f1f5d038612d80e104d524de183924c884733c42118dee8d2f105c532442386a2378a072c0e50c12108c9798a8288474c6421184490c16182434b8c7903ca182c304910d18f11a5e07284711879108e3058609126e3112072c42301ca06bc98c869708924cf498d4c7383ca316a34bc0e5084606bc99393190d2d24de61f933321b91a5e99c8afa8bff185434b8fdc81cb108c0dc846101be1824072827f0239039621181af2632182c30485ff02122a0c54a8a9b126e112423980e51b6e29946df8cd118e60dfc6dc8dbd07da019434d871f26520cba979c8551525108e23086650cb613542114d6d80a635b418e442381be118408c930108464cdc979860910a9108e23080df0232108c980d1f32601436e0f28a1c8847108c99b8449264e4c6c30a81e50b36436a99ec1e52219108e99b80e708c2037c08c81210cca199c8f9842312894cee2ec8268a66f4c649999336a673185431587b10dea4ccc7ee53379506182c61f860921ba311299ac60b0c1215f2999c60b187e079454152ef8c16313c0f28a86a1bb166c86e46cf8d9e21128abc3c901764bba3add15709e91ba63ad86e8a6630f3418f532f87aa43fa996c37106f23752995ccf106ea335a994c59b2097137c7974c739b7e0dd46db4c3d8c1618242ff8c3d18e631b4224859b209631c2993c609264d4c6e305931b152945ae2cb916aa64f2a6c3048c4501ce25fa992c98f01ce3152991c59f24cd4c6e073897aa633182c30485670ac231e2979c9791526039c61e51ad8ffa46b497948498c3e212298bc7710de535c612c8d70a62b4a2c2a54807900e4282989c225053d40062d185109d1740047458e78a003083410990009c7b015c71e522f8cb2195411f922e9c7b016402e8e3ca62312fc0cc530f80ae1ad2986c0310052008c00d82a7044d4c2e0e490fca2b303040b99158a613012c8f342878566097414353058c2a223a28bc5a10a2d4c0e03a824d22a54c06333866502cd2cee59d82b315ad49de12682308d331654980878d0b1649dc2e78698a6031f5c3d585cd0ce942b6200833ea09715748b55043a15a410c28d904aa15b147c28e90aca5ff159c97f499b937e07944cd52ff8ac2155c6504815902a02da97ec03b00c94bee06280f8a20b441487e52f9818a04aa97bc2ab02d14bd6242813aa5df0ffc21652e98fc20eb2971c371239d4b8617283f306554b7601b806493d7166c4f552db813e02cc2164e1d806200bc70e44db8cee136a968c94903ee262a957c4e90ada1442945c1d1049245ea934c40505e60d026d0c34d1b41496e02c805b04f5004e13d910900b2004a927c25104054826128924883e3014c0f851fb8cba333a13ac43708ce09d422651518bee1252884c27704f605fc07c45538b5e154c92f4d039c66340a7d7c4130606172c40780fc9ca72db41598b1a9c6f1ff4719c2b105a938c63c587d69a470aa416a4d039a6246b43f14cdb88fa38da487c6011a0512d6270877f0f1a12d427b42c18b5a0b0416c49079c66162a479c053243123be1e491fa91d719dc23d864291c3133c66d48bf80be4b140698032917b061409c48818072030c0a2812b24d20192434c3410062080242dc18108ae4822427c3f9251521161f982e50651210e061817102551fd625e87e982ee065a35ec3ff0792024c00e83a682ab00e435e40fb83ca213a055c84311e603ec23088450156037c8c087b10dea498443440ab913202ac07d88f3108a238423088cf10b61fa48c08e530f62055438487f5117a12840d68d228fd3018c03084350bee151c475860110d21fa427188ee90b7183c2a686290f621c243a5885b086a11340aa87f5094206b41558167024604d443491c31101216e307854d0c521ec4384860110b622f424a849f117d22f609188692386394c0aa88bc91e701547d780fb00aa120448340fb80aa12bc47980fb1c622114467805f0232394c0aa87f5035a226207dc0fb11e702ac421890f11e53ea609a85fb053538c602a84af00aa037c0558845119e3e6c4878fae9c1f15cc0f790e0921f47e444c48bf8b3a22fa0edc4a1026a0a9c0ed40ab815601542578898917b1fd48cf88808a434194290905e910b04d43f3c2a705351eee04b88ae8d73039c930428984b20a22055c7e703021ae405588e1108622f44428259090a183407d862d0f761ec4060920902aa1c2436191710256470c43448bd80aa210c47086b9015618342f6919f0fea243c12b815501f61eea421c4af00a91f9e02a84af01561ae443488e10c1a17b412b80fb0c5a09e43d882b30dea22148cf87f502aa498235cc055095e21120cac1950d63454403240ab81563ebc02a448f8246470a055c0550cf202ac31a848111c2177c2f6805500c6442435884951f52123c9878e0f0fce1ae4421834b21451ac62f580630cd21ac424f848f0a1e)))) (q (q (ReplayFast.packedGroup 6 0x29bc2098a7ea5af16947a852c389be2122959c60b25854aae230847d08fe29bc55a92b315313b2676490aea4af15c492b41cf839e140c87e52a18b5a16bc6525299893e16841d0830f07c94a1e20184308f03166c2d6878124991e663cc85caa30b01b48c24cf7899633da938c051063948f686e8dc69c6316bc6988e310a49489e2ab89a091ff41fc47f47e3a0fe1f8a912c5070aed460e3029182a44718546a6c6011a9913de0f284f6a42f1e748f7c789109127f625789fc89ef181c3d586510efe1bf499d84f6a36311ac7a747bd87da1ef28d1c173032d453e298924ea1cb0c4428b413f892604fa291c3f70a45410e6e391169fc329ac7ebca61060e298a6c2c0511b093f5633d92709efb16b47be4fc986c21ac635887f49f1b0fd49134f258a1e13ac7a44e6b819a061409d48b18172205602480928d77371c19e46978d2e2a4a195c6bb06551fee2ef85e91f1913e60f284f904dd085e20a85ca841722c41058815097e4a82105c7fb042e082c25f8e86916322c47eb84bf204122c64588e6b041212fc7f04e6b897e39aa458d299209d158e310856308ce22c207ec30701f93bfe156816689f33c9427c41b7836e378277cc59d1f6528562ce8a149deb0ffc1e483a89de3197433582d49ddf319c2578c829ddb19b416b4eeb864e149a774c67b055646c2764cb3906ba3b22773c5a50859203e2cd854f09be172c40784f49dcb165496b4ee38b461452770c2ad0262447411a81629a5f03146974e8d85fe0e445e64e8b88ce38fa72bc0ed229538fe21b8307089538be1f28e21817602426ffc5a51dfd37c61f781830e59360e129923c99b30f3491145b385560b62291c2e324490cae2d9852282ff37fc109820d02fe3b8c0e48ee482ff05fc0508dff041a3a2a124c343197907ee1ff8d8282ff38bc74682511df2395c74682511df238fc0bf8cd91ddd05fe6ff817f0f9a38820bfce8d04a23be41248ee700da093c77580b503f60cac7788d831dda0b840bf432b9df23b9c03682e502ff14641fd8dff00ae084c7718ee924363bb41a58df106563bd48cb810d233605fc7704e8d9d1a37fa7d8c42d1ebe10c47c6c5a52235360e1bf8d829f0713cc2bb4d2b87da0d146954e7b817a100c73d4e0185d638027afc42d094610c2793c177248514fe01682008a7314e429f85fc9df70de46b44ef78a5e49a2717ce2f1dc937c601e82e107f60d1c28c8df09de71d1c20c4ecd8d3e4b2275bc06500120caa757c3451b39075e0eb82309d2314d40ff4e8da2f607247104e8ba2f63b92742c377197939ee1c191fe831f063c0804e7387d60b8c1cd4e6d87ee49f20bac1750e59396617892169caf170c7794e3f8b823bda717c20d1bfd38861098ee28e171c2c1444e0186ea0b9a639c2ad010605b259ccb391d7e0d448504b39868a0d2c76a491b95aa0acc59c491793620acc4e2491389763e0a481cad305662cda40cc2a5103123e625383dc91ef23dc7b883b51de523de1db83b11de122a630587229117014c18f4889809203c243ac04d0c1621d2443c05101e121d6176933090db182443a886d08c611ac547486d90ea182443692ee90eb182c304887525de119c0f28c9690eb182c304846308d631ca438c46717cd21b62338aac801f003c19442118422403481a82091d4d08464368211041639ba436cffb042e39f2414c47f0c85206614f818d0531133e2678fc8902b3f541088e568ff7085c1058e588f971f2c47c8e2e8273036409c47cb8432083c71047c59d161f2c10c87c48f97085474547c5841e39b22ddc35b215d07c618e803103e1147e00d803106390b160738f8d220d0b0e20a84c283eb10dc233844c814f039c883401f8ace007c16281f500ee01cc46f82c3014e240c24f8496814f007c16280a712250b0e49180a900560d044668599122602a403b802b00e6029c481849b092e445c47b84350cd2118c80c82ff060e207448b40a7895223da00fc1f5015200ac00f8340814b01c403a865d0cc2091200fc0a9005607d488b854d1a6e147c31182c50152029c052801f013601dc038802700e6153424086430c92468c161865f0cc23ec424b88150a8613a42dd8f0d037a15843fd45bb80e2009c00b807301e2043c0b4451fa34607d42a6851f015200ac33084810f89147e31180a9014e00ac03a802900e644742fc917b1c010b160fa80a900560b1488b9155068114761518f268a37180c7af43c58b4a4392162c2c50a9a23dc1e284b312050f1605480a70052127494385b70bda17dc163d17b0a850b160fa80a900560d020fac21903e902762d0809d06224a4a0fac2c703ea029c052807500e6153416283c50a3617bc2bf891e858f07d405380290a9a45ec05380a500ea01cc3e583c483eb0b1c0fa88a9058e07d42a6851d0a36228228ec0a7005213a4311914e8a37029c05485bb005207fc28e851f0a3507d603880751d9a07d42d182a904851f2e2f787ca8ff701c4039816310da1fec77d8886858f206473980a7014a153443a851b0a3e247c48d82c7105215fc1624829a3de20a2163c0a7014a0b1c438451b814e02a42dc80a7005207fc03b8e8500ea39ec746851b123521d62f780a7005207fc052807500e60f14150887110ea246c445851f056639fa438cfb1014e00a40ff80a900ea16ec71f8e911cf6147c43882b31111) (ReplayFast.packedGroup 6 0x3bf683483b71e3d3b16790907d076a41aa749c70525ed1e7e156879e9d1743748214e598bee17ec98c4d1b8c26353200ac0151a3538fe00a934c9c1f00549a540dd802a037244dc015113510ce00a84329b0700548af4d6b802a3962479c01511e532a600a8d82980300548b94a2f802a4c0a113c015044d242e00a915291cb005476248db802a48620d1c01503450b2600a82c88837005420d48cf802a4ad245dc015258922d600a90d0915f005492e48ad802a4882455c0152461219600a911e816f005405b483d802a4352019c015006520467b1845d1e51203e3c388488fe31e3c3c341b3802a02cc96d81b28fb7165460047bb8b4a3cfa3cfc5a5011e091225ac59b09691e5684f848b1f99158e1538fa90f3d06c6183880e81fb2f840d88c02815703f47498e3e812f485c10b4023802a1e548cf82252695008614a813c802b008c00a827d002a0084055406385c20c2202fc25701be206a02ac67b055646a200ac0151176015400a8063012e32a44578f4f0f621d2c04b8023037219ec3ed883d10ca3e8c3f888110556129495988b51d16158c77e88aa80ab0054011805f00aa1eec46d8483012e46c465487b1086e1d2c22680df115a04623ddc0150f7522b60d692a8914f081c663489f83ee155c0b24015802a02aa2b7c20d1ad5005623e8023045e0052010c47f0add00560118021002a03c493a432987da0ca244cc0e709f122563bd86f526761cda448c2572601217e156808f0b4a091a41cc2ad0b4635523c9c59f09be242a2b7c05f023e06bc91a406380c611cc23688ce80c722bc23388ac80c3188c32340239122018c0308015004615bc4538e0f0f2602aa2b7c56f113e018c03087df21c21ec40ee86f510be3f7441c456f8ade018c03084ce8adf0054011856f03de018c03090e0815f16542d585ca80c7018c05540ada3323e82031c89500c628bc4534063912202bc056806300be455423d889f0b7216bc44c90b508ba3eb244ac891015e02b4031805f113222544539155113e16e422a845711c9225644c846711294d6e26f854f09e9302e0288c0a9c6b180c71a41d78496075a9acc3111f5d391e2b98e470ae647ae32185eb0a253ce62ce8f38884b49348f58424a6af26447d18c58a1b7436c4d34d1b80e6346a7f0cfe115120c0453d4007828e001a2dac5610b694d563399090a6a70c7418d85a125e116ee1a485baa1674294859834521791a662d68698a6a30fec197534f854a0a62991c3072645466622e845721193e1602e83fb2331244e7c284bd12253e167c28faaa69b19349a64f85897e3e129a6c5fd2697110c2208032a693170c84240dd8bee03729a3c0d10e2d4d0e38b88870a294d0602581ee843f071c10f533f8c0e039c38a533d880e0e9a682c06b1a094ce622b8ab4827306341498138a66f2f446068305185d4cce04f80b3086142a61518298a0b342a482c8587213d4cc62e090be9beb0fec6fa472380a61c8a997c06d23352846334865d14213e7e22a84571f3d4ca62f785f90a854c9e04785a51e9113de2cd84f6a637101c36a5319a086152a27bc56109ed4c3e7bd88029e63166c798516b8c0645aa980c6151035390e3008e428fbf18443ef52fb8ade4bc2979c4e91dc54bbe2718848a5bf09fc08d52d38cda198420084d0a513165413c527b8b5a16547d95235802a008491a5137a26e206a8e7c10909a9226e8ad889a945f189c13f493d945e24f40738abc9a43014c6904953a39e254a91ac0f1023947de8938886a39f0acc49f40dd81ba10ca7fbc5c90b823fda8bcc6050c0e2942830d0610b864192504c1e5141145be2ca8c0e96ab2d5435c8956a28f3dec13641d78bde179c2fa85fb03ad43e606a818e9d0705c4741488182e222027e4c03d1f913c662ca8f18a12f01b498746bd81761af25dbc02d176d33f63278cfc810b13cc042400782f6001a81dc3f325bd39ce1d88e728d77178c35d44278cf247da0dbc427036d1fee25187fa9d5f0fb475741f3a2de07ca477c3ff11dd3816203920e909f11544274843828a210a015c02b1c09377633b8ddc9163057c4584e6b82a239aa0c5c18b228d3d562f485f10442151c204864d2242344404c4ec981764cba762c2a7246928262cb8a08877b165c1de4e6d8c0e40ea5dbc019176d33f632c8cfc9cc3016c7364e05802e38121cec4a3073934b6275928897df12447aa4be397c612bc5f74cf3997a473c1f14b398c02181c5524abf86e23562167c0b9059d2ad60bc92fa95570fd41d884bf082245e46ed4229852a027c050921d045203346394aa395462ce41aa834d068e3af2551caa315560d841ac8ec69557425c1b38eb895473b2484c4a99a5a641d235dc5eb0bf217c435d4a8d849e080a53fc4371d8929be0128a5d8b4a438a524c4f30ae929062d78fb2935718043bb427984f233cc55548578c4638a494a8abf25e1214e1c78d2d0719136e2b8880a842f167410b441d835e129423f84da86db037c87c427984f219ec52e4279953229745208a8d14fe2a8c977927b0372135c26a839d083a118423f8a6f156a09e416c82a9135509e630c8e610f5e1bfc3db872b0aca214c42b82b10346292412e827904ee1174106836ca5570aac16e4a8d94ba2a8c0dc84d525562a32551c49d154547de31191f6a5df4bbc0dc8a5ca5df103426b8de10946)) (q (ReplayFast.packedGroup 6 0x400a63ec0bb04792d665b98b5b08c62d925abcb6f163b21ac5b84abd96ae2d644358abc962310e43d347a596224b3212ec25d0f492c4658e8d4c8fe30e543f24277840e09da06ec5f901b91f963f287f1244d21ae98290ed244d203e2a884e110d6203a3c9c3070f25187663e8b110c3a2ca263ec61f0c4231f2731ce6318a53c5e10187c49867129c99344f58abe13d250ec59b143922de2ca88b68efb1df43d440fd986603f22c8c3070b21385e70b820d1e2d3b76829820d1db9444e206911296a32d44233847116bd2c76308861516392f566048bd5072a2fd20ffc0b503fd3b4e95191a11da54a8e8438eab06aa422a8d0c361068e3ab2597cacb05662cba8a3d15f1c893d2e7a583e4a1f7040408b4f43816a3d0a70fc5ad1c3d42ce2a784b49ef319349514e3fa44643ea27dc7ab1ef240643bf84fa9667007401880771c7e0ea22ddcacf05662cca1a9c5bb06a6451c851834d213516ee85985bb21420d3c84c514786b20d1c8584c33a28e316c18083051865451e18183051821430e8619320a15716742cd8c329ecf19348a34edb8c063d9a769ceb306964232747c57d1da5204e74788129a1305c40b983ad1a121cd2769c5b50d890dae104904c86cb122c769435fa6de3b6c1b5835f06ca3af2420d1a110824d14855536f9db64dbc1b083591dad4dbe760836721450c76017831ca14b10042184edba14a4dbc1ad835d1db54dbe76a836321794c865ea841517f93e1e9908e7c80c319e40304e779cee3e1a990d02d06a240c2852d0a521420da475f5143a2fa0b623dec45d0f7907c628581f09d1f083474742d7a3da0b5a85bd1b72666450c2184d2584a6349276fc039006e05fa0f9c1f305a93a667698e990b0e3b7a855c8412641416e85b90ab0b0e416a972ccaf191a0d146534d9198f212cc64547998b5a1e6254cca991b224b9475152b5a56a43042e190bc9f0f3e1c83652c78ada202a6c8d2c7068a3a72638c0bd085d30166028beb17be118c5fd4c05980a36442328c70980b30146294f879d4a0d2c83b4e03860a13f470144f58c0a1eac3bf830509ea175c80c4f259f0e3c929b6c64d09424aca9b5d0ed0c554da642f9263105637fc0e5807500a60bb447988e50f463cb29b3c59d15ed4d969818f0280bf017c7828ad89da3108476853638b2a11cc96652df85fe499a87dd0fb15fd46ee77792cca2d3165c2cc8af292cb24c40738a0480bf4ca402f89e0914701d403882429037175c228405f80be4ca44b2861504f2095c2b391bb103512b62cd8c9488d7167479b42c3894204d48a84275842e0b0c1fe817722d1017e99486150ace2eb42358bbf035e09d402f914a84eb4ca45d6846b177e159c3138b951742119c13a862f01be1ec43a58a9125be2e1a235d329114a228c15681430c2a159c23586290f721dd42568b950b4a023c53f8ba0895b0b0c0bb84ad22d1091603a807104894d860ee85fe9d1f3a8475485871d1d48c64fc8d4c95172a0c531832715153e4e7c98a8308d62a1a438d23110e14d7e2d68f388eb713843ad535d8b2a1dda96fc4a5035e11f496f91f302ce198426a52ed8b424bb428b535b915e3b8a02fc05f04f14d362ca9222a69707947ee533b8b2a4b32998c50b10554ca62ca8f36a63307dc52d53119056236c6ff508583ca26727d7c417015d36f62d79084836702c40d9485d8c0e36f2011c85d004515662ca8558916b0a4445a4021831a0082792c59b26b52ede0178bb699fb195c67e429189d63eba0ebc29103ad20a633b8828920f165448348578ada215a770c5a11e4936c61318ee08b3f05dc6d8425b8b3e096a6d0c3ed1b414af60bb9310917f4af445f45598ab2243a113d2bd044d4c0e2cd859516494c062d085109cb317b472c4f49803a02340288f4885e30bc494052f7880610b296dd20126514b1624e84a3184938de3e98e36a56b172499852a9836a129492a80cd25ed4a5632e8661047d47b608f91ed031d4a3633d81b907393bbe9468eef15f94a36238846b15f54a1e0dc812083eb039c0fa4f9388e23e4a93aca9503ea2a228f6c1210196047a8c6c5fb0bde0034994512ba3da44aa864c47123193bbe2338b08866b0e341c78335063d27d64fa90c89c333bbc2558e18963b2c742388b00a4bb095c05347db8c4e1f6a508c66b035e284468b90c4a46b16544f7523188da11cc61f44338866150a910c2ad25653ebe1878faea2df16748b752198096013c0b6521789d24a54175929093ef16744fb512d894a19ec89651b58b46446a8d8c595145130d62ca859d186945ce01891729137168c44d5173805e007489e85a322e546a690a9286a33307cc04c5173803e15344578c010a1d2d465a8846b16a5457e05180b303793f3e2cc83951f9d454e0739182a28f12743374c5798ea324c4768c56a25744ac640511f85564a32879c2ff257d435624986650bf94346175928ea16b08fc9a08242a13f36bc08f507d893a13527e6c43701ce451c2264fad84ae46d27d4c5ad042d1f6e2da87db121d2f961588f6290e321c45ed4be397c612ac2598be49f470ab47d0c08f094e05a2790c1251e413d8e33d81b50b653cbe2cd890e9e531f4c3fe4f218f8246e48e14b2d95920acc5964f1f8c063cba3edc59b0fb53c6e05090f2979f16742cd8bce9dfb170c7544ec59d8a3bf41d983b11e35) (q (ReplayFast.packedGroup 6 0x4c425ebc651224635325bfc1dd25d92d0e259812c95c3128c26a4a65895e04b24f3c6231fed25a6274856d0c464a4410280b504a2445c714412d825a2992162c1dd128504b64f38bd712d20b145f485af025a2f9c5bf88390c9e08845a18dcf05662b825bfcb7f17ae19e40968be712d218a45f14bd7858a2fa45f6855917d525a65eb8969058a2fa40738ae1262e2faa3afc5951f6904b60f282c517d204b40fb8ae0858b0b145f384f714c90b164f38ae1058a15b45f693050f621bd43af81dd1fba29923afcae1058a15b45f693050f621bd40528a6517ae1ae442f8968858b168c57084e9058a4004287915b03ba29949a18bed0c461d7c90b53438ace17fa99dc5d90e6d4c0698080a4858b2dfc5f58a652676279c57082c514722f9a162cae126862fb4274859514ca1a443d8874b26c20294771885f05fe2f5c1628968a687168c27486790c4638a42b68ea1199e190c2a18205016a440299dcb7f0a9a159c67f8beca66f0d4476f503983d2079c0194edf9dbe0192150c8cf054139fe81c8219041e39fa991c05d00de0fcc8cd4a49868a1aa438e919705c234ac18585191491421684289dc9d4315b480043e380e201dc1f14e499d42122c724512ba3561574895484186be36d4420477d8b361df250ac43708ca2852859c5ab216536a62d08da8a6430afc04c531d8cf64362745ce8b222d436630590d8960b039c58247158c0e1c5298bd227262e4982809c52f24713fbe1f583b11bb53ad638c841087f301b4396400f8d821c7c22e83f9001e07e2738ce712026084c75a4e71842a08647384feb8c9e0afc04c8391067248ec3404e699fd63fbc1a58e68a5874a2c11e443f887e0e5a18ec0190639369e0508da6a1b3168486c525987f240b28bfc05b24b128a63018a289ff345fc1214ff78ada19127facff71fea170c7fc4e2f9c5e10a2954c2b1013149660e391849caf0a4472b920ba2b600cc0f488b489db168c27681e70a294756326849f0f7538c630b8e30a3a7039c428515388ca454a492c555124946ee2718fb4a2270bfc88951518c0a181c531511f8b2a278286ac4ab17e1432625385a123a5412e25386b2951318143038a88919b007c7d488cd0b4a228a7e6c079223d3a364cc80e718c124ce50380e71265241e3c08e8d120d1a360f2868c9c0707947014fada032175c78f4f4b9e9610a227dc603060a13ea7bcc153048529ce1828a728f27180c3c944f58b3613d2710c04b1c413da665e8cf307c921565568855151d2d9e2799337060e2d9a776c65f1dd928a68b5904b145138fe3018e3e9e7316b413c4f2f844a4c3277fc7d90e2d2d5e3c38b5686271bd438482888117129c04583129db7400c1098e9a9d2704c488e4e63822a044c8a54e43a192398a71fc7a923aa3b6a707c3d307aa33f48964e0d9ad21f72705c5e91c150db60188e0c8513472c1b68288910b3da44424d2783da250a378c6030b361ea210fc6f1043d15762ae8f2e998b095c7e6493192620b445024c1b8c06349a609c6151f5a250a5eec0e7187d2d9e1818bdc94f7166c53d4b5788aa0f2a53dc59d14f52d4e2a892c2969f181499142298c9a4352010c22900412c4610d90de957b38fc96649438ace029430786c91a9924962d78f388b6706b42d948d5951a1f12435c25305b11aee1558f788c530ab49b646138ba6119c8b745d38b2a167460d458d8d7644fc28a446b9a1a4d0a166d20b013109c60da84a525523a4a052c0a5268a3c0a0f0c9f91e0503d62ca85d2814b4c8412b861501ea182c30985a3014a017c90581e1111e1ec43d786ff059a44b41388ee309ba13a446a86150c0211c4588892484e3185446a80a501ea017c30985a30c164c849058615111e1ebc37f82cd225a078423082570c4e11c4233827125f623c2138c05f05fe185444787af0dfe1ec43a58925087206b422880df023203cc13d81f718dd078630982711dc613a426e85670c2a18a43db878b0f621e3c2d180f5055a11ac0f0858c88d7159c30a86290f62180499082570c2609c477184dd0f4e13a4052843908d630944358c22924b32144358c8284e3185413888d5a2de3c2a138c2ff014a159c30a86290f621d2c95f827108d6304a166c09905623314166448f96ce09c45a940a58c26168c07a93210c2a159c31384a10c561ec437a870911aa017c05281ad124a250c8e580df091e3bfa4a1cb4125f62d5c2388abc924b4c842b380f50c26128402f8627014a06b430a862b0f621c2498e80df1dfe048c8e18f0b187a174e2ce8b4e814b12842d182ad26da029409a85d31e6a44546058e0f0929235607a84a10c9a168c305911b00bd184e4fc8f368ba7128409a91511dc60c5401142d181ce174c46a862881eb159c99d9345237603d46a6861315f503d69a280f50ace390c96a8d4c81eb4d144a78943124a017c30582a90b463d9c4a38439072a0b4407a894c85a3168c27492fb1dc6250417f847324b20b428ddd33b268a159c8dd53458b2a4d9a721c0e71c854cee2b38615267645bc6a6533b8ace185431587b10dea4c8435c8f3712e316542ce8970a64f18043d45321a65209e23aec0e70eba1ae2951d33b04f1402e80582131d4948ee2dd8b2d064e2cea0c3c66d048d0486090811d030e04022c6ce1f22de1634581884918b93d9e33d8f66a34316544e050eda476) (ReplayFast.packedGroup 6 0x17c42f485f30b462ae4188830f25d2091c3278aaf16ee016c32683af19b20f543388caf07d6170c10e82e7194e0b947c6817d2419002e32c86af0cb2168c121850b01020ebc04386eb0132323497480670ce2470400582e31f1a45145bb87330b0e087a043c09b010e02042d186570a164a4c1ee868701b61934890918907224ba40338caf0d022ddc10e83ed038e101c6548339050a05ec35b409b82de02042d1809b010e027406c864d0cae142c1ee912107221a1c06d918925d2019c19c8caf0d022ddc14283ed1041036e093821c81b3195c28583dd01b6002c06c914482df34243b740db8c9a094c1e740d98c9a195c28583dd224217c42f485a90a96062204ec6eb01324ba4033876f0ce247040b8821d0016161c1fb917f16ed026e2d186570a164a4c04087e1077619341d780b1013e02cc0b7809b005e47246f28daf07ba470464680670e6a19c410e852300b247d4906409b8b46195c285929303ce020432c90390136027406d80d905b2001c72f926b031316b42c440db82de02cc04f80b10be217cc37582fd013219c403383231d2236bc8e083f507c21cbc93e8b7681b3142c04e80b3013e02c432b92930c9e036406d8daf25d2019c19c8caf1abe1dba06dc7e10c9e0afc0c840d98cae135a04ec2df0c9a0ebc0c4809905e63bd404e81a70c9a017c0038573235502760c48099072206a434092e900ce0ce49728caf050a1cc45ae409b8cb220b2040c60b055a023c0408fa1013629741e290c91bd202c411892628137498c04d86530102452c1568fa1019a01cc047860b10be40e41879299179a3f6c14b8e65243d026e040914b055a3e840668073004217ac6a99263013622d47718631061e00cc11281d11a8a017c8b0827f21d9026e931808122960ab47d080cd00e6023c81c830f25322f3404d8e650e09026e040914b055a3e84066807320720a44318808f2532498c010812f059219f2040c08f094e0ab42d1809b10561fb41f1830f010205ac42f9039026204cc79692628103168c04d882b061e129c1f180ed0101026e0d7809d0136189404d81af013a0364905409d894e027206cc09b03e6067c010808f094e0ab42d1860b01da05ac069813101b604cc06c82471ff230cc87480990a0a412c2fe81d90c6604720f9c09b123e07660d784a7013a023c15685a3021e05ac42f903903e604cc0988c330622391405a81d924c5247e04d891f035e129c04e808f055a482c076816b0266034c619811d0622120a48fc1af094e027404d862590be07ce04784a7055a142c81c92451865026e0d78021011e129c156860b005e0a441879299179a0ffc0f9904b013606bc33e41f38c9e3c340878b16813715cc722933110bd020681c885e804306b4156808f094e168c010827d1e7e19e40f94021811e217c04d914b055a3e840669039253207a40f3891f0a162f345f785030c16168c0108e5f22960ab47d080cd24c6265c31285fd052e4372010cbcd05e60ab47d0914b019a20ac1ff84a7011e050c1d792631c0a265c8968fb12666008416981012516398c4788e3d1c2e3b7403480810d4a2f8c1fe8ed302ea39a24cbc64f1cca434a48fc91f013701dc04d80a910f637fc5e683110861247e0d68e568f07037c20d432b86562f2239bc3950d31106e3028f8e86572acc19589971652095c5f3878286572fa4515832b1ec6326c5e98b7904460aa414e813517d50cae39b832b0cf62d9a045c5a50836022c988432b8656247c5b381b5107a49b239bca2b17a62de45f4812f1ec6326c1cb85fb233e2faa195cca514562d9c0da832b0e6e452a5b3cbe917a62de464d84ab110a323a195cc07186e104c5e98b790c9e28ac154867b094a4acc650832b16ce1e025f4c2b1194a4a842ca8be897d712ac6474be99652186c55986070f9d2f9e2ca8ca497a72acc3038b29194a16545e9481b8ea2206a5e9c61b05664a843e74783814e317a39bcca501be06d433d84a5011e1cdc6508ed1244218a42bd8cfd1dc11cde55984e103ca2acc39b8b290f06095c7df4b2d84fa495a582c3c306312ae630585150caa17f2544c50b0631282e2ca859d17a52546298920892672c144a840ad9f3e02b246dc455068e213c392875908ed1a1601b8f8d141601f22a7c54f14b114ee3018a88875324cc4d642cba43207aa141ca2703ca26b2003cb1705060074327802f00620ea416582211eaa349493b92010a5e0ce404c806721a6329c46d83ad191a4b941a3915719661b3473d80070edd0b2e1d48b77043a016c141864f006214ec04c8671057e474416583f700ce1dbc0e385871a12461229dc21d0c9a17c42f4801d005e00c41c8912111b61a042a592e5191a17041a386c50a7632ca1d4c283003a1934017803122fa45ec19c8099016202d412883912242236c86983a9043a1a049728c8d075a0ebc02e83fb22ae05ec86586cc85070b7c017803117ce0a0c8ef8201229e45ec29a80670a3208740588ca700da434c7c2817d07590a0e58b86590ca6193c017803116ee1a14692927724020ce403390d3165a0eb416c828502120a0c55c468596ee2c5c32685f10bd2193c0178031043a1a3c2a5832305e61a0404c82bf23a24874165818f00ce1a147304be78be217a43628be71eaa08742a1868e97cf45ec12885c10439102e31192968593088c112840b0592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c7c58173008239f41e7902b007a015c23080df1b0e40c40c892c9025a1a6c34e86c10e3608ac0248815111227241d780bf1f7a03dc035862104be40bc65e902d05c2018c22d830b0b36460a12fc71905c639cc208830b061219fc27084391006097c2ee422ba05640c4964869d235e372478741959cfa0f3c8158143045640c40ca8dad1e1d06560c8814302ae3ef40b88e7d007a0652115c04107ee3ef411583e10d361c64214843111de1004817902d075e4a121f0c3cf205639f401e83e100c908ae1e7902b1cfa00f40a1822a87ef0f3c8158e7d007a050c0ab822b9e1e08ac03e86a90d3e0f8496e422b80820ebc1da822b1b4e360c81743e1879e40ac020819120ae429481843dda06623c43139033079e40ac1f083dd1fb10f860818e7d1f160d8422b812c87bb0f3c8158041097a236c8168cbd205e0b8c1fa8e7d007a0d840328be30d36121438c8aab073240c41d78d58879f0f3c81683dd206611541f043dd879e40b41fb83fb078640bc17283d51e1e0f4c1e883af020e3e2c73e848307ba01446c48d8b08ba04b41ab90350c7619bc078814302b21a147de43fb82223f640838f8b1cfa0f3c1f3902c87ef39f40888fd9020e3e2c1e7902d08520f9e3de9030828f39f41ea8f0f078640bc1488357206a0fcc17281471aa20cc20a3ce7d006e0ebc0288721235e01f40a1814713923ef216fc3d507863c3c16f902e87c745dc42243dd863a0f740658f8b079e40b46c48d8b07c640cc2418e7d07ce3434280850504210f9e31a903506ae1a3c110903687c711641f0c12d06aa39f21eecd891b1613a4686862311e23e021e7d0e11a42133a1ddccbd205d0ce696483b105c64ac434e42fd80820b9e1ff842e85bf0d5414842c9956a3ef2148c6cf25b90a2e971902c849b093481341898b7e40da0a4c50b21c1031e0858f8a80ff05dc25f83ef212e1b9c0cd40418082031c7de81891e1e05247a3807f009e438203fc07f0082031c7de81891e1e05247a380cf1a65062603f80c71f7a01040a180b91fb205147a380cf1111031e03f8041028604e40639028808301040c48f0e84631b4c35a41899cfa06243e440c78ce6485481b4041808240c41f7807f031202e473e8fd900ae12fc11890f920520b4c95e86e1018e37c46f0889c8463010481880b91fb212fc73e818901463e2c8d186e50dc21a7c007922b099e40b42e1902b1b6614bc81b421f81aa04020f9c4c11b8601920bac3eb205d031e158817505a6224a03fc0412062028c6c48d8b00fe12ec81980c7205a07cc1bd9013067e396488841f3808240c40ecc5c92069031e0209031082a027c05080a3008240c425f8fd910ca3c3c73e803700ae12ec81983ef03121eb4354919711c2438467484b11d5e0cbc81585190a160e042bb407f80fe031c78741c782063e2a063ce7d018e010481883ef0312071c3a28419075e0ecc1db902f20560bb499e40c7818e40da0e3c1890d3e4b72063c0410b8640c203fc07f205a010481881c7018e07462e19036818f40bc05c8fd902ee39f40209031014602848fe80c6838f02e47ec817700ba010481883ef0312028c6c481c7083217242e183af206a40dc0f99027265e07648cb81d083e749e499e86ef0a5a2cca0ecc0a305c24a9c81541d1808240c42e190371cfa1ed428c9166838f02e40e841a9838e3c3a03fc041206201fc78780b91cfa07442e185c9035240dc81a902f1c023fbc81541d19cfa3f6402090310312000e02b87450e821a7c2cf800300c906a602090310b86172481b8ef7206901fe73e80370312010481888e125ba1a748d7807f0b860edc81b8e012055069e02b8e7c8313010481880a3068606248198359069a40ac6a1902c8313062405181a7220240aa0d3c041206206461ae8e7c831301047c340c98a1635b2020c0bb017a3c3c7ec8e7d00d200dc02b8041042601947fd834302ee2384064902d20ae069c28591af160a40bc1f98d468193062481b8e7d01763c3c02088e1006e01941a190128083062481b8e7d017a3f6405d8f0f0146028434d869d0d3e46bc0d4817700824b8c81583631a9e40d2020c3431cfa015c01b8069205a415c92c835702ea4cbc81a9029204e06447fd804101920ebc0a18147224e49047de41a981763c3c73e818923b6361c267840d0a9a3be20c4c0bd1fb205dc05d8f0f1cfa0ff40d49033031240ac02b884b0d3e086481a8383038e415c65e90cd205d071e96e8e7c835306248158e7d00ae02ec787803700d202f47ec836100ca1a6c1fe81770e59062673e805701763c3c01b8069017a3f64971902d07f60624819835500ca1a6c39681731f1602f404f879683134b8c81683fb1cfa015c05d8f0f00d20df40c48d47235e43840d3c03711c2064603f83af1511062605e8fd902e205cc7de817da3e63e2a0bdc3ed08321d148cb869f1d6d049e68f8d1d0cdd036e270808f07ce103448340d98c16412a04ec16b04360a2a04dc4ed22b615cc88a40998a86151c204920e810f188c321400b8be2168c00582910a1e0c4404383d5195e172436240878c9a17c42f486c523320e4489083c31bca1a046578407069e1504347821c8017195c326864f01020ebc0058aaf010e079c285823524ee37ac1c891210d02462464692e90d9a08741fd804302fa33a2043c00b01021f841dd86590bea) (ReplayFast.packedGroup 6 0x40cc1a683ed081a014400084b91cfa050420c8f0f075e4b7495c831f0d420e343ac850b1286057e22a8476800b01fc819834d07da0bb481781590e8a39f400084b90282001420c415980fe40cc1a6919708aa2112004ce7d00124b8c818400980123c3c1758147076640bc2028159206e16fc6b2903482b338040ec414780fe40cc1b392dd0d461d1c00084b907de1062004c07f2066010c02091f1102a3b241e683af206240bc1f58e7d06ce05043a287430d3e481c97e80651ff6002411a839b099e3804409414180863b248188041102a01fc819800109720d9c0a0407f8002051c03f815902be40ac02882eb1a264ae425185a11ed1057e0008e7d0972057c81884cb1fb205dc0b4902f033605dc02b8175a4861b820b4c14702b232f20afc159028e39f403e83eb077501fe73e929d000201040218815094647c42d28e7d1b12362c11a82390476409c19284cd206201fc7ec4147808200040218e7d0972362c8168159028e40c47c383ed00fa40ac0af83af02f6106428c87450d3e133c96e92fd1e1e3fec8f883db0946142c11c8f110af1057e03e902b0086000425c804121fe4ae478782ed25ba40bc35183b31de5051e0ac902d0002010c2658fd902be40ac083847f1f1611740a391f682bf39f4816834b007a019434d800f020e3e2a0acc47d000101f60218001097202fc9648b631bb5010e00084b90286010c787815f02ae3f647de817100fa40ac0ac9031032e05860ca86e482b301f481580431e1e057c7ec81571f7a05c40b08001028612e40208d891b1639f401e81970dca1a7c032834306c2415c8198401085a0f64192407d80863c3c0af8fd902ae3ef40b88143000201f49718e7d0972065c373929d1a2e08d48139259212d01f60218f0f02be3f640ab8fbd02e201ac0a18001097240c403e902d00ba0fb46a0407d9cfa010c787815f1fb2055c7de8171000212e40a181970dca1a7c0b084a50082362c03e92fd1ff6341c78884cf06ea34620a0c3af079a05d420c407da062018e1b490351a424a72021c001094a050c25c8079008640ac73e80631fb201f407b834324da3e1c32e82eb19e64ae207bd2dd0d421b9c3f4407d80fa3ef40ac80631fb239f4021902b000236246c580f720660df419283d30632141c286821081ef050c971902d06aa4b7435086e70fe901f60318fd91cfa00dc021902b00f2000425281430972048c74181690dca1b8c330869f232646bc96e807d06860ebc26a92b9020e0bac7c5902d018a07e2031c0432056050c00081511f7a071c0bc8063099640cc99c86c322e24be4242848b21d240ba031ce7d00ae01a48188063206a050407b83ed07d640b48178375197905068188e7d0d4a1a6c91492dd205e0d0c65e8f8681ef05e4396406382f200dc1b48dab25ba0ebc1d9869b205e050497c848526360622021c00100c640cc07b8f8b00860bfc0a184b9008239f46d6903109963f648d186e50dc61a7c8d792dd1aee01f482b9035075e07ce20091d681ef097c031c0631f1603dc73e8fbd000212e41b092dd0d421b9c74181031fb103de0be806388ae010c0a180630e4a1aac427807d205a0ebc1da902f21de121407b8fbd02f234ba07bc14302a23f647e48e7c80c7050c00084b90d8e1b9c55a91a31f7a05447ec400180c60d0c00080f7205607cc115814305be0ebc1e48f0f008636ac73e42df80020bf40f942c99f262152115c1f30002010411583c9102908ae73e8063000207cc1ff83431e1e010421783af23b507ce0f9822b04bf041c819422b84be08ac78742918196222212fc0f700c639f4815902f06860ed48ed422b81ee40ac73e822b0286057c7e48fd8845701246b181f3a05e03dc815800100c60d0c7c584cf07060de4819902d1cfa116401e81919bda211207cc45d205903de000806306860df41b890331cfa40b407b8f8b08b203e48178291108a3c3c3928ec90d8e055c16440f99cfa40b48198f8b08b20b7c17e40f78002010407b83c305cd03de817806300020dc48168e7d06fa40cc1a180f71d923c3c22a829081ef018c00081031fb20dc4816902f06fa40cc1a1814308aa0f8c3fa400587663c3a000c191205603dc819903100c607cc0a18e7d00023f640028455205a0dd426740018002071a002c4bb06861fd437286e70eae46cc23b902d0ace0c2a000c1f3028640c41f780f7206612ec0c8902b00c60d0c0c084571cfa0004360825f01f23f6400286b083e740c41f780f7206612ec0c8902b00c607cc7ec81031f16097c73e800188ae0d0c000822b205a0c2e1ba903484bf115c0c086c10ed24ce425b8fbd090a39aa115c4bb045500060c08001001e1f0a115c7550ace11da0f9c17720620fbc07b90330976064481580630686010473e800308320ebc87f8f0f006e07ca0c8c0f7206640c425d83ef03223f6473e92c91f921a8c0a18747017e376a0c8d03107de03dc81984bb02063e2c22b819103023ef47358485096e1dac0cacecd1cf9064607b90332062040c7c593390d8e1a849648e7c81ef40c40318111020e3f6473e8f8b01ee40b41b9902b25921a8c3a386a10dce12fc1f791a31bb6050c05f40f782223f640838f8b07ce39f205fc041075e0edc40a8f0e80c70f7403181111fb1018e0ca83dd079e33bc0838f8b00c635a4816905708ba04b2031c3dd032a)) (q (ReplayFast.packedGroup 6 0x5dc001902f26461a7c0328e7c80af000c0208d891b1635a417a801d005e100402b923707ae1784330815d027e3d44048405787b23b9c8f3400f801e000c817804920560b8c0008f471f7a122c42186d70b063e34180807e801f00047a3804920560114001902f001e3ef406181450916018c075400f80ba003c7c5803f098a12e40008f47009240ac0228003205e0fd40bb806f1cfa015c6a0919b02861a7c72d80650926415c2208d68801f00fc02e84c5099212e40008f47009240ac0228003205e0fd40bb806f008236240609159001e46440a18f0f08ba40b46b4802f003a0bd409f809325ae024202ec003205e012481582e300023d1c02283f502ee01bc020842908620ebc200902d00ba466c38e9057061100fe81980492056000c81780011e8e01f47de91f3007d02fe2008d6080fb030c0a2848b1a72018e1d28842809301247c5806300023d1c0608003205e0fd40bb806f2321018e22e828a8093018c1a18049000640bc1fa817700de362473e805700fa3ef405f9035019640cc97180c7205a12141728e5b0316350499184b90952465c19885190af618ec53784288197015c001902f07ea05dc03784bd1a81031e971902d000640bc0318e7d00ae0d0c02483f502ee01bc6a08d470972481c81d83af085102fe1ab828a80fb39f40008f4700ae000c81783f502ee01bc24582311085018e73e8003205e00047a3805700720194793869a809300047a3814302963b24787403f8002064c08d400f876a21da004c5612595000e0008f4700c601f47ec80031e1e052c01f8e8500063c3c03e8fd900023d1c0a5803f001e40ac022806300920ebc73e90571b55000e00483c9206201f47ec84bf07de0ebc05f8419000639f203fc8811cf9002603e8fd900fe40c4007902b00023d1c1f78177097e031c0cb81451f7a39f41ae92c90d360024065902c801340c400780092055031e0078161205502fe007902b06860d1465e902c80ff01f47ec80631d0a012203ec063008202fc787807d07fe0f2403f40bf80d2018c0008f4702163e2c060818100fa02fc816925919d502fe742806280fb018c0858f8b00023d1c060800f205640c403e902d197a0dec267407d868a0fb40fc845d0d961c9c6ce400f80c600047a3807d1e1e03dc81680bf007e052c7ec8e7d1f0e3b7c34d810b001e3e2a05fc06301ee0ffc1be80d080fb01f403191dd07020df48189035080e062203ec3cd254d018e1c89033205e00047a38e7d0072018c818836709760fbc032869b0d461c7c3a38419075e02fc03e902b109e3dbc81640bf8e3e40bc2028407205a40dc22a85af26a101f68198063206212ec73e836707de00047a3803900ca1a8c3a38419075e1a6c360885b1f161a843ac80570daa12146828fbd01a6010c18c9115197a23cc81680a502bd010e73e903320620d9c0008f470072019434d87690e3e12ec1f78043205a0e3422a854d06520cbc25b82e9030638c2031d0331cfa01041ff8063085e0ebc1e483c31e1e40ac1b091da80c739f4020806303f6133a031c4b9206600047a3803920560d8422480650d361a8438f8759109e11e481682f31df6159c81a403f80023d1c01f80c11f16030c03e403fa062018c819803f017e1f2473e40bf869a0924816403f80c640cc81880011e8e00fc81783b31cfa0d9c6d54063820640c40008f47007e39f405f902f076636ac0318f86817f39f40819031000201e407b902d1f0e4cdc34d86c1017e3f640fc80c6817f02fc8184103a06240ac6d68e7c81ef0dcc65e40d18786012467b8fd8817f00047a3814b097e03da03fc4cb085d012673e8049205a00047a3807f0d361a8437380bf0286052c7878ec920ae032e007817c817f0ffc020842f09721fa203fc0011e8e00e41ff804100ca0d0c216404980023d1c7de80c3028a05c473e803900fe1b94371869f22e20194095804920ad01fe8168e7d00023d1c01c8fbd02e205141ff8041032e12e4215834306fa0194440902b0d3612a438f92591b39012624290e880870dd40ec4009a5920014351902f0e8e376c1d78f6e800b4b245b18fee8003010c002902b00923e2c0658001206202fc73e8147023d000600080491f16032c002902b00fe40cc73e836102810006004902d0802000488b804319dd000602080430002108440a8f0f0d421b9c0248f8b0972040c7ec8e8300fb47cc7de4049801240b46c48d8b009200bc06780d100fa40c4267840106f2337a03ece7d009200248168005205636246c5807d07e214dc81b4049800a40ac03f903300920d8473e404980923ef403f903326721b1c3508e7d0283010c96e811f91123c3a024c059000a40ac03f903308ae060408f8e7d009240c41f7807c8093010c6e68e6b1cfa0a042428009205a0104200801501e2000425c8049009e3c3c7fd806925ba1a6c3b686ed07fa07041269036823f01fc079811e8013010c0048f0f02820a447c541418282000403f9033000a40ac1a3832308b204b421083868283010402188151e1e002603f9033000a40ac1a38e7d25ba1a6c38f884e800b0024816807f206639f41aa807f000a40c473e80431d923c3c004902d00a240cc96e869b0d8203c406580cd1f163ef422c8ab4800b0024816807f2066010c020834d000a1d1434f8159205e06a41e68814800b0024816800500fe) (ReplayFast.packedGroup 6 0x7dc2ab8201045506a60558aa703f229e40268573035229a43c383010e9644a454941f9809a181452b80ab154e28ec4d391d5153a10e40fc854d0ada06a4554878709c616ac30f81f704ba1e3c3d380091dca095410d90a9056238c20fcc9a701562a9c2d18a3b22b607e46678aa9040216ac0fb8557045507e64d380ab154e456c52b8a3b062229a42b481f9155208042d5823383ee08ae110905483f319e413e89e6835302ac5538a3b0ada06a2055ca3b0aba2ab42b08a93015629e452b89a723aa113a055c04d09c2295c49b80ab0ef211843b884270351076685987aa83a30c3440e41c7840e030a0e0c51b1f660ec478f41a9a44e2aa2010c67924a500260048a47166e06a45b6802116e615cc69b41a98aba071c5b941598042291a004c04d03522d140ac800916e62d042b28a4705a22554736859d169a02044e5400982b201345a28b37148e00245af80df08ca10dc65a4159968a15a40ac81dd035207045b784e913963a8404080a516e507060ac804d0c0a06a45a289cb01022d34209859d14810566523804d168a05642328b5e82b301344aa80e703ba07640ee895503822dcc0d4804d01ce07e411592af02b207443208b6f03522d145af83270b1a3db20e8cb6f168a2d7c1938f59202638920acc1a9255e2dbc5a28159046607447ac4233968a19040e88f6c84633d6c3208f72845706a42d189ca83f307744aa81c116e606a40fc84e90ada4bc428985a123ed07e6026895501ce2dbc5b893171581076602681a9168a076417f83010a2e2d320ecc04d148a3ee20e0c04d1682159c1688a4683532db40d4855d16e506a659b8609038206a413e85ed0bde17ac8788cc883a30c9c5af402180be189c0e88b6f15824c143d8874b0dea272c0ec8739168a01345a086b912aa06b40108b4d0b3a104c1808453091e0f0406f8fcc83b3168c40e804d16be2d4487941d196e62c7456041c7838e2dbc5238a4501f5071e3118b37038347e40d4cb5f009a10dc52384611582002406f9040801309f40d481c116be12045a2804d148e071c5b78ac1151a07dc00441c196be06a42408b4504fa013452381c1038f19e44f3880b16da15342cd8e02838306a45238ac1009a09f45b781f70012493c16981ad1a96039c4aa41a984fa109c5608b6f03ee291c000924f151a0b4c0d689551a96069e073804c832f33c46f1834b1ba906563c08278810f15b4043419189464b5a0c5cb5310de4baa0c4c5cb1f661e742e791ee830b0c5c9134029a516450411f40178052005c79d81ea82fb24f4137417b81ce106a0bbc301025905c65a18bf482d348b428841619a3604b20afc46520ed05764998a4282b336d487582f70a29052e2758514828f403c1098ea8828308cc8f0413f85764a9209dc20d1d3504ae0d190a8811b0a941239295011a0894019408b8446022a06dc5ad094e169406d411f8c0a046e71987ce820718143038a3481f3124466040f78c1646d2075c5a10c9a182c0408025225a017a069c5950b5a3c72068c1f70001031e0638f150b36164c51e8aff161637442338d9512963d3c06f82ad011e29fc8a581af1635031e02f86151e2a166c15480d1018e129c04781ad02da18b406f87b11ade1d2c93a40c78b36031c068c871251a27d2063c0c72511032e0738988818f16542cd9356813b129c156808f013a1e7a061c61126d6149205fc4a31e2102461068ea880c72414754404d95fa2a1c12b804d18a2018c07d8c4e80c7018c57e404d809a314a03ecccf255e215c0299202809b01f45ec856917360134543862315fa28e4627856d0afe013203fc37310ad01f65cd8b2d0099018e50085a3009a314c2ca8a870c0e1ddc3d48787225e489c7ee8c5103ba4aba02bc125238501360268c551e6e2bf2026c59518a501262b38d1a80870dd489f4041809a344a01fc595144100e62be800f99e200161098d7e80073d041098e2280030104815803f000a0dc48188003205e00041d98f0f009a0ebc0078fd9059e3ef4004848b0085000673e8005068600047a38039007e01048158371206201943518747000640bc1f58009206612ec20c4041801240cc002834300023d1c73e8039007e000c8178449067240c41bc84ce801300141a18e7d007e000c817837706f60dcc818903520560ec41718008800b018c002903100ae01248158e7d001e3f64020836123fe40ca031c0011e8e39f48b68003205e0fd4031803f00ae445c017804920560b8c0078fd90d361c641cc8f8d090a3ef40c2813b035e2f8a031c005206200fc02080be800b000c8178049205639f496480050d361c64255841080af01248158e7d007e000c817840120620d749648005025a1a6c2548eb4809300fc175928f007e4b8c0e89030807f003c7ec803f205a39f40248355021640ca024c0011e8e0124001902f00ae40b202ec6a322d9015e01c8190809340b40248455206501260078fd9021600fa022c29523a100fe01f80011e8e3e2c0608003205e40b41f9806f0302464201fc0f91f15003e0d3800f206212fc001902f02ee01bc2cf86e10335003e0bb8003205e00047a380492056011401f800f06860ddc73e902d00ca1a7c991400f809240ac001902f00023d1c0078f0f076a117c35281a71e4d003e024800f205a415c02e400f801e015c01f405d80023d1c024902b008a))) (q (q (ReplayFast.packedGroup 6 0x43d41d2857300fe16bc11c864700c22bec279812507662bb4209830120e241ac8b392f6876726e43fd91d5161212ac58343a584720ecc1d282a9137d0e9611c867900fe0ec41d986070c8e26fc1cd83a4876708e4303807f0042166c1d282a913361f8a1d8cb0b03ca26e41548d02874b01fc2d786790c8e183408d439b8b36167457987fb095e2c6a18bc07f0b5e19e4323860d0236164c8c38e0b094626f216ac6790c8e008411c807f095e0c5c1cd83270b5e181c87a854d0c1a17ac1548ee303ba0e9416a811b0b2a2c0a1d2c74f0ea61e2c37e926f07950e6e58d8aff142a2bcc3fd89be862f0d0c1d242d780c20b5a11cc07f004219e487a8061047215cc16bc25703ee00040b282a9262e03ec51242d588ca44e211cc6790c8e17ac87a806100fe07dc2bb8001151a1f34778851480ff19e487a806104720b5c03f857305aa2fe46378e77067a42b419f9239005e384405983170202115c7ce42d585aa19e487a807f0ae6299216ac67921ea01842a686470c1a105c2578b0d05aa092463d42d585620acc5b082a305a901fe03f80210cf243d42a6806107362c8c0f2859b1c7d0e6e1cd84f700fd0e6e03f8239004201846ae8c5685af0b5c11c8061143e0b5c03084af141d0b5e154823900c20e6c1d882d707664a0216bc67919de06b416b43b187360ec46558120876308e403083b2873719e487a8061047215cc1cd83b10767475470c43b1a24e04821cdce190cf218a48ea91f6847301fc01080610cf243d432386090736164c2ce859b076208e46178af5183227dc2b982a917a23d9c23282e918450ec660687fb14050e6e117807f004219e487a8061073615cc1d883b3161a49744be43b3886e27ec4a6915315cd08e60dc84a304710ec64fd8b00873701fc010867921ea15341cd81e51c7d0e6e03f802100c227ec591407f80c22a5c1cc867900c206e403f437b837219e426a866d05ad01fe25984d5093a2a82010c0df00420dec1cd402187620e6c03f8061004212bc0d343b181be4a1a0d3c1a713150e6e03f80611882018403f8a9701ce00844be437d8552059203fc39b00fe19e432385ef06fa43d4030814301a2453c65c8a8d02ca42a415483b10b62419415989c68763259413c439b80fe19e4030839b076205941548928876303441be439b86fa19e403082ab031703440b2ca8d05a901fe0b2837d00c206e411c8eed03ee01fa0b2c37d0cf205941cd81f721ea15342d783b10ae62a5426f859b1c6200040c5914f0892443a1d8c67900fa43d432385eb0bde17b403086090d2e2ffc87892cf13464754214809b040241321cdc0e702ca0e6c09683b108de00844bc43b186fa19e487a81f70002453c6de43a580c219e47c190f48737039c0b2837d0cf243d42a686470c1a0e6c1d28447075716bc2cd818a874b095c798439b8cf243d42b9802112f505960b28399895e01f20b2c37d0cf243d407380210a9a19e425781f702ca24bc1588d2286fb0df4010839901ce25141cd84af12910e6e010837d0732039c4a281b90472127425989468733037c57d928706e50df606f8a3706f712bc943807c80430aac01081ad23d90dce257804c86e328f4073894a8673001c8e440498092250c0ee86130ace18043bb87b10c5606a496a404986720dc4233846d00922f7c9468ba080930dc42ca804886e3159c1b88c430b2a488c57d4371867211cc096928d00bd0ce67218567269a3bba198c213200d0cbe9838ea2865307dc578432589ee09e218bc5ad19310c4629a87cc8617188c8a643098c024d7217ec1e504de13e440d86fa85ef0acc24342f38b763b4c09642ed894a4882174d30f24c1097e301825e84bb179412e412b8a3a04aa173c05b07f10b8e3e692c285bf15547d742cfa2e60db2067c0cf0e2d0aee2748ea0856f193c41342918c1e1872145c2f3080a458c3e840978aae025a12fc5970eb509762f98e58849b16641dc42498b2a1e620f8c05303e108e633b847f09a908d623f822e804309f4010422b8c9a001c1d541f98b3a06a63008bd68017194c0054125815604942a681f915ba08ac57586910f6606a2115c59d0a9a181c2b68ae704562b8c20a8a40845708ac4a0859d0c0e129433b856d15ce1534520840d136648843ee8fea845716742a6886710c6181c78187770f522bac3e9912f0ada2b9c5208d31081e060c35a871315be4aec15b41f9815607e44d98ac90cf202ac2d082a9001602fc5328ae283f308d44a0854d15d61a443d886f50e9607e40ee92ed05fe3dfc56f41f9928207e4137412584562b7c0928235810226ca092c941024a039c99f841b03ba0bfc28b422b95ba16747818aeb0456155c57386230afe2b22115c2350456242211acadd15c610a420a9081045709f456441f981ce2b7a0d4c607237d04962ca8ae881572b943ed8c03170629ac12b8bdb03f206a45a380ab12d61a0c053870b13d62f3c09291d517e102ae05587db107e300a0d4cbdb0fb6300c5358257035107e65ed87db180629ac12b82b3168e06a60d480a712d6299441f8bf683532e0c151864f0fb6300c4f58bcf0352475486a8bf68353164c05f8bce815729945fb407f951a000203ec27900fa2ab49948a3a80fb269c0558aa70b46295c33c81f9035208ac3118ccf00fa01fc321422b955216ac0d480ab154e269c0fc809b1476) (ReplayFast.packedGroup 6 0x6e426b4487965631fc74690468857140c224403f807e11c4269440fa512165449842918ace3c5455e425b88061a9a0fcca7b1ec245a459241c7a5123d848d041819fba335455d4125830210aa00ac2a51e36457c00a843e81f704945194069975601a407d83e1081d03ee07d8a0f18de01a40e391d50956319a0e3cc4118f630642cc92050d263ea207dc2b700d30cac034855d18e901a61958a97141e01a4637856708b602940ee81f9183101a654b832b188211c407d8c7511d2283c148862d1f4e1edc3dc897d0d261dd40408c190ace01a207dc55d065502fe2438b7d038e2e7c07d8ba30c1202fc5ce84df091a19dc24885af04b62e2c25192d713a902fe0e38b9f159a07dc05f8b8b038e2e7c2438b7d124a1e743c48acd0c3e16bc2aa8eeb172d02fe4ea85a101f62e8c56681c7173e121c5be800b09220a9405f8ba1030a0132248c1c7173e2b340e28b3081f72b345288257090e071c5cf862701f5071e0e3805f1745071e0e3848d091f15b43118828890f017c5d18b97090e19dc1b9448780be2e8c0e38573159a2e5c243848d22aa11ec4758b9f0bd6155c9ac8b8b0b3a12cc5cc849d09a210340c4448d86e62e5a243c5ad1741071e5ce84f714a103ee07d8b9d16fa156c28c8ba30af61f7c3d886f504d2077498084dd174216ac0e344838aa21a3223cc2b1051111b688385db230511ae98c8a3087bb0f7498f44678b2a259222fc2d1187a310a1e6c6f52396037c253870905564c7492a81b5079a4aa4144445b8946002c07b42cb836a0aac89681671bd20b2a227c82300991126305846a84eb11d4026406980d209d2223c0690ed9004e0348012885701a48c8442780d2466a20cd06b0a164022208c07d1ae200220a7c59d0c0e10540a743178f9a0c5a207c5690259101e12782d2880b16b43e742cd8b46002c1664303901e09e216fcfd7060629ca0c2c18505bd0fee4f3865d255d0fe677f824687ef1ae40738e4c87e731244c180e7226d0fc664289851f4e312a1f5c9bb125a224407389fe87cf322c2b08b19147232421f1c3b111c90f86240802087bf0a9c6aa43dd841a086482843db81620402125c561015501d61258075115a427a1ebc49f0d650f3e64981f7163509c66d480a4836716b44cc414fa20608547d940eb8cf606cc138409d811e4952037c0df013901b6302865080d726843c3878b0f1e1f5c909406980da01a41e7888e80d31ec4075806d0aba245403787b101d609e43d883db0db201ac034859d07ae053c3ff43db8f664c9c03643d781022322075c595135601b2037c06b00da15743d887070e121b640378069104a20241eb80a5100a205c39d9165091a20343f580eb103d0f5e3d886f503ba3f74402414d8c061b42036c14d00de01b445285950b1e1e34190883a879f01b42e685d10c3621cc2d6875e82ef021c4ee414d829a05dc15bc47f004105de0bb83d7100105de4908177056201bc03688790c36355a0bbcf63029b01ac0378069056e0f3c0a6890111ba12343b087670e9a1b7c42c9165100220c40bb80df11da23d20bbc2b7079e05340d6806f00d6240446e848d0ec61cf4034914b22ea232a0a6c14d095e238a0a6c021029a120423086790c1201ac037806907b61d9c36f871107be1cec1ee84b311a2386c8b2817721c61fda1efc4a9108d0f76254888287b701ac037848d095223421e7c2b711f612cc47342b780d601a41ed86090cf200841e783dd00fa120447388b3009a053415b86bb093e1fe44629165226a2a421eec3cf0cf218241ee814d0d7612bc3fb43dd829a0adc24f83df07ba12bc46843dd80421184035806901ce459436d874d08a623b4240817782ee23021e7c6790c120f3c1ee887f106a01ac03488b9029a1aec3f743dd8b3a20348ea887c879f19e430483dd029a1aec1e783df00f90f3e03580690e761c34387873d0dba45943fc91bd079d0f76037806d07ba0f7c39d870d0f1a163c46c43dd80de01b403e83dd12190f7e257884687b701bc036885912420f6c44683dd8e76484438643db92420f5c40082ab1222009443c861b026a01ac037806900da16b41ed8d5711960ac40478563053a381478343db80de01a40369175233a163a1ebc85911ba01ac03488b90b2a24821e7c7f323aa1faa1e5c64f26410f2630d82488787023c7a5882a8783479412343bb84de4a221dcc033119e4c4a1dac20920290ece8838259139d0ec67978024874b014c1c3439b916e4a7c040929a804309f4010437d83924d021bdc45d1f49068e0d1829a86bf080c05a8868862f4a2c11f42f7997a35a41ef42d7814247a216ac1e50aa223fa11cccb903a62a349a741c58566227a0afc5090aed047e2d682f680ff079450640618b8e44fc1af4021804201840af8a3680c319e4010807f00c2047c0afc021095e0dec03e411f81a20df44d1402184720bfc03f80210cf2018487a82d506f6047c2798573024a44fc16b819302be2c2457d841708de07120afc32702be0dca08fc23906f60b5417f807f0cf20ec433c864700fe16bc3068e35137e0dcc154839b023d0b5603f85af047219e487a82d50a1607dc000914f028d0b5e8f682d285ab01fc010867905ad08e611c860700fe008433c86470bd6018487a83a509e615cc09283b305aa0c9c25783170cd60aac28a87a1227a0cf47ac43b38cf2)) (q (ReplayFast.packedGroup 6 0x199c3048663007607b4121804719ce331c6688ccb00b6083c678857d00ba039417f8ce706460fb46958387232e043408a932f196e05cc65f405d868633c4305836d19ae4cac1c08875111633746768ce1075e0b94970832d232e32dc3a281091b4232fa023c6630cce182c0f690b50036090c1b687d90c1208641068d9b1b3e15f41a18d9f0a32011c6c792c90d361c7c6958d930a5e170c6d140478c16348443a888b1b26365c047915d01e21c9c02e8d14807b00f40e590f700a6478c002800f008e08346cd8d011b1e0edc1ae91da808f003c01e91e3039643dc0298035007200143048ce7198e32b466b820f008d039666e85c30a5e33d2023c5c31b920edc6788cf5149214bc66e403d800a00ee01d856f198500ee10988a68073001430586090aea4bfc0d28cf0800b182c30480390aea4bfc65c8cf1000a182c333866303920f5a01cc03b0072003c29a853d1bde170c6fd403b8072003c01d8cf119ce14c42e18cf4807700e4007803b1bbe378c29885c31bcd00ee01c800f007a14c421180ab071200ec002403d8a32003c305803d008e170c6ec8d2b0e4246bc6e482131a160df46c040479be637d46e9403d807600f41098d7a807b170c1098d808073086401c403b80a622a201cc00f0b92339a007c0390432003a01cc00f01ca0854661400f807200ec1c1800e8077039401d80471af900ee0728039007a046c002837f00760d0c3e1837f0e3e084c6ba884f1ae5046e01e803901ca0de4002403d81ca330c453803901ca330c30586670c12198c08d8421251608fc01e411b81ca330c1258cec8073039430586090071011e1098cec807700ec66b80471985003e00780e5877a182c3338663084a03941078219198d03960cb86650c16199c32d866302360de467880e504fe049a072c197023608a41bc83771bee03949968cf105c205540b084571a7d058608491f302c2359a170c0c107be34fa08dc2e10236069430586670cc610960e4928b07af42d40f6427fa61606961068d9e8237065c3058609070615d41eb860b03da08a43338663084a046c0e4928b2169046e07981190bc6177c2f386670c12198c2f2854b04fe49cc0d28a2f048623bc08d44258c161f640f686650bc6177c333865b0cc64c2c87e8717021e152c1e081cb24c6100c05d891d085d0f5e305822907ae4c2c082820d1a510f5e304860b045207b4333865b0cc60f5c687827f02120b6410680291a290f5e114819707060f7c69e83d71a690f7e30587d90212199c32d860904fe063c16c42e1832e0d0c114860b0c12337466b8cf105c20e0c2ba8ced0a320cb465b810519620f5e22a80e4865b182c3ec81ed0cce198c22c80e5065a32c439290fd0e2e1b1c1e08ab502ae32ea0cbc0ab266a065c305840106da445a114c2291b6e0ef6029860b0cce198c0f6836d21ee0c7c1ea83c08453182c3048cd1043236fc2be857506f214646dc8229041a0002114c9511bea370201ecd27050500ee01e803b1ae5065e0cb82290d7e3372114c34906ae335a08dc22902350c962578c968593440c004425f80be4582125c60b0c120b2443681e513ea31e20ecc4af187d05860a28d5a825b11f426a411b8c16182489540fb8b5a327a055c16102360adc09680fb015607647ee8ac883b344bc096860704be1ea2055c24b02c207740f292af015503ee07d8b84825b293407d8a6d02c2188c898811b82c2046c0ec827d258e02ac27b83990259097e2ca8b8683b329945c0411b81f629945fc40fb8236454407d411b82360ef412f82a90496076405540fb823613cc9ae8787244e03ea08dc25f077a0aa40b086790c2e146413c86070d1e0c94505827d02350c960b0832501560ef412f82a90cf21824005845b07ae2fec2558bf2877b29341de83df0f0e489c5c343df8c0e4d745c341d98b2a180c0ec43bd95d2120c07d418b8a32062a190c64f07be009212fc9d102c2008423f812d095e27a2125c25f0496293212fc24b09ee02ac335865d0caa19a495989d0838313840e0424b8496168c12f80aa8497092c4f7425f89ee09e4125c25f0642155c4f685a304950c8612f81610a9a33fa12fc25f015619ac32e86550cd24acc4cf825f01561684335865d0caa19a4959832110ba2792190c25f01f6186c335865d02c209f471b425f8b26097c5198e2d0efe0c8212fc25f0b4a28e44cf425f82c20084230825f0bb6095c53083bd14c5097e30d86691472097c2d682df0849097e5308391072a299c249843505be097a0b8d233201d05860b88f0302e213e42ae81610156282c22d805e89f305c427c81618ace48d40b044f989f202ac0b8850917f62ba42b39223141602044b684c917bd14262b385951a9a185407d44f98aba05c2276c5ad09d905c60b88b8889db1e443ea8fe51ef905c66048a710c0e165432886fd15d629c40b8896f0d722f820b8c17114ca2ff20b8ca7102e22d2433d8c0913e213b4314845b17aa3d8c158869889db096405585b514110bb630d82b306263ca20b8caeb02e2186c158864f0cf629c44f882ed015616d40f291ad181105c677481b50cf6129426a81db02e113ae49f80e714611336923898c8993159c2388fa7254513165aa893c818f1804063877684eb11cc13a44bf8b2a273225bc0c70f7d03d69448cd501e912c699f894489233d848c38e6c891b) (q (ReplayFast.packedGroup 6 0x168c07b80810c520b940758f630106022400391b7063610b470692e485db11f411741db88ca02aa02acc791b220c9445b8bc50cf601544c9864d0372289c0fc81db08fa41f20edcc5b01fa05ec5584055978a44cc1768055045e076c6c842ed96ea328c15581b5156212941768b2681a7159c2578049182e105406941f98b4a128c0fc4387a0d2122c7e143839c96122c75d42cb95460e1c05541878cd2061a036ca5300da13dc5d4406d975a1654529860707062e3405f82cb174e1054036927b0dfa2b3c10a8fdc85970b2c1c18b8d017e294c3038bad0b2a225c902878d0d260e4c24780688707294c1cf838312b50e7e04089d687274d743e985ad0b2a3f3c9328557247e0e4c10b8183088d0e0e05f80e7070501be66a91cb03ba01ba165c2cb1e062eba1c1c2cb13f62b3a165c5951759001600282ca8703001491e428b800a0a2a1bfc0051d150de60028f6685e300141784377800a4b021b8c00522210d66002918c865b00148964323800a29ba189c00525ad0c16002904285cb00147ea42e1800a3612168c0050a710b360028d6a858b00148824287800a387213fc005078909d60028dc484970014686423b800a1d22114c00521c508260028f5083f3001488d41d5800a0752006c0050019079e0028dc683a3001411d41c5800a19ba0d2c0050bf9065e7b4840125590616481841082c3015c0528161094e02042b380ab030a009413a862f0f62017c15592cd251212fc0d68313056646820c8c4d30eed0616002805f014a168489681b50be617a42f885f51572383c3ee416180ae02942d085670c4e02ac79a82ff02c24d8c05580570ace189c05285a11e6a0bfc0b0805f0c0206142ca85ad089e116c4db418580ae02ac31380a50b423cd417f932902c3017c052856704f2183c0b08975140a116c13a804d095e117a0b0c5670c1e18ac3d786ff0f6e1cac3d8874b00be029423982d1129e095c498845b131a4afc2258453082e4d0c21e843b01d20dbc0ef82090025036e5818c5d1c3e2122063c49f0109015e02f855d10e2015c05584b70aca4b3202bc1610aba02ac02b80c7128607740c284751636036c2ff4185928607742ae860123021ec40fc8776818f015c05582752302031c3d8405780ae02742b381b50cf60aa40b086910f621bd40c881970582037c2ae81851649065e00284a50c9e02740da867b0552431411d89428323015c04e84a5036a19ec0c880df18e63d8c8db842d09ad064602b85670d221ec437a809d02c215747448ac3030b0b14789409d800a12940da867b0552169404e83c5011e3e8c7b38f491bd207bc1234057800a159c33d82a902c215740c281910b4a030c7b3808526ca1a4444887b10dea1c2402b84c4832315742b3894303ba17fc5929169035106162b3855d1296264412b86910f62304c00287090c1e19ec15486010b4a030c7b38957010a497c15982870b0a12220b0c0ab0aba15ac4d482a91e1201f433d81b9058209e206dc565015502160b080db010a061441f8bb0830b2e940b0c0db010a19e41558fba82b32a6405540e58aaa02aa06dc0e501b615740b080db0ace1a443d981590c0228643d4415981b6021404080a503ba159c0c289b502b1061606d85670d221ebc86787b70d26183c042827914ee3ea43fe8be500f9056606d85670b4602140ac8005055619ec0da912d05822da20acc0db0ace1a443d790cf0f6e1a4c0428081014a07a40f385a30c1e056460f8b4b118630942ac85950ffa14cc61182b103220e7a0acc0db0ace1a443d790cf0f6e1a4c0428081014a07a40f385a30c1e061447e8c8502b215643fe935f19060ac4055819183a223920c2c0db0ace1a443db86931f5231a20b0c0db010a0aac0b0867b036a159c1608c8882c3285c64080db0c1e223c2b387b70f5e1a4c86780db0c1e021464485951f521ff42998c2102ab0ac4206936881b72a941f380051436021406d85a30c9e2ee489691a481b7036c613859d000a2dac6488aa51672286c2d18085055a036c61387c10f52440c8dc912f03ba2ee42d6814f190e129488d81b508f20b3206dc08501b6322c0408a1a81b715840428a1b01b63242092c4130155043627d80aa810b02145688a5504ae257408680a7017d0436086808513b10436092810d02c219dc0aa4161800a04340b085931ea216542ce92c482c30494086808517722cd423f8ad10b362ecc04381c5176905562ca8c90824f0c140554125810a017a08dc59508d904360868085176104360428ba481cb017c5dc40c3800a0642060c1e51129021606080850186322c27b8aa4818702140608a1b010a030455289870186021406080e5184e167455289fb1631039604280c1154a261c061845b190e2c64626904718d5030e0738c4c81830304061860f021a24e454280e508b6132403e410d8c1e0434072c56701c9043606180c108b6159c3078d4d0b2a0fc2072c94303ba35342ce8a770bfe2bba061c56707d62692060c55d162a159c54f825707e50216010847f010a030463283e10156021413e92c7095e2c1c034818518d103060428c3b07c202ac010846109e902161f080ab00fa2604589804d07ee318a02ec38d071e214c199831e80b7176413b404789ca030a01ec0db010900ee1ac80aa80730304092400f86e22bfa002c03d00721464002800f0c16) (ReplayFast.packedGroup 6 0x11bc05543eb890a111209ec4850279021624a808487cf125c04243df893202121ebc49b010904de09b808487470e8c04243a18742021209ac13501090de6221808486b31284042430f893a0212045c64d010901ce039808a83470a8c0d141a1834204fa0cec2a703390b96152843e850b180c3be42358bea0d620aacf3902aa01540118f3d251208d41728919038108d679c815500aa008c9448f3d0f5624642d2851b072245ac93d9113096905560aa82a50b460c3c1eb82350966021211ac37904e105560aa864d07ae127407b827082ab085c6a483df05ca021411a9289240a1f1c3c687652512008c79c873702aa0a1486f43df87ae116c13843d780fa12bc18743cd9e3247143fe438581ce0c021a9c55f0155069e0d3807c86770e141a980aa866b01f459b90db2205018603080aa84830e0419d417d84b2095c0be4131848204c20fac4390b2106761318e9280bb0cd402e413382660212011c02303e9004e009819c878b004c992407b802601ea02ac01300a90576009815c8367004c0d943b380260eca1d4c01307510cae009832a8507004c14143bd802623321ddc01316b10ede00990c28763004c85543af80264a821cfc01311bd0e6e00984768727004c622432580262d92187c01315350c260098b3e8603004c60842ed80262be2172c01315010b0e0098c1c8583004c4b942918026263a138c01314bd08d60098a4a842f004c54741f580262f2a0f1c01315b507860098a0683bf004c51141c78026278a0d4c013106506460098b2082fb004c563416180262d6a0a7c0131385052e009896681f7004c4ac40f58026284a074c0131359034e009897e80df004c4bb402380263184009814b01d2327403780f516f6008c4cc86050f5244bc06940e9802603a2011c013004603ec0a5406f802601bc22d88b681eb004c011814b01ea03ee0038e1281eb004c630864f029603d403781f9193a121c13c40f58026053a037c013253d008e13c801302c2004c037814b124603ec07a82c3176e05f477181e9004505f625081350552302c24a8441077103d600980f5029f09e45958e8d13f503ee009814b04f203ec07a86070f5244bc71d40fb8026020474640f58026052c154859306f203d2037c14b055201bc2c9837901f501be009806f04f23a3474a8b7a80df004c630860516f60e6c0a7814b04f21ea43e0912f237201ba0a7c0130296001c64e839b094231843028b7b187210540d682790f5244bc0be807924ce2d3c17f8055013a004c2d18279103a4a840a7417d82960aa4795816c82c313dc02a414b802628b2097c013073503ee00980f5993a03a62578c7e81c31684187814a81b73f1c245908e814b1e8c042405f8b5e03ea02bd28b04022a34986404997ba25ea023cfdd19aa05f201fcfdd19aa26ba009c56700264a24487401380ae004c01f80490b46011c0ee85670b2a06a2024c5a3008e07742b3860f04f218ac3d886f5035217fc1378b03268a039c040894e808f4bec0b0403f80ae004c02f8f05007e13a4138804903ba397c2488278807f058413c81dd0ace04bc0d4401380be159c009803f23621e9201fc013008e017c02b85670c02020406d86910f624d744ca84c91931004e023803f00be015c2b380a50102036c34887b1061209e400980090aa62c7a052c5591382154c4e64047807e015c2b386910f62180437a80f4807f183c02b8567007e011c04080a503ba3c2c9a285ff2511011e2b3805f0d221ec437a80e10c024d7413c84cd0027159c34887af0dfe183c2388f9b1f4e03a4071894f132a16bc7b081f704ae12bc0ef8047002500fe02f85670d221ec401285670c021ddc01f840e81c3159c30086910f6206442b3805f0d221edc349878b009a015c70f80e101b6020410b8c0d25de303a06dc0db01c32c042ac8b0281b7159c02f86910f6e1e2c3d786ff0f621bd4026860f0612036c13c897518ba176427284e7095e3f740f180e103ee004a07ac0a503ba03d43bb4131908202aa02fc13100bd05562d6839521ae175c2c5413182aa04c42b381c7121e12fc94484671d11071e0aa860f00ae159c32782a3263a48c20aac1310ace1a443d886f500ae017c22d80a503ba071c0aa890e838f159c8b7890e82ab0eec94480e712e104c6098800700bd04c60f0813100ae02042d084a50ace1a443d8862700be19ec15581b505ca0b044e68279136a0f345bf41318842336a02bc0570ace1a443d88f050aba26442ae8c5904f21d2c2ae81f518ed034e95d827880af017c02b80d3036a001c33d839d1a4d034e2ae82910aba034c0988c9481a7159c34887af219e071c04282350ace1a443d790cf0f6e1a4c30785950a661ff40aa80d2846b183c2ae87fd0562221472941c78ace1a443d790cf0f6e1a4c3d8878f0c1e017c155855d0956165429985ad0ffa10341588e530b664da41d8865d18522c4485a40d38aba034a098c55d095e31da097c03f038d022e0978131011e0ab42d292630782022a0e8c493010906760f2893a81fb46dc77840eb8ad202aa04ec3010155020e7f890b880f72d6c74a8a8e806f11ec0104007846a0bb4003809d006e015c07e4037800e0bb404e83190cf608d40da84a50972050c2da857d1fda067437191af01063c8c03d80371d81020e6eb81d11d82084c80b400785da02ac33d887b094a))))) (q (q (q (ReplayFast.packedGroup 6 0x4de30284370c321a22096c3ed024e04b2097c0bf025e0c240db81c6825f085c09786050f5244bc0a592bb04e103de07b8084825f03cc12f82710c0e085c0f1861b0f9e16b4011409581ce0252096c3531f5904ae10190e081f30eec23640f78b4617dc1bc889b05dd03861c3835d1c9102de3208cb30ada15c4653834d195e2c141e540a1a16a072494a409f9f8a122c8394093832e10a2046c08d06ae0d3c751408d86de3a9a03bc0671d3a0d448334067868a0d7474f404580de08b200ec1b7003a027c0598137034617ec022830f010901160db801d026e027c05981a302aa0384096401d836e01bc1528045014202d4111812b047e1abc11e85fb0cd2024c00e8055874e0742022c055061e06dc03b806703a206dc187867b00de011411e86bd091901161878225008a0212033c055011a06dc327830f01ee019c15281f900de17b42fb80b71af203e47b79315223902de0db805500ee0c3c33d80b71a22100c24640b780ee193c18780f700ce19ec0fc812f016e06ec18783e709ae0a5463e412f8bee17b4187806f01460f9c14a823d0126006c8bd854b0a860cdc2be408d8bf606dc187806f027201de33d81b92549015632782a5025e01dc04685f901c217bc2fd800d00aa061c334823f052e0f5a0c3c12f0bde17e403b808d01c2193c2fd800d03a2015602a8023072235e47b7854b075e146a03bc01d025e17ec0db806f030e08bc03b80b701260e8c10e823c80ef06dc01185fb00de0a94070805500ee4a5411e80b905b204e609c808480ef17ec10d829700ed061e15286690cbe031c0c3823f0126075c05c92a4845f04bc2fd80c7011a0e840e8408d818e0c4c2d282630119087614b83de81c317e410e80e11aa6233a10ec0230bf20984131935b076e40042a681550c0e49ea097c155004601bc2d68595025e04b430385a325e24bcc97d854d043a3eca116c291095e034a10ec2ff07e60a440bd804c825f008c152821d00aa168c01185950c0e08fc10d812e843b0cac27186171c1213b20dbc0bf036e085e2ca8022836f0a9403786050f821e143bb87d302aa052c07381b5a20e06a401141b3826a02120d4c5d904aa17541e641a1a0ba0d2c82f41999fa6122c85d417d9c563dd41ab8f6a82df122c767416186ce3a7a0aed06b1d460d2c83a413f87e60a3a097c32b025e008a07dc0fb01ce0582052c09d014904be1d791ba81e701bc0e380f30fba008c03781a9029e03cc33d81a1081a04bc15882b9107a03ac1e4412f81e619ec0da82a705b103ce012806f82aa01bc09640a587da44ea03bcc3107bd01be03b8023010204bc15385ad02aa168c03783950c0e1ea43e0912f0f0a162c86f85d9043609a40ee823e80ef0d6409a82a70176029404280770bee0be42d183b92072302c28a40bb826a0d641f34095886e1142037c4b30585019e037857525fe019c0fc83af044237f2037c0550762019c195800505aa0552033c00500aa0cac14187e301d100de0be826a802703540d24005800a025401b815d00ce3524009867b03720e74180806f073e03cc18781b71bc2107c2ce80bb1e420582096c4f700a903ce04a867b037204b2033c095006e004c002815d03c2004c04a803701e60584002806f042e352433d81b9073a0c04033859d09ee3c8402a830f01ed03ce33d81b9027d004e0028095006e004c1d440bb816e0a8c33d82b905b1004e04a803702aa004c04a8037000a019c0fc80e70582167430287a88027039c8978095006e001423e80df01760774009826700aa168c97d832b02ba1c0c0fb861f04f603cc93940bb9fba057204ac067056e02ec0b7809503f20e140aa416f800a0adc1d482b701763524002815501ce0e4c154859d037219ec3bb91bf0e0244bc16c815d0562095c31082771fb902ee0b78461000a0adc03780d3086e02ec160859d013a40620b7c005056e05bc037819909460b0404e8125061e03ac011824d0e7e36620ccc1b90cf613520b7c2b701d6352405d809502aa039c180812524f6008a05dc2b7000a019c0fc83a8812b001415b83a880cf019c00287e1011617a406f9131037233e425980d280cf019c03881b9000a1f841d680370cb2195c33d876f028a06cc10e920110d620f426b4067800a195c2f486550cf6019c89881b91d1e3cd476484d680cf478c03381b9000a1f841d686590bd219ec25c876f02de0b640a2819922821b845bb82e707d234448a291310365001606f867b094a49540da82ab000e059c26b80950caa08b43758005245d025606f80070cf606d425282ab24aa135c05d822f065a0b741ec80952612006c124864122861f12124c4a5036a037c92a822f0556059c23e867b094a06d426b80bb000e0cb41ec8095003a006c9848d17081a455c2168d691ec6100c1588cd30b4e008c20785130a9a30b4124440f881e169c01184ff20b63a641a5905886cb0d9472a440f81ca16d4274832a87ef01540f2815505050e6e072835316450dbe1a89080868712f43fa86e906dd01961a1806486df0d0c1cd40ab86de02aa1a2c34501550d3e1a780aa869b0d34055434b869602aa1a8c35101550d561aa80aa86bb0d74055436986d202aa1abc35701550d861b080aa86b70d6c0554349869202aa1b1c36301550fce20b80aa868f0d1c055436786ce02aa193c32701550fc623480aa87db) (ReplayFast.packedGroup 6 0x233c112934e8043409473c83552039002e05f8003800e09f400140058b362902001c007056e000c0028b0901561be434980ae800b001c001807f056e002c0108461095e013408d8b1e8007001c001807f056e0014005802108c2034403484af208a0132001c00700fe001401087cd0352044400140af800e0f84002806901ca0fcc0578b0e815712bc03f80ab15f6001c005802108c2046c58740aba4c2002a03fc0070156001406382b700fe0aa433c816500024b440798007018e01fc1548679000a059405582b700024b440c584af1289031e003807f05520adc00580e7009a12bc00380050cf201a40c58afa80ff002c06380e700fd031e00382b7015624ac257892e80ff001c15b89fd0099011609382fc800b001c96380ab008a01fc07e84af000a002c045c0cb009901fe27b800a808b001c09584db00fe011496380ab018e0fcc045812d0fb235b438b8f57024e04f2096c007258e136c0558f4119de49c4737835d2009022e00384db00fe011409580c707e6022c09e40c7800e202c96380ab004211848048eff0461022e003800b025601fc963826f0df61d4426d804500421184401808b08a6113404e8437025a11b42c981391e7e031c60b413983da28741f990088257001c26d807f008a4b1c00581dd03ca04ac09c815d07e60adc003800b00421184099415d800e202c96384db01560084230823119de49c4197815d0a6a000209cc12d03b20132095c0070016079496380ab000a03f409580e706e504ae00380ab001607949638005027203f203fc007258e02ac005812b03ca01fc00280fd03470dcc0738139895e262203fc007001604ac0f28139027a001c00581e5258e01fc15b8b1a80ff001c00581e5258e193c26d802108c219e412b926105d23ee437d809d0ea2113421b807f21b6068c614407f800e002c0f2830f00fe1eec60b4139800e4b1c09c87730dea1d2c003800b00421184930826b1c9e2bfa09cc00709b60fcc151802108c219e41df84c28257002c27b80070272136c09592c7001609bc37d875103b2001c01084610cf223b44018453013a305c50681a3818e0c4a09cc007258e02ac005802108c204e415b804d163631b46628988827304ac005907f000e04ac005802108c204e409ec2b7009904ae003880b0a9a4b1c26d80ab00160084230800502560134073898912f2166c09384fd257d04ae00392c70156002c25784f701fb0124005404581fa2c5c00380210346132c05e80ab086210a4999840107fe1eec1e880c7027a011207ec0070042068c26580bd015603f49638431085202d420083ff0b4204ac88c8e21249222f426781f107ca0114063412b800e008426580bd086202d4963812a81fb07b40d690e1000e068c05e8021099610c41ff80b5015642dc8bd80fd01f20b6c00d8e2e835b001c01081a303da132c05e84310aee02d478b41a9880e080a0d1c007056e42dc1694199824e3c92055c1ad0155065e2558359036506460938fb88157001c33c92aa812f138c2d580968017001c1f08007015606440058a83013a29d2055c00704fa065c15b807d00164b6421480eb210236ec01084610832066453a859d0eee1ca410980aa8333001c13e8197258e0adc005842900fa4b64835913f20ea2a2c6dd802108c24afc19387511e6629f20cbc007056e01f413e800b0632065c96c842920d5065e00582df1fc104b615b80068017001c0cb812d0016116c3dd807d0956031a096c007025a064454a4197800e268c0c8c2b7073104b600383e1000e0adc03e812d095e2a0a096c59b0259061e71183511eb105560468155030e428a0aac15506c60d24763408d811a0da41ad834f1d7102360468ec1068a3b2a0c3d0b106963b5a0aac2191d79053e0a7815502da0d8c0b7c16f1ca105b684e848b1f9505561b4835b0705053e1b2879506ba0662046c35d06a2426a022c045070d01be0468e9f011a01bc83c414b826a1f9a09cd33b218d04ce08d8c94825f001c311856d13ce485c8fd40fb8406080405881fc81f3001c102917b07f6147a07ad26903a103ce257806881d301a444f8b0881a738e474f8063013f1164034407b80f6027c75683612119027e1a3834b1d6501ee8458eab06aa421a03cd333228e43ea037c36920e90116724834b013d00de4fd8b1a804701f427b8988803b001c321862300c1004e752906d069641da004d27f0025001e00380e902aa001e003806f006e002407d807a801300dc0038607042e194437e8009009a0a4435c81908013008c30382170ca21bf43d5878d0eee1f4c3cd812f00120a8c01b8045035212bc1de839301ce12ac13681dd0039002601b8607042e077c8e38008806f04bc03c82a9000a181c10b87770f5619443e9878d0dfa06d401b4079825e001410b89fb029d01be303821704b201bc32886fd04d6001c0978005078901be10b800704b201bc25780a701a501be25783928013001c0f083a911da03d2003c079025e03cc003806f001212bc1924079825e03e40798007042e440c1fb8081035a0aac0ee85a3048a181c32886fd0f8246e406f813906b2059c0b68289026601e404482b3180206441768ee3082a4b7a09cc21723161f4c25581910c360acc3fe802281f304bc079800700de01ee10b8e9501f201ea079c0f3027204bc00281df095e03d209cc2170765)) (q (ReplayFast.packedGroup 6 0x42c485182eb24e2014403082e526a500160028059006a0044743864f0502005c05f8065040e39d402790fd06da1f6492581ed019e1c5c1dc81bf03963af40a181571d2e13bc70a400580b200d4008801703ae3ac414a81d71d623394032854d036a00141494079817e40840c5901e80b300d400880588007000c03c4007800602dc003432180060cd20c2c00303090c2e0018b3c8613000c91d43018642001a00ac00300290bf600184ea85f30fec00342f38006275a043c087000d0bc6185800685df000c4e242ed8006451a174c829000d0b9e00182f285770aec003409b8136001a172c969000d0b7e00182e485bb102c00342dba3d6001a16cc0031fd50b564f3800685a7000c88f42c3800645e2160c0031e850afe0018902857b000c2dd42b980062cba15bc00322bd0ace0018f1a855f107400342ab9072001a154ce47000d0a8e00189528543215c0034297900e001a14ac00312350a4e0018b3a8523000c48b428da55e001a015c00300550a2600186ac8507000c6d2427d9c52001a13dcccf000d09de6ee800684e7000c713427180060a32136c83f000d09a68e6800684cf469c00342638c96001a130cccd000d097e001883684b3000c157424d8902001a124c47f000d09163218006847f18f4003423d8cee001a11dc637000d08c631a8006845f188c003422d800624fa112c00312bd088e0018bbc843b000c5e142178006258a10ac003178d083e0018ad88417000c56541ff800621820fec003114107e60018b8e83e3000c52741e380062e4a0f0c0031721077e001896083b3000c49341d780060afa0dec003037907560018bba839f000c15e41cd8006296a0e3c00314b106ee0018bbe8373000c5e041b78ada001a0dac571000d06ce0018ad6835b000c4d841a980062b520cac573000d062e320800682ff1914003417d8c92001a0bcc647000d05de001899c82e7000c4ee41658006277a0a2c00313b504f600189d28273000c4f0412980062b4a078c63b000d031e31f8006818b000c55b4059800e005c9858e75042a3b5c2b881410a7e001c00180bf0ae232e411e8e97111204140a18157229e015c15f8e411ca23b647588059018a0ff43454017800e15cc06380f1039233ec2d18caf1dae0b3c00b40f19dae085473a40c7800e15cc032ced7041e3a1a00bc017103a04a41c44011841a00d403280f100a2031c0168887000e00c417f8011017e086410990211ffe18dc31e85730ae207548a7831f21ce408c02f8f151451031e00380650432084c81080c71ffd04a60ff834081e3001c0328481071e0b2c2b8821306be3ffa032c0650069033e067800680cb001c05f80110432019400b904f019f18dc31e85490ae60b140e6813d268d005e00381c9261633ec2d185050f9a188c224824b055a005c4574065800e02fc03280cf071d0196003804f017e00443208637039e15cc125930b01e20414087904d1f22050c0968457068500d600380bf025204e432085730ae2051401a8f7100ca07bc93483a480cb38ac0328144806b0514715803500cb072434a4035800e04a409c8573028a38ac1c881ef243600d40258f6502fe23dc3d686a90d3e01920a2cf45042638aa0a0c003210904e67ba82191c5504a600381291eea08c409c8f6b06aa38aa09cc139227e001c0948f750a6a3d342b681391c560bac8a492e68273001c0948f7504623d941b08e2a825304a42a6817c825304a47b283631c5504a686885c11eed033e31c863f188d0336003800302ed01b6001859d0b2a2e5202dc00300b612bc03640cb8006153c52d4027800604a406680cf004e02fc15f8281021e044c082805b095e12f44898fb702f2032a094c4ab00b503360018027057e016c0ae80070006009c05f80cd057e0a4c0678f43234e044c02d800b110e0fb4165838f0c6e15c411d40cf8006009c05f82bf0502043c089810500b612bc2558fab1daa3fcc0b980cb1fa2033409a87170221032e55a80c5025101fe001806c804f000c02d80bf022604140a2807f004e3b547d584ab146209cc826928b0196033c9a7899c819f033c088c213203d032e15381350539009e00380bf0016016c1f68145021e044c0138571019604e40888fde8273000c2354027800612e41c7838d00a20bac013802b07c5009e1c7838d05d6014407889c9004e22ec150928b0282082a065c4bd00b501fe0a280bf0226016c8488139212601fc1f6800a80ff001c0658573009e07b41b681ef249601fa0aec4ab0269051605f810f00b6044c0798fe7212104f628582f121ce07b209cc2191d6104b67ef820d1ccd032e75882132021016e03e80031462001c09686231052153423f8677010e4554065800b0c36000c52c8c1b0b36049c380910b00b63c7a096c00314b6032c44f80fc8257128c26840fd800628c2065c007000603cc005847f0cee03f40658623010e20a452c854d024e0652065c007000603f4005847f14b601b40ed80ca81fb001c001847f0cee0c2c235841d126a01b407e8111209a115c7c84111800608e44ce40fd817e042408280fb23e63f7c7a681451f8103ce00183c68197032c19390ae81cb049c2cd901881a30c3c26840cb800648e419f90bf1e864d52063c571040102fe8c780bf039245ec8be8251210502fe80482131d4502be00386350a02092a055c03100ff) (q (ReplayFast.packedGroup 6 0x1c412b807f208e0644099407180261184038404580261184005839b008a28fc0cc8a3c808b0114045400f80be012402e80df010a00042bb80910016003c1cd812720de35b4108409183ee01a425781a6810b017410180758566045a02fc24d00250126009824d0026017c07880490016071c093835320de3a9c6b682132019012602e804906a60212024c01308c2002c04581a30091017e117805d002611840bf854d036a017c03a80850016022e09981a9208e01fa042c00b03ca049c8864075836a004c230800b00e3071c09384530e9a1bc2031c1270b36106a02fc22f02fe06d402f800b038e049c2a6801308c2166c7d6405f80ba017c03180bf07e6022a031c05d01be018202fc0df00ba079402f80bf00c30bb408b405f802611842cd83f3021a013202ec2490025010e837906706ae3a7200ec1a11d35004e00e805d04c60654021853b002610843df854d081a01847d9405d803a004c02e819503da017c8a7814700c3044c00985af02c9017e009801d00ba06540f690e080bb03a403084550226133c546835f249e02da00ec01d0026044c02e8061064e059202ec01305e6010c08990ad20ee08f40bc85ed08ae031c2598f99098e47cc0424043822602fc021805d00be018600982f280bf08f425980d080bb02fc02f805d032a0e3202ec05d00bf004c1af805f068244f4870405f88120b041af805f032a133a02fc0e9002607b40b884bb21b5017600981ed01d212ec86d8105200d004e02f801300ba0184059810121c2133c0ca87d880c301d4038805d0026017c08990e100c2133c1a0819500c61f641ed85b880c7000409d8063052501d6038805d23e62c5c009805f054a0a6c2fd85ef01aa05f40908195058a4382038c05d23e60b0414490f903ae01d414f405d8026044c02f805d058234ec000884d00c20d0410680d280bb01c402e40598b5a016202ec091022601741a0801300be018626790e1032a0db202ec091002602a405180b308020ccc049809f1c0e04740a880ed01de00cc1dc9369013603bc009805d0026044c9348375105622c40304093880208f4131827725a6136426881950cd2129408e88b107f1024602f800102260244049409f837a381a048c6730121024e7cb852120be027c831407182260882030cec503ae0ae483040138226010c05f90ad002601842bb850b00be4382030c26300c1010e206804280bf017c9458071045e0b740bc837d252901c602f807104022a343e6835f249e03ec00d80ab022203640498edb0b5e0a4a049d06501263e7202fd28b05c608bc16e81790cba1984050405984f213dc02f401380b2004a089c22f04c206d40bc823d0039024e22c82bc80c700041068062803b0074030c093017e010e0218060812703a4856802700d2088460285ab20f60d54754401d845e05e432f865d04c203a400e852f012602fc1b38efc803b08bc0bc86610cba0b7407480591ada007405f842907aa091c082811186623a7a082c45505e503a606c822f05ba09840bc81b50cba197c0749349017e024c009884d0e46402a074c0d904c214c442640d9909a1f3480540cf85e612bc0a240c789660c3c11e84d480f308f45704043818e01e4021816120ed031e063803b06ce3a72063d06d06ba3a9205bd07b0ce6417a03cc34d06a23a9202cc0591d3e0d848334059868e0d5474e403583ae0a2416088ad05be3de400a402783b60fc4026401d86ce0d3474f4017943a0c82008c4b300fd001605f8035021e044c26c8035017e044c0028011003a016401380170a0e05142d28318802f02fc01a8113002d009e05f80350226005c01a80bf022600141658011003a009c29a80791d7a083481e407980b2013400280bf006a044c008801d004e06dc2c9807d024e00da02cc00b000a02fc01a8113002200741f68ed500b20b2c00b80270a6a4ada02cc0c90221009e05f8035000a32bc335865d003a08ec05b8079004e016203cc1d300f20ddc16540598cba00740af922500b1009e00280bf0cba007405b815f047615343358caf05fe0b2c03c8027001502de2d0857680f332e41018a8d03a60a6405a8240804f027409380791daa3a1c1f683cf0b4627ca00bc005017e00d400b82cb0022009c0439195003a08ec6578105021e02dc07680ef018e23e4696824107021454054903903ba0c4495b812d13f212f438a807c818f050c1659195195e0a041538057038a056c06380cf01b220bc7e883611ca1036672083611f55033e95b836108ae3902063c2a7038a0d640ad816c816f33bc19e4027802e001401381d7016e4284844828307da0afa05bc1d7010642441b08eb081070a0c093829480f30d841b58078804f00d405f8005195e004400e823b002e0b2c2bb8529049614d40138cef11121c5c02c82f700cb014400540599d7a0ed481e4051824e02740f04027806a32bc125801101de08a4153802b038a056c18086c90772079c12a9107004d005e05f8005006a004400e823b195e005c93883190a3e0c741708265045233ba00bc011010e00d402882ff000a02fc657810f003a08ec2808449227e005c0e280d902b60d6413a91d904aa002c92887530dfa01641f6808309163f4202cc26b00f9005e153800b002e076c1f682bd01d1005e0eb90af06124242008c005006a02fc063823f01d63b5c85e835506c2) (ReplayFast.packedGroup 6 0xc6416585351d7e083481f4007802a06d40db8065000b000400c8015036a06dc0c580050be617d46598caf000e00ec1458c8d00824662002c017003200540da81b7032614ec00e800b0046001403e80e7004e018c01b40278b2a12b2002c3f307da00148e9813e8047008c46383f307da0a3a00ec001002a006411f818b0255005e0008019002a08fc00b82af0645005e000801d002a08fc13f8019055e06d40db83f3002d00760008015047e09fc0008019002a06d40db823f03260abc29d83231e2a002c3bb801707da070a00cc001002a06dc0c581b5017a00640f983190852131c11f91cf0016014400e807e8033000405e8015036a08fc117801908023d7c013831303ae0ce41bf4027803200540da852f017a10047af8535004e12cc1794027997a09740e84019800200540da81b70316042400c80c9004e01fc00581db0282406c22e8f88804f000400c83d1002a08fc0da800707a607140db851f03160c7405e81fb05fe04242a6822f055a0c4c14388bd04ca0f9c0eb83eb034a137401380ad00fd009e15180f30506226414a40198002043c0848015036a06dc11f818b00320bb425180270626075c03d82e701060a8c079828301ce2042013c001002a06d411f818b019a002c1798127003b076c1bd90988033000400a81b5017a06dc11f818b035e10c41918403058201ec1738083004e429a003c001036a062c6598007191a0d1c6534015800204541178245047a006400e82b7056616dc016822f048a08f400c800f0052007415982b70cc2197445186530b6e08d42a18545002a13c405c80bd048e1f64166838f060900be03e933f004500a61178245047a007415982b7003216dc014802d845e00b2014c02903ae08bc1228019001e39fa014c22f048a08f400e82b3056e006411785b7005200b68ad84e9058d00a614a84f701e50076000822f048a197c084810f0cc206ac00c865d114608f400e8153011e00bc007928b00520a84146827b01ee0a747b781dd157e00b415f80430b8a036a016c02d01b608640b784bb1d6500be000810f003208bc12286610cba228c084801d02a6022406e808f0356150c2a38409195208bc12286610cba228c06e854701320a7494a81dd0cbe3dbc1f3823d005e12cc2e9402f805e010e164807c805f39fc016c4a90579007611782450cc2006432e824325160264274822f048a198400c865d04864a2c12383c1033e228c11e81ef00a6007419d838b0a8a0b5c485401d800208bc12286610cba006412383c103de014c11e82432516197c087821b03ba05ac6a2801d071e0cdc6388073030a00b401782831cfd00be23183dc805b0af473f401d800208bc12286610cba006412383c103de014c121928b0cbe042408781ab013217dc11e83c31ede00440e84019845e091411e80ce800706d4297825b0005004e20a81f0801b0924098400380020b2c0c5815480030004009824d00060064024801d0aee00b40a4800c805b004c1268019003a15dc118800105b2000c124933324fe040406a81a50a06438200ec003099d0066001801304920934000812f003200742a292012352040405f831d011900760008013020e08bc00c817f0cbe47cc085866102ce194c001824d025e092402b805d020202cc00e401980260004124824d23e6006408080b3266602fc016800d197a445c17a80e107ad00b6009824d0006032487040198026000c126812f0fb24382006c013049a0562001c0010006093c138400380260924126800100be08bc001852b0a6a2c5c006927f01624ccc07c8158801b00340d280b1043d000e02f822f002600040858107049209348f9817f0cbe19840b380190202000c059806f003b32f4880814f07cd0066000801300be08bc0bf86610ca609340168019005e035406b88bf05a20694274831d0086020c00e405f81f6000202eccbd01aa035c18e83d706e2053a02bc0010026041c6b4802f0005012619e833f005e02cc080404581ce002a000c013049a0002007c6610cba017a000c0450002003c02e801300ae0b5427481b7009204bc32e850f016a0944880827c80af004c026807d08c205140308429017e049460a8af100ae30a2030c4a700260ab42d28b17038a03c4267805fa516028202bc1270b024d2a024c2f9040a04ba022c00b0002003c02e805f00920fcc07580bf05ae0112024c1b7002603c403f843707e602fc214933305ae0c8c0e7801301e2118458b827f03da050480180e50529011675384cf04260814806400180260934007805d00c210a405f804500022a34927805700910186007805d00260184191805700cd018600781d700c232e43e6926305223b6a030cb170026018413f806781e2133a030c00103ae0a4409d4049817e0fcc15f9060808b04941f983291855003e02e800f00be03ac0248061008a33bc16c833d00ce02fc21485a100e20b5c10140718026133c87082310855019e02f80eb00c2004c23083f300ce01dc03e804d19c6221c0ee802d015e08041084045801e017402f80eb0092018402280bf022e0adc19f818680c308bc16a84e9036e197432984491eb9012602e800f00be037c02482d509d206dc097865d0a1e01d407c404981be017402f80850002011405f83f300fa013407392d0808b017402f8060801f0174024805f001e0114005801308c2)))) (q (q (ReplayFast.packedGroup 6 0x34c43e9935d041d00461588011035a07fc000812900160024007801b03ba168c0f4820f0b2a4cfc009822c80230ac40048001001e006c0ee800b0022088c0b281fd0b4607a410a8595267e085c009c3e305f600a2008c01b0f9a155c2d782328013003c303801b03ba002432891030dfa3f7406240098b36165410e8011003e0ab42c988a30b3a008c007801b03ba020400480130301002604080088023008c000800f003607740f69119227a3c04008803f0de6004c867822f09d205a40f581c9086616a482486748023181c2c9865d0eee1f4c00882e5049a021a011c2910002003c27b8295057e007c303801b01020ab42d182b91146167420a80090526155c520401f801e181c00d81dd008e1bf432885950616006c0ee800f008e181c37e86510b2a1bcc867801f0b7a19d200fc61b041d004e37990cf1a62004c33a861b0365004e00786070dfa16f432840119a62003603484af0445000600084a3061e1294007801b03ba0044006800a8023003c00084a30c0e006c0ee8fdd00da1bda006d345096612c2000c01105d217bc2f485ed047a003c00d81dd001a000415280c304124acc11b87d906da007c14f881905824bd402a400185d208bc2f6824903ae004c000400d85d217a411e822f009a09fc1b6888b0019000611e80470de6433c6988069000202b425980f480270ba42f58283057a004c02382a30df61bf499f8751029a02542c98e5d0529004e174822f052616bc14185e9047a0134157827f052a10340d882b88023006c0ee8011001e09b402386fd047a0ba42f481ed04b2436430389f90ca10046124823d0022004c25281af09a9004e00d82e90562003c0ee800b00263f7417e826e8027183411786f3219e19d43fe82728023006c174822f227a00448f081eb261a006c3d082e9045e1f3400787cb008a0762007c00f02ed0046029800c801f006c007807d00260ac4079801f05d217a411e85a3054a0714008830e803f0ba42f7822f03da0db49a780230019004e00586051ffa004a007c2c31ffa003c009c2791e720142007c00f0036002c07986050026007c1268034803f006c00780f30026002c3028177054a00ac13c82211e7249ec25d90c080270ac400f80eb0aae093416781cd010e13a472f865d0cc205a400491e1044d003e01b80330026006c0ee800f03ae03cc01b803d07e6093484a84c11fd200b414281c6807b00dc019c53b0065003e29d800f01d600d61f98033a4f609e2007c01b03da0a942d2836d0fb2492c25c824d001e008c029822703de0ee446782890582063445580350782094c1ea8ff5256a130402d400f803607b4152836d001e01cc00b400f849a003c019840d071d00ce29d88511e72032c7d9400f80361f6438b824d03da000c178800f023247cc0c7810125b60e5a015c01b0b4609ec15088a305d600f40044017a24a00ac027804b00a6058c0018017026100ae015803311ca03b46d8819d05120b04456404d85d217a4155400983d2168c13d82a105d60c6c81c824d001100f672f82e48063092403c401b80361584026803d006206a444f81b8806300f400d803101d6155c872805f036501462ca87ce807b006c018803d00a2015c00582b1003e03ac2ab824d05520c5418681b3052601fc17f88cf086e1d74259814b042d015e2ab81b880a300f4026c22f05d2013402181d4809b08bc17482bb019d00f62b0801a806303ac2b08557049a071c0e692f10cba0bc200dc03d047a0ba4117801b00a2002c07981cd00621e4c0f880c302ed00c601e82e9045e006c02881cd01e617bc124823d01fa071c1348279251219ac035402181fa227c0e6401b80a2013401e82e9045e092400d829505260af40f280c109be2d5c812401b807a0ba4117801b04721f1200dc04d007a0ba4117824900421f14100801b00620c7c098402185d208bc12487c504ee0d7c0a0802080a300f4174822f11aa39c2026c03d047a092416d826905d217ac800800b05fe164c0bd81d905fe164c1248783142100f6026805100ae00f4303825700ba4004040806d001613743e0813700fd017e303861b113e30d4202821480bb014401e805d00be186c12b86070f521c0c92d912f1fba27ec00580e30eee1f4c93d87fd07de060c213919309ee081c0ea84af2211017e27b821c80bb166c2ca821c807b4a2401e805d0a76014430d8f390f9d00f602e853b009a03cc0e3885104f216b401e81c103e1017603e805700a2186c02682bb20024a241108f390bee37e43e7819701e5015e028861b009a015c01282792512075c07985ad1b961f3a02bc2d30c0e014402687770fa60094177811f027101460d6805702060134981885f00a1015e081804d035a02049a2805182521eac349820f1f52082a026c04302520894026807d01ce27ec2ca81ba809313dc0d44043895e01fa020c11b041d00ee2d2914b011e0f0487e400989d2021c329822f0496000c08c80ff001100de2b081c6805b000c0e64029895602ea013c3f3024a07e2011c05311ad00068e78000803b099c00040198212000200bc1150001005611f8000800f043c000400583160002001c001000a006400a81b5036e062c18c82cb0a6a001c00b8003207a0d9c7404003800e00540da8019036e001418c8003041a3af42e18ec2802f00040038015031606d400c81b7000a) (ReplayFast.packedGroup 4 0x7c00581df01ce4c5c10e401f801e06a4003822d0016002400b800b01ce010200dc0130016039c30386f50e964d7435c826b2396234c2ed809d089a2bdc1f68ac501862c7a00cc5250a4e175c226834708a1005600a800b000e076407381ad262e04e200bc1db00fd00560d6800f02e6004c008854d0012227c2d78291250604f44fc81250311004e00a8000801f13dc0034009832a0042003c007001e0732003c519001203f40e685af02ee002c00080050a9a07dc11c8017038e0654009822104f2001c00c90530fca3d4c7ca81db07ea00e200bc177054a16bc00583ab060e07c42d283028027073444f82b5047207dc2d7825f00160004002822104f2414c7f187e507da05d40cd400f801600040da81b7038e049c2cd81b50006153479c800f249a09e2007c0050a9a1dec3cd85cb081a0fcc26c807c801303cc01040018012006c00087cd0022003c110801309ee06e2009c55720aa07dc02440098002004402c40018002006c0ee800b0006002400881ed054a0db402181d50b3600bc00b803b026a048c0fc81f503750046008801300160024000800f003607741698025267e0762009c009054a00aa008c0090002003c00d81dd0022004c44f800b02ca07f411182150b2a4cfc10b815d010212ac1ac80f6802706cc008800f0c0e)) (q (ReplayFast.packedGroup 3 0x6a412b80010d9206d40538065063204940ef826d03aa10a41f68296800b001400a8017055a003c28c81a903ee004c3278655003a0a5418b8d8c8027005c1368013000a003c00a8017035209fc0f081d5012e0872002c013002a005c0408009000a4884008c01d045500160048015002e0204002820b001616742528359014a04a2002c0130022001404085a300120ab4005851903ee0c5c5bb82ab2442009c2148359209a0fb40fc87f10375005e0108015003e001c2d78011000a00240fb800b0a32006411c8221002e414a00cc00b0b5e00442a6800903ee187c44f82a30036039c35c87871ef60062010c00f000e) (q (ReplayFast.packedGroup 2 0xc00081b7000e001400581b304ae00340088217001e029a008c003000206dc002808102c900360018001036e0014006800b000e00440f1809d0b3a05ec0b282ab042d003e2ca8214801b000c00081b7000a0032001c00f000a06e40018007002600042a681b50062181c0ea83f324f60872009c00b03c2) (ReplayFast.packedGroup 0 0x30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32070 : (runProg 6 (evenMask 217) (s32070,get4 s32070 0) p32070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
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
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h47 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4115,Z7499,(R u1 Z3 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5270 u22 22) u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2010 71),(R Z5694 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6714 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R Z4386 u107 107),(R Z7761 u28 28),(R (R Z271 u8 8) u22 22)⟩,⟨Z1447,(R Z5371 u90 90),Z1447,Z1447⟩,⟨(R u76 Z2288 76),Z5817,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3318,(R Z6810 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4643,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1723,(R (R Z5468 u91 91) u106 106),Z1723,Z1723⟩,⟨Z2589,Z6050,Z2589,Z2589⟩,⟨Z3574,Z6919,Z3574,Z3574⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),Z5029,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1858,(R Z5591 u32 32),Z1858,Z1858⟩,⟨Z2726,Z6398,Z2726,Z2726⟩,⟨Z3782,Z7194,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4224 u22 22),Z7559,(R u65 Z25 65)⟩,⟨(R Z1049 u23 23),(R (R Z5294 u22 22) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2067,Z5726,Z2067,Z2067⟩,⟨(R u57 Z3034 57),(R Z6735 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4452 u32 32),Z7808,(R u71 Z321 71)⟩,⟨Z1499,(R Z5392 u90 90),Z1499,Z1499⟩,⟨(R u126 Z2384 126),Z5855,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3355,(R (R Z6842 u28 28) u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4715 u117 117),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1764 u106 106),(R Z5492 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2632,Z6168,Z2632,Z2632⟩,⟨Z3644,(R Z6996 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z787,(R (R Z5197 u22 22) u90 90),Z787,Z787⟩,⟨Z1902,(R (R (R Z5613 u32 32) u106 106) u117 117),Z1902,Z1902⟩,⟨(R u126 Z2815 126),Z6444,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3830,Z7261,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4271 u90 90),Z7610,(R u1 Z41 1)⟩,⟨(R Z1125 u88 88),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 Z2126 121),(R (R Z5756 u106 106) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,(R Z6759 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z389 1),(R Z4519 u107 107),Z7851,(R u1 Z389 1)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5424 u91 91),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2472,(R Z5972 u68 68),Z2472,Z2472⟩,⟨Z3422,(R Z6861 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z651,(R Z4954 u91 91),Z651,Z651⟩,⟨(R Z1817 u107 107),(R Z5522 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2660,Z6228,Z2660,Z2660⟩,⟨Z3689,(R Z7085 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5218 u22 22) u91 91) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1950 u46 46),(R Z5638 u32 32),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 (R u24 Z2885 24) 56),(R Z6566 u28 28),(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩,⟨Z3873,Z7327,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4320 u32 32) u91 91),(R Z7736 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5352 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R (R Z5784 u106 106) u117 117),Z2242,Z2242⟩,⟨(R u126 Z3203 126),(R Z6785 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z446,(R Z4590 u107 107),Z446,Z446⟩,⟨(R u1 Z1663 1),(R (R Z5445 u91 91) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z6006 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3469,Z6884,Z3469,Z3469⟩⟩,⟨⟨Z695,(R Z4985 u32 32),Z695,Z695⟩,⟨Z1833,(R Z5554 u107 107),Z1833,Z1833⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6304,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3737,Z7138,Z3737,Z3737⟩⟩,⟨⟨(R u20 Z868 20),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1973,(R Z5670 u106 106),Z1973,Z1973⟩,⟨(R u121 Z2950 121),Z6636,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3931,Z7421,Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4195 u22 22) u91 91),(R Z7526 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z973 20),(R (R Z5277 u22 22) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2022 71),(R Z5703 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6718 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z290,Z4404,Z7771,Z290⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5376 u90 90) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u47 Z2308 47),(R Z5824 u117 117),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3323,(R Z6814 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z578 76),Z4655,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1734,(R (R Z5474 u91 91) u107 107),Z1734,Z1734⟩,⟨Z2599,Z6080,Z2599,Z2599⟩,⟨Z3591,Z6934,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z739 71),Z5036,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1867 u68 68),(R Z5596 u32 32),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2738,(R Z6410 u28 28),Z2738,Z2738⟩,⟨Z3787,Z7211,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4236 u22 22),(R Z7588 u28 28),(R u65 Z29 65)⟩,⟨Z1070,(R (R Z5303 u22 22) u117 117),Z1070,Z1070⟩,⟨(R Z2077 u120 120),Z5732,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3092 u64 64),(R Z6742 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4464 u32 32),Z7817,(R u71 Z326 71)⟩,⟨(R u126 Z1541 126),(R Z5398 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u47 Z2402 47),Z5918,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3375,(R (R Z6847 u28 28) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z620,(R (R Z4927 u22 22) u106 106),Z620,Z620⟩,⟨Z1787,(R Z5501 u91 91),Z1787,Z1787⟩,⟨Z2642,Z6182,Z2642,Z2642⟩,⟨Z3653,Z7045,Z3653,Z3653⟩⟩,⟨⟨Z794,(R (R Z5202 u22 22) u90 90),Z794,Z794⟩,⟨(R Z1921 u117 117),(R (R Z5619 u32 32) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2825,Z6460,Z2825,Z2825⟩,⟨Z3839,Z7277,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4286 u90 90),Z7616,(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R (R Z5336 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R Z5762 u106 106),Z2151,Z2151⟩,⟨Z3121,(R (R Z6769 u28 28) u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u1 Z405 1),(R Z4539 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1633,(R (R Z5431 u32 32) u91 91),Z1633,Z1633⟩,⟨Z2497,(R Z5980 u68 68),Z2497,Z2497⟩,⟨Z3428,(R Z6865 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z657,(R Z4959 u91 91),Z657,Z657⟩,⟨Z1821,Z5530,Z1821,Z1821⟩,⟨Z2664,Z6244,Z2664,Z2664⟩,⟨Z3707,Z7099,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z840 65),(R Z5227 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,(R Z5645 u32 32),Z1954,Z1954⟩,⟨(R u56 (R u24 Z2897 24) 56),Z6584,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩,⟨Z3877,Z7370,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4334 u91 91) u107 107),(R Z7742 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5356 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2247,(R (R Z5792 u107 107) u117 117),Z2247,Z2247⟩,⟨(R u126 Z3207 126),(R Z6789 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z460,(R Z4601 u107 107),Z460,Z460⟩,⟨(R u1 Z1675 1),(R (R Z5450 u91 91) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),(R Z6012 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3475,(R Z6891 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z702,(R Z4993 u107 107),Z702,Z702⟩,⟨Z1837,(R Z5562 u117 117),Z1837,Z1837⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6348,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3750,Z7152,Z3750,Z3750⟩⟩,⟨⟨Z909,(R Z5251 u22 22),Z909,Z909⟩,⟨Z1977,(R Z5675 u107 107),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6652,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3967,Z7459,Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4206 u22 22),Z7534,(R u1 Z17 1)⟩,⟨(R u20 Z980 20),(R (R (R Z5281 u22 22) u107 107) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u56 Z2036 56),(R Z5715 u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3020 57),(R Z6724 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R Z4422 u32 32),Z7787,Z294⟩,⟨Z1484,(R (R Z5382 u90 90) u107 107),Z1484,Z1484⟩,⟨Z2339,(R Z5833 u117 117),Z2339,Z2339⟩,⟨Z3331,(R Z6820 u68 68),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z585 76),Z4667,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1750,(R (R Z5479 u91 91) u107 107),Z1750,Z1750⟩,⟨Z2608,Z6108,Z2608,Z2608⟩,⟨Z3596,Z6963,Z3596,Z3596⟩⟩,⟨⟨(R Z754 u111 111),(R Z5043 u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1871,(R Z5602 u32 32),Z1871,Z1871⟩,⟨(R Z2744 u61 61),Z6420,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3805,Z7222,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4247 u22 22),(R Z7592 u28 28),(R u65 Z33 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z5314 u32 32) u90 90) u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2081 u120 120),(R Z5739 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3102,(R Z6748 u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z330 71),Z4486,Z7825,(R u71 Z330 71)⟩,⟨Z1553,(R Z5406 u90 90),Z1553,Z1553⟩,⟨(R u47 Z2408 47),(R Z5958 u68 68),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3384,(R Z6851 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z631,(R (R Z4933 u22 22) u117 117),Z631,Z631⟩,⟨Z1791,(R (R Z5511 u32 32) u106 106),Z1791,Z1791⟩,⟨Z2646,Z6202,Z2646,Z2646⟩,⟨Z3666,(R Z7058 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z798,(R (R (R Z5209 u22 22) u32 32) u91 91),Z798,Z798⟩,⟨Z1925,(R Z5625 u32 32),Z1925,Z1925⟩,⟨(R u63 Z2836 63),Z6488,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3859,Z7294,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4295 u90 90),Z7628,(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5342 u32 32) u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2161 u46 46),(R Z5769 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6774 u68 68),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4555 u106 106) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1651,(R (R Z5435 u32 32) u91 91),Z1651,Z1651⟩,⟨(R Z2501 u111 111),(R (R Z5990 u28 28) u68 68),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3445,(R Z6870 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z679,(R Z4964 u91 91),Z679,Z679⟩,⟨Z1825,(R (R Z5542 u106 106) u107 107),Z1825,Z1825⟩,⟨(R u20 Z2670 20),Z6264,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3713,Z7105,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5235 u22 22) u32 32),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1961,Z5658,Z1961,Z1961⟩,⟨(R u57 Z2939 57),Z6602,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3881,Z7388,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4352 u91 91),(R Z7747 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1355,(R Z5361 u90 90),Z1355,Z1355⟩,⟨Z2254,(R (R Z5798 u107 107) u117 117),Z2254,Z2254⟩,⟨(R u63 (R u47 Z3230 47) 63),(R Z6797 u68 68),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4607 u107 107) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u65 Z1695 65),(R Z5457 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z6022 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,Z6895,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R Z5008 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1845,(R Z5568 u117 117),Z1845,Z1845⟩,⟨Z2700,Z6368,Z2700,Z2700⟩,⟨Z3757,Z7158,Z3757,Z3757⟩⟩,⟨⟨(R Z915 u90 90),(R Z5256 u22 22),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1987 7),Z5681,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),Z6684,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4074,Z7475,Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4216 u22 22) u106 106),Z7547,(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z989 20) 24),(R (R Z5288 u22 22) u117 117),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R Z2052 u8 8),(R Z5720 u107 107),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6729 u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R (R Z4434 u32 32) u107 107),Z7799,(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1495,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1495,Z1495⟩,⟨Z2346,(R Z5843 u117 117),Z2346,Z2346⟩,⟨Z3341,(R Z6827 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4695 u117 117),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1759 u106 106),(R Z5486 u91 91),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2613,Z6124,Z2613,Z2613⟩,⟨Z3620,Z6969,Z3620,Z3620⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R Z5052 u117 117),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨Z1893,(R (R Z5609 u32 32) u106 106),Z1893,Z1893⟩,⟨(R u62 Z2780 62),Z6428,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3826,(R Z7250 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4262 u32 32) u90 90),Z7603,(R u1 Z37 1)⟩,⟨Z1119,(R (R Z5319 u90 90) u91 91),Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R Z5748 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,(R (R Z6754 u28 28) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z362 71),(R Z4499 u117 117),Z7833,(R u71 Z362 71)⟩,⟨Z1581,(R Z5419 u91 91),Z1581,Z1581⟩,⟨Z2454,(R Z5964 u68 68),Z2454,Z2454⟩,⟨Z3390,(R Z6856 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z646,(R Z4944 u90 90),Z646,Z646⟩,⟨(R Z1813 u107 107),(R Z5515 u32 32),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2655,Z6212,Z2655,Z2655⟩,⟨Z3672,(R Z7072 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5213 u22 22) u91 91) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1945 u46 46),(R Z5630 u32 32),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6542 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3863,Z7307,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4307 u90 90),Z7665,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5346 u32 32) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R (R Z5775 u106 106) u117 117),Z2198,Z2198⟩,⟨(R u126 Z3199 126),(R Z6780 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4575 u106 106) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1656 u88 88),(R (R (R Z5439 u32 32) u91 91) u117 117),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2505 u111 111),(R Z6000 u68 68),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3452,(R Z6877 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z684,Z4977,Z684,Z684⟩,⟨Z1829,(R (R Z5547 u106 106) u117 117),Z1829,Z1829⟩,⟨(R u20 Z2675 20),Z6276,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3729,(R Z7130 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5239 u22 22) u32 32),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1966,(R Z5665 u106 106),Z1966,Z1966⟩,⟨(R u57 Z2946 57),Z6626,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3911 u90 90),(R Z7413 u28 28),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨Z247,(R Z4363 u91 91),(R Z7752 u28 28),Z247⟩,⟨(R Z1364 u28 28),(R Z5366 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2268 u12 12),(R Z5805 u107 107),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3303 126),(R Z6804 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4622,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5462 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2584,Z6032,Z2584,Z2584⟩,⟨Z3568,Z6900,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z716 7),(R Z5022 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1850,Z5579,Z1850,Z1850⟩,⟨(R Z2716 u84 84),Z6380,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3775,Z7173,Z3775,Z3775⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z5264 u22 22) u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z5688,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u121 Z2962 121),Z6709,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4095,Z7488,Z4095,Z4095⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4116,(R Z7522 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5272 u22 22) u106 106),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2013 71),Z5696,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6715 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z287,(R Z4387 u107 107),(R Z7762 u28 28),Z287⟩,⟨Z1458,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1458,Z1458⟩,⟨(R (R Z2289 u106 106) u107 107),Z5818,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3319,(R Z6811 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z573 76),Z4644,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1724,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1724,Z1724⟩,⟨Z2590,Z6052,Z2590,Z2590⟩,⟨Z3575,Z6920,Z3575,Z3575⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5030,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1861,(R Z5592 u32 32),Z1861,Z1861⟩,⟨Z2729,Z6400,Z2729,Z2729⟩,⟨Z3783,Z7197,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4228 u22 22),Z7560,(R u65 Z26 65)⟩,⟨Z1051,(R Z5296 u22 22),Z1051,Z1051⟩,⟨Z2069,Z5727,Z2069,Z2069⟩,⟨(R u121 Z3046 121),(R (R Z6738 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4453 u32 32) u117 117),Z7810,(R u71 Z322 71)⟩,⟨(R u126 Z1530 126),(R (R Z5393 u90 90) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2388 126),(R Z5858 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3359,(R (R Z6843 u28 28) u68 68),Z3359,Z3359⟩⟩,⟨⟨Z599,(R Z4716 u117 117),Z599,Z599⟩,⟨Z1765,(R Z5494 u91 91),Z1765,Z1765⟩,⟨Z2634,Z6172,Z2634,Z2634⟩,⟨Z3645,Z7014,Z3645,Z3645⟩⟩,⟨⟨Z788,(R (R (R Z5199 u22 22) u90 90) u107 107),Z788,Z788⟩,⟨Z1908,(R (R Z5615 u32 32) u106 106),Z1908,Z1908⟩,⟨(R u126 Z2816 126),Z6446,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3831,Z7267,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4275 u90 90) u106 106),Z7612,(R u1 Z42 1)⟩,⟨(R Z1126 u88 88),(R (R Z5325 u90 90) u91 91),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 Z2128 121),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3118,(R Z6760 u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z392 1),Z4524,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1603 u127 127),(R Z5425 u91 91),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5974 u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3424,(R Z6862 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z652,(R Z4955 u91 91),Z652,Z652⟩,⟨Z1818,(R Z5523 u107 107),Z1818,Z1818⟩,⟨Z2661,Z6232,Z2661,Z2661⟩,⟨Z3690,Z7088,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5220 u22 22) u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1951,(R (R Z5639 u32 32) u117 117),Z1951,Z1951⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6572,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,⟨Z3874,(R Z7354 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4321 u91 91),(R Z7737 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1280 121),(R (R Z5353 u90 90) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z5789 u107 107),Z2243,Z2243⟩,⟨(R u126 Z3204 126),(R Z6786 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z450,(R Z4591 u107 107),Z450,Z450⟩,⟨(R u1 Z1666 1),(R Z5447 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z6008 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3470,Z6887,Z3470,Z3470⟩⟩,⟨⟨Z699,(R Z4986 u32 32),Z699,Z699⟩,⟨Z1834,(R (R Z5555 u107 107) u117 117),Z1834,Z1834⟩,⟨(R u20 Z2681 20),Z6316,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3738,Z7145,Z3738,Z3738⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z5245 u22 22) u32 32),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1974,(R Z5672 u107 107),Z1974,Z1974⟩,⟨(R u121 Z2951 121),Z6646,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z3935 u106 106),Z7422,(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4196 u22 22) u91 91),(R Z7527 u28 28),(R u1 Z11 1)⟩,⟨(R u20 Z974 20),(R (R Z5278 u22 22) u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2024 u111 111),(R Z5710 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6719 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z291,(R Z4408 u117 117),Z7772,Z291⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5377 u90 90) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u47 Z2310 47),Z5826,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3324,(R Z6816 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z579 76),(R Z4658 u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1735,(R (R Z5475 u91 91) u107 107),Z1735,Z1735⟩,⟨Z2602,Z6098,Z2602,Z2602⟩,⟨Z3593,Z6937,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z742 71),Z5037,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1868 u68 68),(R (R Z5598 u32 32) u106 106),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2740 u61 61),(R Z6412 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3789,(R Z7217 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4239 u22 22) u117 117),(R Z7589 u28 28),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R Z5305 u22 22),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2078,Z5733,Z2078,Z2078⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6743 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4470,Z7821,(R u71 Z327 71)⟩,⟨(R u126 Z1542 126),(R (R Z5399 u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u63 (R u47 Z2404 47) 63),Z5926,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3376,(R Z6848 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z621,(R (R Z4928 u22 22) u107 107),Z621,Z621⟩,⟨Z1788,(R (R Z5504 u91 91) u117 117),Z1788,Z1788⟩,⟨Z2643,Z6184,Z2643,Z2643⟩,⟨Z3656,Z7046,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5204 u22 22) u90 90) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1922 u117 117),(R (R Z5620 u32 32) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2826 56),Z6468,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3840,Z7283,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4287 u90 90),Z7622,(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R Z5338 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u46 46),(R (R Z5764 u106 106) u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3123,(R Z6771 u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z415 65),Z4547,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1638,(R (R Z5432 u32 32) u91 91),Z1638,Z1638⟩,⟨Z2498,(R Z5982 u68 68),Z2498,Z2498⟩,⟨Z3430,(R Z6867 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z663,(R Z4960 u91 91),Z663,Z663⟩,⟨Z1822,Z5534,Z1822,Z1822⟩,⟨Z2665,Z6248,Z2665,Z2665⟩,⟨Z3708,Z7100,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z843 65),(R Z5228 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1955,(R (R Z5648 u32 32) u117 117),Z1955,Z1955⟩,⟨(R (R u56 Z2899 56) u64 64),Z6593,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,⟨Z3878,Z7372,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4342 u91 91),(R Z7743 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5357 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2248,(R Z5794 u107 107),Z2248,Z2248⟩,⟨(R u126 Z3208 126),(R Z6791 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4602 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5452 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z6013 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩,⟨⟨Z703,Z4996,Z703,Z703⟩,⟨Z1838,Z5564,Z1838,Z1838⟩,⟨(R u20 Z2686 20),Z6350,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3753,Z7153,Z3753,Z3753⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5252 u22 22),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6656,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4055 u22 22),Z7464,(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4208 u22 22),Z7537,(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z982 20) 24),(R (R Z5283 u22 22) u107 107),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u56 Z2042 56),(R Z5717 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3021 57),(R Z6725 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z295,(R Z4423 u32 32),Z7789,Z295⟩,⟨Z1485,(R (R Z5383 u90 90) u107 107),Z1485,Z1485⟩,⟨(R Z2342 u111 111),Z5838,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3335,(R Z6821 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z588 76),Z4668,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1751,(R Z5481 u91 91),Z1751,Z1751⟩,⟨Z2610,Z6112,Z2610,Z2610⟩,⟨Z3610,Z6964,Z3610,Z3610⟩⟩,⟨⟨Z758,Z5045,Z758,Z758⟩,⟨Z1874,(R Z5603 u32 32),Z1874,Z1874⟩,⟨Z2772,Z6422,Z2772,Z2772⟩,⟨Z3806,Z7223,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4248 u22 22),(R Z7593 u28 28),(R u65 Z34 65)⟩,⟨Z1107,(R (R Z5315 u90 90) u91 91),Z1107,Z1107⟩,⟨(R Z2082 u120 120),Z5741,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3103,(R Z6749 u68 68),Z3103,Z3103⟩⟩,⟨⟨(R u71 Z331 71),Z4487,Z7828,(R u71 Z331 71)⟩,⟨(R u63 Z1566 63),(R Z5410 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z5960 u68 68),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3385,(R Z6852 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z632,(R Z4935 u22 22),Z632,Z632⟩,⟨Z1792,(R (R Z5512 u32 32) u107 107),Z1792,Z1792⟩,⟨Z2647,Z6204,Z2647,Z2647⟩,⟨Z3668,Z7059,Z3668,Z3668⟩⟩,⟨⟨Z799,(R (R Z5210 u22 22) u91 91),Z799,Z799⟩,⟨Z1928,(R Z5626 u32 32),Z1928,Z1928⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6492,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3860,Z7295,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4298 u90 90) u117 117),Z7629,(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5343 u32 32) u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2162 u46 46),(R (R Z5770 u106 106) u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3195 126),(R Z6775 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4562 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1653 u88 88),(R (R Z5436 u32 32) u91 91),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2502 u111 111),(R (R Z5992 u28 28) u68 68),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3446,(R Z6872 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z680,(R Z4966 u32 32),Z680,Z680⟩,⟨Z1826,(R Z5544 u106 106),Z1826,Z1826⟩,⟨(R u56 Z2671 56),Z6266,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3715,Z7106,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5236 u22 22) u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1962,(R Z5659 u117 117),Z1962,Z1962⟩,⟨(R u57 Z2940 57),Z6610,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3882,Z7390,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4355 u91 91) u117 117),(R Z7748 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1358,(R (R Z5363 u90 90) u106 106),Z1358,Z1358⟩,⟨Z2256,(R Z5800 u107 107),Z2256,Z2256⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z6799 u68 68),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨Z493,(R Z4614 u107 107),Z493,Z493⟩,⟨(R u65 Z1698 65),(R Z5458 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z6024 u68 68),Z2560,Z2560⟩,⟨Z3563,Z6896,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),Z5010,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1846,Z5570,Z1846,Z1846⟩,⟨Z2706,Z6370,Z2706,Z2706⟩,⟨Z3759,Z7163,Z3759,Z3759⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5261 u22 22),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5683 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z6686,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4079,Z7479,Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4218 u22 22) u107 107),Z7548,(R u65 Z22 65)⟩,⟨Z1023,(R Z5290 u22 22),Z1023,Z1023⟩,⟨Z2057,(R (R Z5721 u107 107) u117 117),Z2057,Z2057⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6731 u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4442 u32 32),Z7801,(R u71 Z318 71)⟩,⟨Z1496,(R (R Z5388 u90 90) u107 107),Z1496,Z1496⟩,⟨(R Z2347 u111 111),Z5845,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3351,(R (R Z6839 u28 28) u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z595 76),(R Z4696 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1760 u106 106),(R Z5488 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2619,Z6148,Z2619,Z2619⟩,⟨Z3633,(R Z6993 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u32 32),(R (R (R Z5193 u22 22) u90 90) u91 91),(R (R (R Z783 u8 8) u12 12) u32 32),(R (R (R Z783 u8 8) u12 12) u32 32)⟩,⟨Z1894,(R (R Z5610 u32 32) u106 106),Z1894,Z1894⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6430,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3827,(R Z7255 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4263 u32 32) u90 90),Z7605,(R u1 Z38 1)⟩,⟨Z1121,(R (R Z5320 u90 90) u91 91),Z1121,Z1121⟩,⟨(R u57 Z2091 57),(R (R Z5753 u106 106) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3114,(R Z6756 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z364 71),Z4506,Z7835,(R u71 Z364 71)⟩,⟨Z1582,(R Z5420 u91 91),Z1582,Z1582⟩,⟨(R u47 Z2459 47),(R Z5966 u68 68),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3412,(R Z6857 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z647,(R Z4950 u90 90),Z647,Z647⟩,⟨Z1814,(R Z5516 u32 32),Z1814,Z1814⟩,⟨Z2656,Z6216,Z2656,Z2656⟩,⟨Z3674,Z7073,Z3674,Z3674⟩⟩,⟨⟨Z804,(R (R Z5214 u22 22) u91 91),Z804,Z804⟩,⟨Z1947,(R Z5632 u32 32),Z1947,Z1947⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6549 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3864,Z7313,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4308 u90 90),Z7671,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1245 57),(R (R Z5347 u32 32) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2204,(R Z5777 u106 106),Z2204,Z2204⟩,⟨(R u126 Z3200 126),(R Z6781 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4582 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1657 u88 88),(R (R Z5441 u32 32) u91 91),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2506,(R Z6001 u68 68),Z2506,Z2506⟩,⟨Z3454,(R Z6879 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z685,(R (R Z4982 u32 32) u107 107),Z685,Z685⟩,⟨Z1830,(R Z5549 u106 106),Z1830,Z1830⟩,⟨(R u20 Z2676 20),Z6286,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3732,(R Z7132 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z859,(R (R Z5240 u22 22) u32 32),Z859,Z859⟩,⟨Z1969,(R Z5666 u106 106),Z1969,Z1969⟩,⟨(R u57 Z2947 57),Z6628,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3915 u91 91),Z7415,(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R Z4364 u91 91),(R Z7753 u28 28),(R (R Z268 u8 8) u22 22)⟩,⟨(R Z1365 u28 28),(R Z5367 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,(R (R Z5807 u107 107) u117 117),Z2285,Z2285⟩,⟨(R u126 Z3306 126),(R Z6806 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4623,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1704 65),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2585,Z6040,Z2585,Z2585⟩,⟨Z3569,Z6901,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z719 7),(R Z5023 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1852,(R Z5582 u117 117),Z1852,Z1852⟩,⟨(R (R Z2717 u84 84) u120 120),Z6382,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3776,Z7174,Z3776,Z3776⟩⟩,⟨⟨Z956,(R Z5266 u22 22),Z956,Z956⟩,⟨(R u7 Z1996 7),(R Z5689 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z6710,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4100,(R Z7491 u28 28),Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4191 u22 22) u90 90),(R Z7523 u28 28),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5273 u22 22) u106 106) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2016 71),(R Z5698 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6716 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z288,Z4394,(R Z7765 u28 28),Z288⟩,⟨Z1461,(R (R Z5374 u90 90) u106 106),Z1461,Z1461⟩,⟨Z2295,(R Z5819 u117 117),Z2295,Z2295⟩,⟨Z3320,(R Z6812 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z575 76),Z4650,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1726,(R (R Z5471 u91 91) u106 106),Z1726,Z1726⟩,⟨Z2596,Z6056,Z2596,Z2596⟩,⟨Z3579,Z6923,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z733 71),(R Z5032 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1865,(R Z5593 u32 32),Z1865,Z1865⟩,⟨Z2732,Z6404,Z2732,Z2732⟩,⟨Z3784,Z7198,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4231 u22 22),Z7562,(R u65 Z27 65)⟩,⟨Z1054,(R (R Z5299 u22 22) u117 117),Z1054,Z1054⟩,⟨Z2071,(R Z5728 u117 117),Z2071,Z2071⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6740 u68 68),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4455 u32 32) u117 117),Z7813,(R u71 Z324 71)⟩,⟨(R u126 Z1535 126),(R Z5395 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2390 126),(R Z5864 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3372,(R (R Z6844 u28 28) u68 68),Z3372,Z3372⟩⟩,⟨⟨Z609,(R (R Z4922 u22 22) u91 91),Z609,Z609⟩,⟨Z1770,(R (R Z5495 u91 91) u117 117),Z1770,Z1770⟩,⟨Z2635,Z6176,Z2635,Z2635⟩,⟨Z3647,Z7037,Z3647,Z3647⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5200 u22 22) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1919,(R (R Z5617 u32 32) u107 107),Z1919,Z1919⟩,⟨(R u126 Z2818 126),Z6448,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3833,Z7268,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4278 u90 90) u107 107),Z7613,(R u1 Z44 1)⟩,⟨Z1127,(R (R Z5327 u32 32) u90 90),Z1127,Z1127⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5759 u106 106) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3119,(R Z6762 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z398 1),Z4527,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5427 u91 91) u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2491,(R Z5976 u68 68),Z2491,Z2491⟩,⟨Z3425,(R Z6863 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z653,(R (R Z4957 u91 91) u107 107),Z653,Z653⟩,⟨Z1819,Z5525,Z1819,Z1819⟩,⟨Z2662,Z6236,Z2662,Z2662⟩,⟨Z3691,Z7090,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5222 u22 22) u32 32),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1952,(R Z5641 u32 32),Z1952,Z1952⟩,⟨(R u56 (R u24 Z2891 24) 56),Z6576,(R u56 (R u24 Z2891 24) 56),(R u56 (R u24 Z2891 24) 56)⟩,⟨Z3875,(R Z7355 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4322 u91 91),(R Z7740 u28 28),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5354 u90 90) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2244,(R Z5790 u107 107),Z2244,Z2244⟩,⟨(R u126 Z3205 126),(R Z6787 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z458,(R Z4594 u107 107),Z458,Z458⟩,⟨(R u1 Z1672 1),(R Z5448 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),(R Z6009 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3471,Z6888,Z3471,Z3471⟩⟩,⟨⟨Z700,(R (R Z4987 u32 32) u117 117),Z700,Z700⟩,⟨Z1835,(R Z5557 u107 107),Z1835,Z1835⟩,⟨(R u56 Z2683 56),Z6328,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3739,Z7147,Z3739,Z3739⟩⟩,⟨⟨(R u20 Z879 20),(R Z5247 u22 22),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1975,(R Z5673 u107 107),Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6648,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3939 u107 107),(R Z7446 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4199 u22 22),(R Z7529 u28 28),(R u1 Z15 1)⟩,⟨(R u24 (R u20 Z976 20) 24),(R (R Z5279 u22 22) u107 107),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z2030,(R Z5712 u106 106),Z2030,Z2030⟩,⟨Z3018,(R (R Z6721 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z292,Z4415,Z7778,Z292⟩,⟨Z1476,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1476,Z1476⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5828 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3326,(R Z6817 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z582 76),(R Z4659 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1741,(R (R Z5476 u91 91) u107 107),Z1741,Z1741⟩,⟨Z2605,Z6100,Z2605,Z2605⟩,⟨Z3594,Z6946,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z745 71),(R Z5038 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1869 u68 68),(R (R Z5599 u32 32) u107 107),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2741 u61 61),Z6416,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3801,Z7219,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4240 u22 22) u117 117),(R Z7590 u28 28),(R u65 Z31 65)⟩,⟨(R Z1073 u117 117),(R (R Z5308 u22 22) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2079 u120 120),Z5736,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6744 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4474 u106 106),Z7822,(R u71 Z328 71)⟩,⟨(R u126 Z1546 126),(R Z5401 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u47 Z2406 47),(R Z5954 u68 68),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3378,(R Z6849 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z625,(R Z4929 u22 22),Z625,Z625⟩,⟨Z1789,(R Z5509 u32 32),Z1789,Z1789⟩,⟨Z2644,Z6188,Z2644,Z2644⟩,⟨Z3661,Z7055,Z3661,Z3661⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5206 u22 22) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1923 u117 117),(R (R (R Z5621 u32 32) u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6472,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3854,Z7289,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4288 u90 90),Z7623,(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R (R Z5340 u32 32) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u46 46),(R Z5766 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6772 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1639,(R (R (R Z5433 u32 32) u91 91) u106 106),Z1639,Z1639⟩,⟨Z2499,(R Z5984 u68 68),Z2499,Z2499⟩,⟨Z3441,(R Z6868 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4961 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1823,Z5535,Z1823,Z1823⟩,⟨Z2666,(R Z6256 u28 28),Z2666,Z2666⟩,⟨Z3710,Z7102,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5231 u22 22) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,Z5655,Z1957,Z1957⟩,⟨(R u57 Z2933 57),Z6596,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3879,Z7375,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4348 u91 91),(R Z7744 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1312 u28 28),(R Z5358 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2250,(R Z5796 u107 107),Z2250,Z2250⟩,⟨(R u126 Z3209 126),(R Z6793 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4603 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u65 Z1692 65),(R (R Z5455 u91 91) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z6014 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,Z6893,Z3517,Z3517⟩⟩,⟨⟨Z704,(R Z4998 u117 117),Z704,Z704⟩,⟨Z1843,Z5566,Z1843,Z1843⟩,⟨Z2694,Z6352,Z2694,Z2694⟩,⟨Z3754,Z7154,Z3754,Z3754⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5253 u22 22),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z5678 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6672,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4056 u22 22),Z7466,(R Z4056 u22 22),(R Z4056 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4212 u22 22),Z7541,(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z983 20) 24),(R Z5285 u22 22),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u56 Z2044 56),(R Z5718 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3022 57),(R Z6726 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,(R (R Z4430 u32 32) u106 106),Z7792,Z296⟩,⟨Z1487,(R (R Z5384 u90 90) u107 107),Z1487,Z1487⟩,⟨(R Z2344 u111 111),(R Z5839 u117 117),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3337,(R Z6822 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z591 76),(R Z4679 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1754,(R Z5482 u91 91),Z1754,Z1754⟩,⟨Z2611,Z6118,Z2611,Z2611⟩,⟨Z3611,Z6965,Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u32 32),(R Z5047 u117 117),(R (R (R Z779 u8 8) u12 12) u32 32),(R (R (R Z779 u8 8) u12 12) u32 32)⟩,⟨Z1879,(R (R Z5604 u32 32) u117 117),Z1879,Z1879⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6424,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3808,Z7226,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z35,(R Z4259 u90 90),(R Z7595 u28 28),Z35⟩,⟨Z1108,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1108,Z1108⟩,⟨Z2083,(R Z5743 u117 117),Z2083,Z2083⟩,⟨Z3105,(R Z6750 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z332 71),Z4490,Z7829,(R u71 Z332 71)⟩,⟨(R u63 Z1572 63),(R (R Z5413 u90 90) u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 (R u47 Z2418 47) 63),(R Z5961 u68 68),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3386,(R Z6854 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z635,(R (R Z4939 u32 32) u90 90),Z635,Z635⟩,⟨Z1794,(R Z5513 u32 32),Z1794,Z1794⟩,⟨Z2649,Z6206,Z2649,Z2649⟩,⟨Z3670,Z7061,Z3670,Z3670⟩⟩,⟨⟨Z800,(R (R Z5211 u22 22) u91 91),Z800,Z800⟩,⟨Z1931,(R Z5627 u32 32),Z1931,Z1931⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6536 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3861,Z7298,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4299 u90 90) u117 117),Z7632,Z88⟩,⟨Z1235,(R (R Z5344 u32 32) u90 90),Z1235,Z1235⟩,⟨(R u47 Z2194 47),(R Z5772 u106 106),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u126 Z3197 126),(R Z6777 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4566 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1654 u88 88),(R (R Z5437 u32 32) u91 91),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2503 u111 111),(R Z5996 u68 68),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3447,(R Z6874 u68 68),Z3447,Z3447⟩⟩,⟨⟨Z681,Z4972,Z681,Z681⟩,⟨Z1827,(R Z5545 u106 106),Z1827,Z1827⟩,⟨(R u56 Z2672 56),Z6268,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3725,(R Z7128 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5237 u22 22) u32 32) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1963,Z5661,Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z6622,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3883,Z7398,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4356 u91 91) u117 117),(R Z7749 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1361,(R (R Z5364 u90 90) u107 107),Z1361,Z1361⟩,⟨Z2259,(R Z5802 u107 107),Z2259,Z2259⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6801 u68 68),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,(R Z4615 u107 107),Z512,Z512⟩,⟨(R u65 Z1700 65),(R Z5459 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R Z6026 u68 68),Z2581,Z2581⟩,⟨Z3564,Z6897,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5017 u106 106) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1847,Z5575,Z1847,Z1847⟩,⟨(R (R Z2714 u84 84) u120 120),Z6374,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3762,Z7165,Z3762,Z3762⟩⟩,⟨⟨Z917,(R Z5262 u22 22),Z917,Z917⟩,⟨(R u47 (R u7 Z1992 7) 47),Z5685,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u121 Z2960 121),Z6688,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4086 u107 107),Z7481,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4220 u22 22) u107 107),Z7550,(R u65 Z23 65)⟩,⟨(R (R Z1044 u22 22) u23 23),(R Z5292 u22 22),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨Z2058,(R Z5723 u107 107),Z2058,Z2058⟩,⟨(R u57 Z3032 57),(R Z6733 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4443 u32 32),Z7803,(R u71 Z319 71)⟩,⟨Z1497,(R Z5390 u90 90),Z1497,Z1497⟩,⟨(R u126 Z2377 126),(R Z5848 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,(R (R Z6840 u28 28) u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4703,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1762 u106 106),(R Z5489 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2620,Z6162,Z2620,Z2620⟩,⟨Z3635,(R Z6994 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z5195 u22 22) u32 32) u90 90),(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨Z1897,(R (R Z5611 u32 32) u106 106),Z1897,Z1897⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6432,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3828,(R Z7256 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4266 u90 90),Z7607,(R u1 Z39 1)⟩,⟨(R Z1123 u88 88),(R (R Z5321 u90 90) u91 91),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u57 Z2093 57),(R (R Z5754 u106 106) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3115,(R Z6757 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z369 71),(R Z4514 u106 106),Z7844,(R u71 Z369 71)⟩,⟨(R Z1600 u91 91),(R (R Z5421 u91 91) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u47 Z2461 47),(R Z5968 u68 68),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3413,(R Z6858 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z649,(R Z4952 u91 91),Z649,Z649⟩,⟨(R Z1815 u107 107),(R (R Z5517 u32 32) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,Z6218,Z2658,Z2658⟩,⟨Z3675,Z7075,Z3675,Z3675⟩⟩,⟨⟨Z808,(R (R Z5215 u22 22) u91 91),Z808,Z808⟩,⟨(R Z1948 u46 46),(R Z5633 u32 32),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 (R u24 Z2882 24) 56),(R Z6550 u28 28),(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩,⟨Z3866,(R Z7322 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4316 u91 91),(R Z7733 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5348 u32 32) u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2207 47),(R (R Z5779 u106 106) u117 117),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u126 Z3201 126),(R (R Z6783 u28 28) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z436,(R Z4583 u106 106),Z436,Z436⟩,⟨(R Z1658 u88 88),(R Z5443 u91 91),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2507,(R Z6002 u68 68),Z2507,Z2507⟩,⟨Z3456,(R Z6880 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z686,(R Z4983 u32 32),Z686,Z686⟩,⟨Z1831,(R Z5551 u107 107),Z1831,Z1831⟩,⟨(R u56 Z2677 56),Z6292,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3733,(R Z7135 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z864,(R (R Z5241 u22 22) u32 32),Z864,Z864⟩,⟨Z1971,(R Z5667 u106 106),Z1971,Z1971⟩,⟨(R (R u57 Z2948 57) u61 61),Z6632,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3919,Z7416,Z3919,Z3919⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4379,(R Z7754 u28 28),(R Z269 u8 8)⟩,⟨(R u76 Z1439 76),(R Z5368 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2286 76),(R Z5809 u107 107),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6808 u28 28) u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z519,Z4624,Z519,Z519⟩,⟨Z1706,(R (R Z5466 u91 91) u106 106),Z1706,Z1706⟩,⟨Z2586,Z6044,Z2586,Z2586⟩,⟨Z3570,Z6904,Z3570,Z3570⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z5024 u107 107),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1855,(R (R Z5588 u32 32) u106 106),Z1855,Z1855⟩,⟨(R (R Z2718 u84 84) u120 120),Z6386,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3778,Z7189,Z3778,Z3778⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5268 u22 22) u106 106) u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u47 (R u7 Z1997 7) 47),Z5691,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u121 Z2964 121),Z6712,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4103,Z7494,Z4103,Z4103⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4192 u22 22) u90 90),(R Z7524 u28 28),(R u1 Z6 1)⟩,⟨(R u24 (R u20 Z971 20) 24),(R (R Z5275 u22 22) u106 106),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u71 Z2019 71),Z5700,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6717 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z289,Z4400,Z7769,Z289⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5375 u90 90) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u47 Z2306 47),Z5821,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3322,(R Z6813 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z576 76),Z4654,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1729,(R (R Z5473 u91 91) u107 107),Z1729,Z1729⟩,⟨Z2598,Z6068,Z2598,Z2598⟩,⟨Z3589,Z6931,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1866 u68 68),(R (R Z5594 u32 32) u117 117),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2735,(R Z6409 u28 28),Z2735,Z2735⟩,⟨Z3786,(R Z7205 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4235 u22 22),(R Z7568 u28 28),(R u65 Z28 65)⟩,⟨Z1060,(R Z5301 u22 22),Z1060,Z1060⟩,⟨Z2074,Z5730,Z2074,Z2074⟩,⟨Z3071,(R Z6741 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),(R Z4462 u32 32),Z7814,(R u71 Z325 71)⟩,⟨(R u126 Z1536 126),(R Z5397 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2394 126),(R Z5874 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3373,(R (R Z6846 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z615,(R (R Z4924 u22 22) u32 32),Z615,Z615⟩,⟨Z1773,(R Z5497 u91 91),Z1773,Z1773⟩,⟨Z2638,Z6180,Z2638,Z2638⟩,⟨Z3651,Z7040,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5201 u22 22) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1920 u117 117),(R (R Z5618 u32 32) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6456 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3835,Z7273,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4279 u90 90) u107 107),Z7614,(R u1 Z45 1)⟩,⟨(R Z1128 u88 88),(R Z5333 u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2145,(R Z5761 u106 106),Z2145,Z2145⟩,⟨Z3120,(R Z6764 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z404 1),Z4530,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5429 u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2495,(R Z5978 u68 68),Z2495,Z2495⟩,⟨Z3427,(R Z6864 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z654,(R Z4958 u91 91),Z654,Z654⟩,⟨Z1820,Z5526,Z1820,Z1820⟩,⟨Z2663,Z6240,Z2663,Z2663⟩,⟨Z3696,(R Z7097 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5225 u22 22) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1953,(R (R Z5643 u32 32) u117 117),Z1953,Z1953⟩,⟨(R u56 (R u24 Z2894 24) 56),Z6580,(R u56 (R u24 Z2894 24) 56),(R u56 (R u24 Z2894 24) 56)⟩,⟨Z3876,Z7368,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z194,(R Z4323 u91 91),(R Z7741 u28 28),Z194⟩,⟨Z1296,(R Z5355 u90 90),Z1296,Z1296⟩,⟨Z2245,(R Z5791 u107 107),Z2245,Z2245⟩,⟨(R u126 Z3206 126),(R Z6788 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z459,(R Z4595 u107 107),Z459,Z459⟩,⟨(R u1 Z1674 1),(R Z5449 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2522 57),(R Z6010 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3472,Z6889,Z3472,Z3472⟩⟩,⟨⟨Z701,(R Z4989 u32 32),Z701,Z701⟩,⟨Z1836,Z5559,Z1836,Z1836⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6342,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3741,Z7148,Z3741,Z3741⟩⟩,⟨⟨Z897,(R (R Z5249 u22 22) u107 107),Z897,Z897⟩,⟨Z1976,(R Z5674 u107 107),Z1976,Z1976⟩,⟨(R u121 Z2953 121),Z6650,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3947,Z7456,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4200 u22 22),(R Z7530 u28 28),(R u1 Z16 1)⟩,⟨(R u24 (R u20 Z977 20) 24),(R (R Z5280 u22 22) u107 107),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R u56 Z2033 56),(R (R Z5713 u106 106) u117 117),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6723 u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z293,Z4416,Z7785,Z293⟩,⟨Z1481,(R (R Z5380 u90 90) u106 106),Z1481,Z1481⟩,⟨Z2330,Z5830,Z2330,Z2330⟩,⟨Z3328,(R (R Z6819 u28 28) u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z584 76),Z4666,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1744,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1744,Z1744⟩,⟨Z2607,Z6102,Z2607,Z2607⟩,⟨Z3595,(R Z6961 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z748 71),Z5040,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1870 u68 68),(R Z5601 u32 32),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2743 u61 61),Z6418,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3803,Z7220,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4246 u22 22),(R Z7591 u28 28),(R u65 Z32 65)⟩,⟨(R Z1074 u117 117),(R (R Z5313 u90 90) u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2080 u120 120),Z5738,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6746 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4478 u107 107),Z7823,(R u71 Z329 71)⟩,⟨(R Z1547 u90 90),(R (R Z5404 u90 90) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z5956 u68 68),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3382,(R Z6850 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z628,(R Z4930 u22 22),Z628,Z628⟩,⟨Z1790,(R Z5510 u32 32),Z1790,Z1790⟩,⟨Z2645,Z6200,Z2645,Z2645⟩,⟨Z3663,Z7056,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5208 u22 22) u91 91),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1924,(R (R Z5623 u32 32) u107 107),Z1924,Z1924⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6476,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3858,Z7292,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4291 u90 90),Z7625,(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),(R (R Z5341 u32 32) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2160,(R Z5768 u106 106),Z2160,Z2160⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6773 u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4554 u106 106) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1644,(R (R (R Z5434 u32 32) u91 91) u107 107),Z1644,Z1644⟩,⟨Z2500,(R (R Z5989 u28 28) u68 68),Z2500,Z2500⟩,⟨Z3443,(R Z6869 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4962 u91 91) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1824,(R Z5538 u117 117),Z1824,Z1824⟩,⟨(R u56 Z2667 56),Z6260,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3712,Z7103,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z847 65),(R Z5233 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1960,Z5657,Z1960,Z1960⟩,⟨(R u57 Z2935 57),Z6600,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3880,Z7379,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4351 u91 91),(R Z7746 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5359 u90 90) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2253,(R Z5797 u107 107),Z2253,Z2253⟩,⟨(R u126 Z3210 126),(R (R Z6796 u28 28) u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4606 u107 107) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1694 65),(R Z5456 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z6016 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,Z6894,Z3519,Z3519⟩⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨Z1844,Z5567,Z1844,Z1844⟩,⟨Z2695,Z6356,Z2695,Z2695⟩,⟨Z3756,Z7156,Z3756,Z3756⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5254 u22 22) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u47 (R u7 Z1986 7) 47),Z5680,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u121 Z2957 121),Z6682,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4067,Z7470,Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4215 u22 22) u106 106),Z7544,(R u65 Z20 65)⟩,⟨(R u20 Z986 20),(R Z5286 u22 22),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u56 Z2047 56),(R Z5719 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6727 u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z298,(R (R Z4433 u32 32) u107 107),Z7798,Z298⟩,⟨Z1490,(R (R Z5385 u90 90) u107 107),Z1490,Z1490⟩,⟨(R Z2345 u111 111),Z5841,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3339,(R Z6824 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4688,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1757,(R (R Z5484 u91 91) u117 117),Z1757,Z1757⟩,⟨Z2612,Z6120,Z2612,Z2612⟩,⟨Z3613,Z6967,Z3613,Z3613⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z5049,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1885,(R (R (R Z5608 u32 32) u106 106) u107 107),Z1885,Z1885⟩,⟨(R u62 Z2777 62),Z6426,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3823,(R Z7248 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4261 u32 32) u90 90),(R Z7596 u28 28),(R u1 Z36 1)⟩,⟨Z1109,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1109,Z1109⟩,⟨(R u57 Z2086 57),Z5745,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3106,(R Z6751 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z333 71),Z4494,Z7832,(R u71 Z333 71)⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R Z5418 u32 32) u91 91),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R u47 Z2423 47),(R Z5962 u68 68),(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3388,(R Z6855 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z641,(R (R Z4943 u90 90) u107 107),Z641,Z641⟩,⟨Z1797,(R Z5514 u32 32),Z1797,Z1797⟩,⟨Z2651,Z6208,Z2651,Z2651⟩,⟨Z3671,Z7070,Z3671,Z3671⟩⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5212 u22 22) u91 91) u106 106),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1937,(R (R Z5628 u32 32) u117 117),Z1937,Z1937⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6538 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3862,Z7302,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4300 u90 90) u117 117),(R Z7646 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5345 u32 32) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2196 47),(R Z5774 u106 106),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u126 Z3198 126),(R Z6779 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4571 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1655,(R (R Z5438 u32 32) u91 91),Z1655,Z1655⟩,⟨(R Z2504 u111 111),(R Z5998 u68 68),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3449,(R Z6876 u68 68),Z3449,Z3449⟩⟩,⟨⟨Z683,Z4973,Z683,Z683⟩,⟨Z1828,(R Z5546 u106 106),Z1828,Z1828⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6272,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3727,(R Z7129 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1965,(R (R Z5663 u106 106) u107 107),Z1965,Z1965⟩,⟨(R u57 Z2945 57),Z6624,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3884,Z7409,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4362 u91 91),(R Z7750 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5365 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2267 u12 12),(R (R Z5803 u107 107) u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3302 126),(R Z6802 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4616 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1701 65),(R (R Z5460 u91 91) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2582,(R Z6028 u68 68),Z2582,Z2582⟩,⟨Z3566,Z6899,Z3566,Z3566⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z5019 u106 106),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1849,(R Z5577 u117 117),Z1849,Z1849⟩,⟨(R (R Z2715 u84 84) u120 120),Z6376,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3763,Z7166,Z3763,Z3763⟩⟩,⟨⟨(R u20 Z926 20),(R Z5263 u22 22),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1993 7),Z5687,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6694,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4087 u107 107),Z7482,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4223 u22 22),Z7557,(R u65 Z24 65)⟩,⟨(R (R Z1046 u22 22) u23 23),(R Z5293 u22 22),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨Z2061,Z5725,Z2061,Z2061⟩,⟨(R u57 Z3033 57),(R Z6734 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4450 u32 32),Z7806,(R u71 Z320 71)⟩,⟨Z1498,(R Z5391 u90 90),Z1498,Z1498⟩,⟨(R u126 Z2382 126),(R Z5853 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3353,(R (R Z6841 u28 28) u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4704,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1763 u106 106),(R (R Z5490 u91 91) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2623,Z6164,Z2623,Z2623⟩,⟨Z3642,(R Z6995 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5196 u22 22) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1899,(R (R Z5612 u32 32) u106 106),Z1899,Z1899⟩,⟨(R u62 Z2789 62),Z6442,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3829,Z7258,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4267 u90 90),Z7608,(R u1 Z40 1)⟩,⟨(R Z1124 u88 88),(R (R Z5322 u90 90) u91 91),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u57 Z2095 57),(R (R Z5755 u106 106) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3116,(R Z6758 u68 68),Z3116,Z3116⟩⟩,⟨⟨Z387,(R Z4518 u107 107),Z7845,Z387⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5423 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u47 Z2463 47),(R Z5970 u68 68),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3415,(R Z6859 u68 68),Z3415,Z3415⟩⟩,⟨⟨Z650,(R (R Z4953 u32 32) u91 91),Z650,Z650⟩,⟨(R Z1816 u107 107),(R Z5519 u32 32),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2659,Z6226,Z2659,Z2659⟩,⟨Z3677,Z7082,Z3677,Z3677⟩⟩,⟨⟨Z811,(R (R Z5216 u22 22) u91 91),Z811,Z811⟩,⟨(R Z1949 u46 46),(R (R Z5634 u32 32) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2884 56),(R Z6562 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3868,Z7325,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4318 u32 32) u91 91),(R Z7734 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1250 57),(R (R Z5350 u32 32) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u47 Z2208 47),(R Z5781 u106 106),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u126 Z3202 126),(R Z6784 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z440,(R Z4584 u106 106),Z440,Z440⟩,⟨Z1659,(R (R Z5444 u91 91) u106 106),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z6004 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3458,(R Z6883 u68 68),Z3458,Z3458⟩⟩,⟨⟨Z689,(R Z4984 u32 32),Z689,Z689⟩,⟨Z1832,(R Z5552 u107 107),Z1832,Z1832⟩,⟨(R u56 Z2678 56),Z6300,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3735,(R Z7136 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z5242 u22 22) u32 32),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1972,(R (R Z5668 u106 106) u117 117),Z1972,Z1972⟩,⟨(R u121 Z2949 121),Z6634,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z3923 u32 32),Z7418,(R Z3923 u32 32),(R Z3923 u32 32)⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R Z4383 u106 106),(R Z7759 u28 28),(R (R Z270 u8 8) u22 22)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5369 u90 90) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u76 Z2287 76),(R (R Z5812 u107 107) u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3317,(R Z6809 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z520 76),Z4631,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1712,(R (R Z5467 u91 91) u106 106),Z1712,Z1712⟩,⟨Z2587,Z6049,Z2587,Z2587⟩,⟨Z3572,Z6909,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),(R Z5027 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1856,(R (R Z5589 u32 32) u107 107),Z1856,Z1856⟩,⟨Z2725,Z6394,Z2725,Z2725⟩,⟨Z3780,Z7193,Z3780,Z3780⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5269 u22 22) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2007 71),Z5693,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2965,(R Z6713 u68 68),Z2965,Z2965⟩,⟨(R Z4107 u117 117),Z7496,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32070 ok32070)
