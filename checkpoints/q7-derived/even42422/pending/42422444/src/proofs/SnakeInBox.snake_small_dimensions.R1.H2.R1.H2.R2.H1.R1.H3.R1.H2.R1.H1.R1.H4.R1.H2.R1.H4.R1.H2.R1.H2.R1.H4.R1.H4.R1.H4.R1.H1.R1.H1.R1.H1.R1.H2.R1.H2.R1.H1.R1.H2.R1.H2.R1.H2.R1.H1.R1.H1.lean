import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38993 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 855785094202769428) (lf 57349)) (node (lf 1318945) (lf 1116978477548388380) (lf 1318945) (lf 1318945)) (node (lf 15503777987) (lf 1035940071326974010) (lf 15503777987) (lf 15503777987)) (node (lf 7047274569) (lf 138001997561926) (lf 7047274569) (lf 7047274569))) (node (node (lf 109960357789828) (lf 1116978478823964700) (lf 720660608680460314) (lf 109960357789828)) (node (lf 57727649128485) (lf 119852807700520) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082885) (lf 954875278302806092) (lf 114912724082885) (lf 114912724082885)) (node (lf 1126035161941164210) (lf 7231844327605877866504) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 9731940489) (lf 918834388870463542) (lf 7010555471708161441828) (lf 9731940489)) (node (lf 35737416605737) (lf 8486403088396713525292) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1130525561656688652) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 909801897425715208) (lf 3227913) (lf 3227913))) (node (node (lf 1261056276323008520) (lf 1008926169741606923) (lf 882809992917844030) (lf 1261056276323008520)) (node (lf 4362592303) (lf 119853881704500) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018385) (lf 1130512369127571492) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 882806691430170636) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597573) (lf 3391859) (lf 909808494495481876) (lf 1597573)) (node (lf 1008894837821505680) (lf 8265060165114212745244) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120437257) (lf 1117019159478976570) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630362445917470762) (lf 138004683096168) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 80999653353768227677749252) (lf 123151745089547) (lf 936833390794637338) (lf 80999653353768227677749252)) (node (lf 94569476931722) (lf 1117002666804314152) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 9150621005030519259220) (lf 5302214727) (lf 5302214727)) (node (lf 2023607) (lf 7010510420318724866056) (lf 2023607) (lf 2023607))) (node (node (lf 5570256915) (lf 116553870163979) (lf 828755801064947750) (lf 5570256915)) (node (lf 3557187603) (lf 1008900881645305900) (lf 3557187603) (lf 3557187603)) (node (lf 16577716423) (lf 1130491477466808342) (lf 16577716423) (lf 16577716423)) (node (lf 3408153) (lf 6272559594774731063308) (lf 3408153) (lf 3408153))) (node (node (lf 981871590655615114) (lf 85765799608348) (lf 1044946176573243466) (lf 981871590655615114)) (node (lf 175926222913568) (lf 1116992771199549494) (lf 175926222913568) (lf 175926222913568)) (node (lf 140752589553824) (lf 1130500274902138922) (lf 140752589553824) (lf 140752589553824)) (node (lf 3506497) (lf 5903633724897170210836) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 738672808166719510) (lf 1409392645)) (node (lf 15235113123) (lf 94561490010152) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035269) (lf 1035944469373550656) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040706222) (lf 7010429355525432049672) (lf 16040706222) (lf 16040706222))) (node (node (lf 7527046286980775231620) (lf 954857684640038923) (lf 855785095008075808) (lf 7527046286980775231620)) (node (lf 103915460059277) (lf 126450951569448) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465229) (lf 1130485978969063432) (lf 5436465229) (lf 5436465229)) (node (lf 25502318700) (lf 792708307113869320) (lf 25502318700) (lf 25502318700))) (node (node (lf 3557007381) (lf 116557561364544) (lf 8560145025396877279270) (lf 3557007381)) (node (lf 101717107957911) (lf 116553870164020) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288969) (lf 1130494776270176282) (lf 6510288969) (lf 6510288969)) (node (lf 3277089) (lf 5903651734897633214476) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 8043555121041219354652) (lf 1044939574134636606) (lf 86322065875085)) (node (lf 1613893) (lf 8265060179407863906358) (lf 1613893) (lf 1613893)) (node (lf 129757943185572) (lf 138000521166896) (lf 129757943185572) (lf 129757943185572)) (node (lf 3195211) (lf 1071941383641841684) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 85770967089180) (lf 882787996242837526) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 119852807651368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 9150503904843137646664) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 7674521149379438624776) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 116553870114827) (lf 8191291205416773091360) (lf 1695879)) (node (lf 3154468903) (lf 918828887084318764) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 1130525561388253192) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3187075) (lf 855758701897170952) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488019) (lf 954873081225707592) (lf 936849889374634032) (lf 100615985488019)) (node (lf 16644513974) (lf 981894675969933364) (lf 16644513974) (lf 16644513974)) (node (lf 1126020317460381850) (lf 1130500274231050272) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260715) (lf 720652912099065868) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 7379517370382741323804) (lf 8560226107782356140102) (lf 2080595991)) (node (lf 13490495621) (lf 116553870213178) (lf 13490495621) (lf 13490495621)) (node (lf 128108608413863) (lf 1130514569895690302) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 7674584206371291693076) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548869) (lf 3457387) (lf 1044936278552674324) (lf 548869)) (node (lf 4362346525) (lf 981870486714056732) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453701) (lf 1008922871206674490) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273269289) (lf 1130517869235929162) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 106507) (lf 3489988619) (lf 828753601236353050) (lf 106507)) (node (lf 10920940892388331913224) (lf 109955995140136) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 130306155323589) (lf 9150566957436944203852) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023543) (lf 8560009900915381501960) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 1035927979182309430) (lf 8560081973902582349860) (lf 10805715081)) (node (lf 4362477609) (lf 8486421102795223040044) (lf 4362477609) (lf 4362477609)) (node (lf 12544308436063486623764) (lf 1130491477332590612) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244301) (lf 8560226073697495678984) (lf 3244301) (lf 3244301))) (node (node (lf 50029725442067) (lf 1035951068658057312) (lf 1044939579503476798) (lf 50029725442067)) (node (lf 4228341807) (lf 1117015860944044084) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457315920) (lf 138004682539044) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391803) (lf 101164465717260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3424633) (lf 1044916484390453268) (lf 1597575)) (node (lf 2617548835) (lf 8265096193911231774748) (lf 2617548835) (lf 2617548835)) (node (lf 57730333810761) (lf 981894675969933376) (lf 57730333810761) (lf 57730333810761)) (node (lf 893035) (lf 6051162634893771505672) (lf 893035) (lf 893035))) (node (node (lf 112709673787525) (lf 9329000488) (lf 1071984264998617114) (lf 112709673787525)) (node (lf 26941055131661) (lf 112157300195368) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 9150593986731289870426) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 1071947979906400264) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161191059) (lf 119856096297018) (lf 792724799788285990) (lf 14161191059)) (node (lf 100067571941522) (lf 100059450884148) (lf 100067571941522) (lf 100067571941522)) (node (lf 122059885166742) (lf 1130500273559961622) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162395) (lf 7231790286609372577804) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 954848888546983964) (lf 130855843856464) (lf 18143888236565)) (node (lf 6644342851) (lf 981884780365217846) (lf 6644342851) (lf 6644342851)) (node (lf 1892579) (lf 1130514568553513002) (lf 1892579) (lf 1892579)) (node (lf 3195205) (lf 7305586274501646270484) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 6494019608349008805910) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 918828887084204072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044949476249747652) (lf 1035947767908483136) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315726385) (lf 7674512142180183867400) (lf 7315726385) (lf 7315726385))) (node (node (lf 647215) (lf 94565113888779) (lf 130854233047072) (lf 647215)) (node (lf 103915460010125) (lf 954857684640104492) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 1130494775062216712) (lf 6510223437) (lf 6510223437)) (node (lf 2105581) (lf 882806691161735176) (lf 2105581) (lf 2105581))) (node (node (lf 46732801187861) (lf 123154362794048) (lf 936839987864404006) (lf 46732801187861)) (node (lf 135802102669479) (lf 7114014772) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 1130507970409906202) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162407) (lf 7231817308207136849932) (lf 3162407) (lf 3162407))) (node (node (lf 103914654638221) (lf 85765799706652) (lf 8560181070686570725444) (lf 103914654638221)) (node (lf 11953868501719538221060) (lf 8265096208204882935862) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 138004682637360) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 828750302298767380) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 85765799510027) (lf 8560181045397803286550) (lf 581639)) (node (lf 819750800901554310) (lf 136347495333928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981896882577490058) (lf 954873079279550536) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 679987) (lf 828747002958528520) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 126452897726516) (lf 1044923081460219936) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 94565114003500) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229187940496) (lf 1130485979237498892) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260675) (lf 7453367386077380771848) (lf 3260675) (lf 3260675))) (node (node (lf 2214780949) (lf 1117002668079775816) (lf 8191210149419573297200) (lf 2214780949)) (node (lf 34638576115755) (lf 1117002666804314164) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034719) (lf 1130514567882424352) (lf 53332690034719) (lf 53332690034719)) (node (lf 3457325) (lf 7010501415318493364236) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 8264961085922410414108) (lf 8560226109981379395658) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 7114063930) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941383) (lf 138001460691006) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 7010510426915794632724) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 7674701299961603538964) (lf 286739)) (node (lf 4362346513) (lf 1116978477548437532) (lf 4362346513) (lf 4362346513)) (node (lf 48933703852103) (lf 1008926169741606970) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712016103) (lf 138004682850378) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155211) (lf 4295294987) (lf 936849887898239002) (lf 1155211)) (node (lf 58827831894059) (lf 126450682822696) (lf 58827831894059) (lf 58827831894059)) (node (lf 936861435992506508) (lf 1035940071595622476) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974951) (lf 828752500516749320) (lf 974951) (lf 974951))) (node (node (lf 14027071633) (lf 4295442439) (lf 130854233079844) (lf 14027071633)) (node (lf 97318457409680) (lf 8265096202707324796972) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295908548) (lf 1130500273425743892) (lf 14295908548) (lf 14295908548)) (node (lf 3244303) (lf 130851011231752) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 1117015861950873696) (lf 1044942878038360132) (lf 50031738707987)) (node (lf 12819284126) (lf 100059853570102) (lf 12819284126) (lf 12819284126)) (node (lf 141302345490641) (lf 1130507971215212582) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522875) (lf 8560145011103226118156) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3539321) (lf 6493974572352735019030) (lf 1335443)) (node (lf 11208532131) (lf 8265123215508996046876) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485877768) (lf 1117002666804314176) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 892973) (lf 630578720528236552) (lf 892973) (lf 892973))) (node (node (lf 95118293049477) (lf 94561490010123) (lf 7010510433512864399392) (lf 95118293049477)) (node (lf 59926403915789) (lf 1035944469373550632) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972619) (lf 1117019159479009382) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456441) (lf 7305676339897124077576) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 136347495383047) (lf 891813892429758502) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 954863182198259764) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1108007568218308758) (lf 1130514567211335702) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3375389) (lf 666609716570521612) (lf 3375389) (lf 3375389))) (node (node (lf 10477894764999764770828) (lf 85769020833820) (lf 130857454469224) (lf 10477894764999764770828)) (node (lf 14161584323) (lf 7527172402059630149686) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1130531061228175402) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 5903651739295679725588) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 855785094336987158) (lf 13221568645)) (node (lf 94569074278532) (lf 1035922479140667432) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249747592) (lf 123152416636992) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 202317388120112) (lf 1071938084301602824) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 1302673) (lf 1116987273641295883) (lf 7305793446681575456800) (lf 1302673)) (node (lf 8707655931444491223180) (lf 819749694074175532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 138001058430984) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986733119) (lf 101164197281800) (lf 7986733119) (lf 7986733119))) (node (node (lf 954848892909928580) (lf 126453166161984) (lf 792726998811541546) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 116553870213172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 1130517866014703642) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 693631314334793740) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413228684) (lf 954848888547082268) (lf 936856480538820676) (lf 846764701413228684)) (node (lf 117111747289283) (lf 8265123229802647207990) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400238713586335814) (lf 138002266783818) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3391829) (lf 7674566191972782178324) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 85771235622940) (lf 130851950755862) (lf 1630343)) (node (lf 8486322024707295297670) (lf 954863182198259752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 9150566955237920948296) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 7453178234893030866952) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 9329000500) (lf 7305658340891777351716) (lf 3288473613)) (node (lf 12819226795) (lf 981879282807078956) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 1130494775330652172) (lf 14698586323) (lf 14698586323)) (node (lf 3416479) (lf 8560172030501967134728) (lf 3416479) (lf 3416479))) (node (node (lf 5972959255) (lf 112157300195339) (lf 7674737344151785357360) (lf 5972959255)) (node (lf 1414164371814563866) (lf 1117004865827602484) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321435) (lf 1130531060557086752) (lf 15101321435) (lf 15101321435)) (node (lf 3244337) (lf 828755799320117260) (lf 3244337) (lf 3244337))) (node (node (lf 12819112095) (lf 85766202408988) (lf 130855843070032) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 981894675969933370) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 1130512371275055172) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440993) (lf 6494019607249497178132) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 7674728321559367811092) (lf 1106053)) (node (lf 123705863938193) (lf 8486403079600620503068) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964745) (lf 1035951066443415610) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093896) (lf 138004279394392) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1155085) (lf 112159514787880) (lf 7674728324857902694426) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 981894675969933352) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 8486511196778003169364) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 1071946880394756104) (lf 2040055) (lf 2040055))) (node (node (lf 1543675923) (lf 109955995090955) (lf 891802892078989348) (lf 1543675923)) (node (lf 1466419) (lf 8265123224305089069100) (lf 1466419) (lf 1466419)) (node (lf 14295793812) (lf 1130517865612050452) (lf 14295793812) (lf 14295793812)) (node (lf 3162391) (lf 5682263784414951669772) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 136347495776263) (lf 999907981276201030) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 981884780365168694) (lf 35738356162593) (lf 35738356162593)) (node (lf 140752589668560) (lf 1130517866820010022) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375425) (lf 999876089399148556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3391869) (lf 720658409657204758) (lf 1089541)) (node (lf 11476983971) (lf 8486511165991677591580) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 112157300195392) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906480301) (lf 6051198663690790535176) (lf 15906480301) (lf 15906480301))) (node (node (lf 6346382602072256233604) (lf 94567060209708) (lf 7010555469509138186272) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 119853881704488) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 138002668888144) (lf 16040845519) (lf 16040845519)) (node (lf 140754200477880) (lf 7010555456314998652936) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1946329107) (lf 109960223064128) (lf 999900283486847014) (lf 1946329107)) (node (lf 11437512784544503578662) (lf 1116992771199516724) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 1130531059885998102) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490077) (lf 6051207673089068548108) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305586188) (lf 774704902110019612) (lf 7674737351848366751806) (lf 1279039888305586188)) (node (lf 15235342531) (lf 900819988146356278) (lf 15235342531) (lf 15235342531)) (node (lf 15906709701) (lf 1130512369932877872) (lf 15906709701) (lf 15906709701)) (node (lf 3424585) (lf 7231817312605183361044) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11074183301) (lf 136348502523915) (lf 130854232965142) (lf 11074183301)) (node (lf 56628540153895) (lf 3892740136) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 8043699260418551283784) (lf 58829979639883) (lf 58829979639883)) (node (lf 974965) (lf 828744803935240200) (lf 974965) (lf 974965))) (node (node (lf 1433739) (lf 9328607284) (lf 8560181050895361425440) (lf 1433739)) (node (lf 1433647) (lf 819749697295401004) (lf 1433647) (lf 1433647)) (node (lf 114912724066449) (lf 1130512367248523272) (lf 114912724066449) (lf 114912724066449)) (node (lf 25636356158) (lf 7231979435594699227144) (lf 25636356158) (lf 25636356158))) (node (node (lf 116558702747780) (lf 136347495432203) (lf 1071961176327831594) (lf 116558702747780)) (node (lf 9076653869361651826838) (lf 7114063924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 138004682457114) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457321) (lf 7010483400919983849484) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 85769020932124) (lf 1044942872669519940) (lf 2214846491)) (node (lf 13758963909) (lf 9150593966940080570422) (lf 13758963909) (lf 13758963909)) (node (lf 135805726957799) (lf 16846274744) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359067) (lf 1071944682176774164) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605864921497911300) (lf 1008892084880637963) (lf 7231844337501482516506) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 4295442472) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 1117002666804592712) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056371) (lf 6125039683181291503624) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 100059450884103) (lf 828755800930730020) (lf 5435957257)) (node (lf 16040583343) (lf 1116987273641459756) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 1130512367516958732) (lf 1728707) (lf 1728707)) (node (lf 3547567) (lf 8191246156226359771144) (lf 3547567) (lf 3547567))) (node (node (lf 5972860937) (lf 1008922873824018516) (lf 8560226095687728234544) (lf 5972860937)) (node (lf 1564735) (lf 116555346772020) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 1130496975964553252) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 7010555458514021908492) (lf 3473717) (lf 3473717))) (node (node (lf 14966579355) (lf 981870486714007580) (lf 130857453813848) (lf 14966579355)) (node (lf 13490512067) (lf 1117002666804314170) (lf 13490512067) (lf 13490512067)) (node (lf 9076870068535266164902) (lf 1130525565414785092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539297) (lf 7010555462912068419604) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 909828289731313684) (lf 90117)) (node (lf 2214846493) (lf 900805692213428252) (lf 2214846493) (lf 2214846493)) (node (lf 15503843527) (lf 112157300195386) (lf 15503843527) (lf 15503843527)) (node (lf 7047274537) (lf 1130525565549002822) (lf 7047274537) (lf 7047274537))) (node (node (lf 109960827576454) (lf 94567060045864) (lf 8191075029336124031002) (lf 109960827576454)) (node (lf 57727112224777) (lf 123151745237032) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323595) (lf 9150539935839179931724) (lf 130306155323595) (lf 130306155323595)) (node (lf 991349) (lf 7305631303900850290696) (lf 991349) (lf 991349))) (node (node (lf 10805715085) (lf 981884783653765174) (lf 7305703376888051138596) (lf 10805715085)) (node (lf 3288703017) (lf 900814490588217388) (lf 3288703017) (lf 3288703017)) (node (lf 48933972369429) (lf 138004682342412) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326217) (lf 8560199052099731406856) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 1008926172627337306) (lf 891817192172601406) (lf 1269787)) (node (lf 4362592287) (lf 1117012562409111604) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018337) (lf 1130514568150859812) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 891813890684928012) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138823) (lf 3252619) (lf 936830092259754004) (lf 1138823)) (node (lf 123156108132496) (lf 918820093004709916) (lf 123156108132496) (lf 123156108132496)) (node (lf 57730333745221) (lf 136347495776314) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630362445917274154) (lf 5460866824533992112136) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 81000833945388945089052676) (lf 126453166161960) (lf 8560226083593100328986) (lf 81000833945388945089052676)) (node (lf 95668988559498) (lf 954875276826345512) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989323) (lf 1117009263874359380) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 7305658325498614562824) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 116557561364538) (lf 828759099599880230) (lf 10134659219)) (node (lf 3959873587) (lf 9150593961442522431532) (lf 3959873587) (lf 3959873587)) (node (lf 14966907031) (lf 1130493676490096662) (lf 14966907031) (lf 14966907031)) (node (lf 3424537) (lf 6493920523659648335884) (lf 3424537) (lf 3424537))) (node (node (lf 981870491076804746) (lf 85766202261532) (lf 114361558040656) (lf 981870491076804746)) (node (lf 1597507) (lf 900819985864589366) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1130507971483648042) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 6493929535256949604372) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 6494001593950499291158) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 94561892663336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 116555346772032) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407076245678) (lf 7231790284410349322248) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253959) (lf 954857688331354156) (lf 936849888300892192) (lf 253959)) (node (lf 103915728511141) (lf 136347495776296) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465225) (lf 1130488177992351752) (lf 5436465225) (lf 5436465225)) (node (lf 2105595) (lf 8560081958509419560968) (lf 2105595) (lf 2105595))) (node (node (lf 5704491029) (lf 119852807749639) (lf 882796792335859750) (lf 5704491029)) (node (lf 105015777091751) (lf 119852807700532) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967257) (lf 1130496975293464602) (lf 8120967257) (lf 8120967257)) (node (lf 3178789) (lf 6272586616372495335436) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186389) (lf 8264916049926136627228) (lf 7674737355146901635140) (lf 103914386186389)) (node (lf 46734412161093) (lf 918834386655871030) (lf 46734412161093) (lf 46734412161093)) (node (lf 127558517031076) (lf 1130525564072607792) (lf 127558517031076) (lf 127558517031076)) (node (lf 3342667) (lf 6125039689778361270292) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 85765396856843) (lf 7674737329858134196246) (lf 73735)) (node (lf 100617059360931) (lf 123151745187880) (lf 100617059360931) (lf 100617059360931)) (node (lf 8043708269824413548682) (lf 8043735289215570313288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 675614716802023432) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 116557561364532) (lf 8560226086891635212320) (lf 1433759)) (node (lf 4228243499) (lf 954857684640153644) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 1130531058946473992) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 8560145008904202862600) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 1008916276754251848) (lf 1044936280431722544) (lf 12282159251)) (node (lf 16644513974) (lf 1008916274136809524) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 138001058627616) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 8191075021639542636556) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 7527091322972686172188) (lf 999907975236354118) (lf 4228112411)) (node (lf 14295867589) (lf 119852807749690) (lf 14295867589) (lf 14295867589)) (node (lf 131407143526599) (lf 936853183950094398) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539291) (lf 738671708655091732) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3506539) (lf 130854232948756) (lf 155659)) (node (lf 6509830173) (lf 1008892084880932892) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964805) (lf 1035944469373550650) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032777) (lf 138002265997386) (lf 8121032777) (lf 8121032777))) (node (node (lf 221195) (lf 9328558120) (lf 765696604954247194) (lf 221195)) (node (lf 1400875) (lf 116553870213160) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 8486511192379956658252) (lf 114912724033677) (lf 114912724033677)) (node (lf 991351) (lf 6125057697579801018376) (lf 991351) (lf 991351))) (node (node (lf 11879456905) (lf 100064887128118) (lf 1071953479343669284) (lf 11879456905)) (node (lf 91880723694654925561987088) (lf 918828889097732140) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308434414017740820) (lf 1130493676355878932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326221) (lf 1071971069650927624) (lf 3326221) (lf 3326221))) (node (node (lf 50031738724379) (lf 1035951068926492768) (lf 130854635896894) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 126450951569460) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315872) (lf 1130496976098770982) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440955) (lf 1044936278015803404) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3449251) (lf 130851816538132) (lf 1204363)) (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 1008916274136809536) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742797) (lf 6272523563778688778248) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293082253) (lf 136348502523944) (lf 738678305724858400) (lf 95118293082253)) (node (lf 24741897609229) (lf 1117004865827602472) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 1117012562409242714) (lf 14966989007) (lf 14966989007)) (node (lf 1693419988130267224) (lf 6494019600652427411464) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10403111059) (lf 123151745236999) (lf 8560081975002093977638) (lf 10403111059)) (node (lf 29140480991253) (lf 100059853537332) (lf 29140480991253) (lf 29140480991253)) (node (lf 135254830104726) (lf 138001058545686) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195163) (lf 7305577262904345001996) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 981870486713860124) (lf 127555697705048) (lf 18143888236557)) (node (lf 5033746499) (lf 1008906378532094006) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 1130517867088445482) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 675621313871790100) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 7305703369191469744150) (lf 9463472261)) (node (lf 10773096719422698307588) (lf 954857684640038952) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 936859236700815496) (lf 119853881704512) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315529777) (lf 666607517547266056) (lf 7315529777) (lf 7315529777))) (node (node (lf 81605370723245044590002182) (lf 94567328989228) (lf 855771896036704288) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 981879282806980652) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448785) (lf 1130496974085505032) (lf 5436448785) (lf 5436448785)) (node (lf 2105533) (lf 891813890416492552) (lf 2105533) (lf 2105533))) (node (node (lf 117108525670547) (lf 123151745286155) (lf 999890383050309670) (lf 117108525670547)) (node (lf 100617327796375) (lf 136347495383092) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 1130511268944838682) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 7305604284502109274124) (lf 3211559) (lf 3211559))) (node (node (lf 103914386137229) (lf 85766202359836) (lf 7674755369545411149892) (lf 103914386137229)) (node (lf 11953868503918762827780) (lf 8486457137089800208438) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 57731273252903) (lf 104465953628222) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 7010483405318030360596) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 85771235573788) (lf 936831191771381782) (lf 1122439)) (node (lf 1035923583015338118) (lf 100059450884136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 9150539933640156676168) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13651122103079349665842) (lf 7010456377123196321800) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1187857) (lf 7113965575) (lf 1071984265401270304) (lf 1187857)) (node (lf 12819243183) (lf 1116987273641410604) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 1130488178260787212) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 7674728314962298044424) (lf 3293443) (lf 3293443))) (node (node (lf 1543675913) (lf 981896878281670732) (lf 8560145030894435418160) (lf 1543675913)) (node (lf 34638576050203) (lf 954875276826345524) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087631) (lf 1130517866417356832) (lf 6376087631) (lf 6376087631)) (node (lf 3522861) (lf 738667310608580620) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 8486322014807327686684) (lf 130855440416842) (lf 6375858207)) (node (lf 1630279) (lf 136347495432250) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 1130525565012131902) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342687) (lf 7674593213570546450452) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 855765298966937620) (lf 548883)) (node (lf 6510092321) (lf 7822320292945868685340) (lf 6510092321) (lf 6510092321)) (node (lf 57729796874311) (lf 1035947767908483130) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 114357061746768) (lf 15638257865) (lf 15638257865))) (node (node (lf 1269899) (lf 9328656424) (lf 101165405241370) (lf 1269899)) (node (lf 58827831861283) (lf 7114063912) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062963875027697804) (lf 1117004865827848268) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974903) (lf 7305649318299359805448) (lf 974903) (lf 974903))) (node (node (lf 14027202705) (lf 9060220986) (lf 855774095059959844) (lf 14027202705)) (node (lf 97318457409680) (lf 8486457131592242069548) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295908500) (lf 138001058529300) (lf 14295908500) (lf 14295908500)) (node (lf 3260687) (lf 8560289124092278980616) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 1117015862219309152) (lf 909835988728627270) (lf 85231410240267290920763402)) (node (lf 12819218590) (lf 900819985864540214) (lf 12819218590) (lf 12819218590)) (node (lf 123710025113761) (lf 1130511269750145062) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277119) (lf 7674728317161321299980) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3187075) (lf 828750302432985110) (lf 1597587)) (node (lf 11476967587) (lf 8486484144393913319452) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527527676485861384) (lf 954875276826345536) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315497005) (lf 5534689829625983565832) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479093893) (lf 94561892663303) (lf 747685504979615776) (lf 112710479093893)) (node (lf 11068532859376786292772) (lf 116555346772008) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 137997837049864) (lf 16040714443) (lf 16040714443)) (node (lf 141303956185273) (lf 765686709349597192) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 136348502523962) (lf 909828290939273254) (lf 14161240211)) (node (lf 1387172460461588500) (lf 981884780365135924) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287332425) (lf 1130517865746268182) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 8191020978444014092300) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305635348) (lf 1116978477548240924) (lf 7305793463174249873470) (lf 1279039888305635348)) (node (lf 15235326147) (lf 7822320307239519846454) (lf 15235326147) (lf 15235326147)) (node (lf 15638225093) (lf 138004682588202) (lf 15638225093) (lf 15638225093)) (node (lf 3260743) (lf 6272586620770541846548) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 9060024331) (lf 936849887629803542) (lf 10000375941)) (node (lf 1368103) (lf 94565113888808) (lf 1368103) (lf 1368103)) (node (lf 1044949476249731208) (lf 1117015860944044096) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 202317387923504) (lf 5903633718300100444168) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1433745) (lf 1116987274916986924) (lf 882793493800976416) (lf 1433745)) (node (lf 8707709976289488486540) (lf 819749694476828716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573325) (lf 1130507969201946632) (lf 123709085573325) (lf 123709085573325)) (node (lf 25636552798) (lf 999900281473581064) (lf 25636552798) (lf 25636552798))) (node (node (lf 116558702747794) (lf 9060565056) (lf 8560081977201117233194) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 119852807749684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 137999044771866) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 1071941383104970764) (lf 3326247) (lf 3326247))) (node (node (lf 846763051944411276) (lf 981870486713958428) (lf 8191291225207982391364) (lf 846763051944411276)) (node (lf 13758931139) (lf 8486484158687564480566) (lf 13758931139) (lf 13758931139)) (node (lf 13208400238713586335782) (lf 138002669437008) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3424597) (lf 720657310145576980) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 954848891969896476) (lf 6272613645666841002010) (lf 1122313)) (node (lf 26940786663461) (lf 1035927976698888232) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 8486511190180933402696) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 7674539163777948139528) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 136348502523956) (lf 8560036937906308562980) (lf 5435957261)) (node (lf 16040452267) (lf 1008900880973955116) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1130496974353940492) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 7453376393276635529224) (lf 3449251) (lf 3449251))) (node (node (lf 5972877321) (lf 112159515033676) (lf 891809489148756016) (lf 5972877321)) (node (lf 1414162721943142426) (lf 981901273039798324) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 130852622082080) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 765688908372852748) (lf 3375413) (lf 3375413))) (node (node (lf 14966595743) (lf 900805692213379100) (lf 8560289163674697580624) (lf 14966595743)) (node (lf 12027736542807803314182) (lf 1008916274136809530) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266394278) (lf 1130514570298343492) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473761) (lf 828755799856988180) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 882786896731209748) (lf 1138821)) (node (lf 88521290514576) (lf 900805694495195164) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729259986953) (lf 123152416636986) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930564976683) (lf 15972868184) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 24740152582149) (lf 116557561364520) (lf 8560172040397571784730) (lf 24740152582149)) (node (lf 96218878664867) (lf 1008916274136809512) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 1008922871877861460) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 6272640657369000624136) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 112155286781963) (lf 936838888352776228) (lf 1812111379)) (node (lf 3691421747) (lf 981879283881033772) (lf 3691421747) (lf 3691421747)) (node (lf 14967005383) (lf 137998642118676) (lf 14967005383) (lf 14967005383)) (node (lf 3227927) (lf 5903624713299868942348) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 136347495776267) (lf 1044943977549987910) (lf 120407060603027)) (node (lf 175926223028272) (lf 1008906378532044854) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709957996704) (lf 137999850078246) (lf 123709957996704) (lf 123709957996704)) (node (lf 3408193) (lf 1044912086343942156) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3416479) (lf 8560009908611962896406) (lf 872488965)) (node (lf 12013854883) (lf 1008892085552283676) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035271) (lf 1117004865827602496) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040902862) (lf 6124985639985762959368) (lf 16040902862) (lf 16040902862))) (node (node (lf 7526974222789667537028) (lf 94562295316491) (lf 792721501253402656) (lf 7526974222789667537028)) (node (lf 103915728511147) (lf 1117012562409111592) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125297862) (lf 16846274677) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905708339384) (lf 7231916385199915925512) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5704425491) (lf 109960491499584) (lf 1044936279760633894) (lf 5704425491)) (node (lf 11437512784544503578646) (lf 4295442484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385289) (lf 138004682424342) (lf 5973385289) (lf 5973385289)) (node (lf 3522845) (lf 6272568601973985820684) (lf 3522845) (lf 3522845))) (node (node (lf 88521223397525) (lf 7379472334386467536924) (lf 891817185730150462) (lf 88521223397525)) (node (lf 14161633475) (lf 9150485880549023481910) (lf 14161633475) (lf 14161633475)) (node (lf 15637979301) (lf 1130514568956166192) (lf 15637979301) (lf 15637979301)) (node (lf 3457353) (lf 7305604288900155785236) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 85771235426332) (lf 855766398478565398) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 4295393320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979607107) (lf 8265060189303468556360) (lf 58829979607107) (lf 58829979607107)) (node (lf 958563) (lf 7010438362724686807048) (lf 958563) (lf 958563))) (node (node (lf 1695883) (lf 4295393291) (lf 7674755349754201849888) (lf 1695883)) (node (lf 3288719403) (lf 9150404810258172526636) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 1130514566271811592) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018081) (lf 7305766411889671651336) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 136348770959424) (lf 882798991359115306) (lf 1237015)) (node (lf 9076653868811560468630) (lf 136347495432244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 1130494776672829472) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522857) (lf 7231844329804901122060) (lf 3522857) (lf 3522857))) (node (node (lf 2214846487) (lf 1116978477548339228) (lf 8560289157077627813956) (lf 2214846487)) (node (lf 112713432342661) (lf 1116992771199942710) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777095) (lf 1130511271360757822) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391835) (lf 6272631656766815633428) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79174032212100) (lf 1008892087766876188) (lf 7305631313796454940698) (lf 79174032212100)) (node (lf 57727649128487) (lf 109955995090984) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124497688531386380) (lf 8043735291414593568844) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859795) (lf 6493974564656153624584) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 100064618299446) (lf 765702102512386084) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 7527172396562072010796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 1130514566540247052) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 8560181037701221892104) (lf 3383707) (lf 3383707))) (node (node (lf 5972959241) (lf 116557561544788) (lf 999895880608448560) (lf 5972959241)) (node (lf 35738356244535) (lf 1117009263874179124) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 1130500274499485732) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 792710506137124876) (lf 3506485) (lf 3506485))) (node (node (lf 12819095703) (lf 1008892084880883740) (lf 12819095703) (lf 12819095703)) (node (lf 13893181639) (lf 954875276826345530) (lf 13893181639) (lf 13893181639)) (node (lf 9076870067985174806694) (lf 138004682801220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359079) (lf 792714904183635988) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 936849887495585812) (lf 155653)) (node (lf 4362346527) (lf 918820090991345692) (lf 4362346527) (lf 4362346527)) (node (lf 8486430125394151096454) (lf 1117004865827602490) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 1130531063107223622) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 109960827576452) (lf 94560953106443) (lf 6493992588950267789338) (lf 109960827576452)) (node (lf 57727649128457) (lf 7114014760) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082829) (lf 8265123241897275113548) (lf 114912724082829) (lf 114912724082829)) (node (lf 958549) (lf 7674566185375712411656) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 7453277329477995986980) (lf 11879456909)) (node (lf 4362477613) (lf 9150485875051465343020) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 1130485979774369812) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 936823495189987336) (lf 3178765) (lf 3178765))) (node (node (lf 32437673631771) (lf 119856096428122) (lf 936853188446388286) (lf 32437673631771)) (node (lf 34638576148527) (lf 1035951066443415604) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 1130517866685792292) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 909828289194442764) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 3375481) (lf 1071971070456234004) (lf 1204359)) (node (lf 123156108116112) (lf 9150503880653881835548) (lf 123156108116112) (lf 123156108116112)) (node (lf 48933166948361) (lf 918844280247222336) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355929156955920744490) (lf 5682227753418909384712) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81000834017446539126980612) (lf 9060565032) (lf 999883785980543002) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 981896874993221672) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8486511200076538052698) (lf 6375989319) (lf 6375989319)) (node (lf 13872496543863466164312) (lf 747672310840082440) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094675) (lf 119855827861562) (lf 7010555472807673069606) (lf 10403094675)) (node (lf 12282388643) (lf 9150620983040286703660) (lf 12282388643) (lf 12282388643)) (node (lf 16577716375) (lf 1130494776001740822) (lf 16577716375) (lf 16577716375)) (node (lf 3490073) (lf 828743704692031500) (lf 3490073) (lf 3490073))) (node (node (lf 981871590588432522) (lf 900805692213231644) (lf 999913478834339920) (lf 981871590588432522)) (node (lf 4765294659) (lf 918834384642506806) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1130511270018580522) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 828744804740546580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 828753600967917590) (lf 4630618117)) (node (lf 1351717) (lf 94562295316520) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 1117009263874179136) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407076245678) (lf 7305577260705321746440) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385055) (lf 981879286095626284) (lf 101165807894560) (lf 385055)) (node (lf 97318390243469) (lf 94562295382060) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1130491476527284232) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056429) (lf 1071953477464621064) (lf 2056429) (lf 2056429))) (node (node (lf 5704687637) (lf 119856096297024) (lf 7674737338654227218470) (lf 5704687637)) (node (lf 105015777091735) (lf 123151745237044) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901705) (lf 1130500273828397082) (lf 8120901705) (lf 8120901705)) (node (lf 3195173) (lf 828747003226963980) (lf 3195173) (lf 3195173))) (node (node (lf 88521223348365) (lf 774704904928591900) (lf 891820484265033796) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 9150503894947532996662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129757540286628) (lf 1130531061630828592) (lf 129757540286628) (lf 129757540286628)) (node (lf 3375437) (lf 6272613642368306118676) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 85771235524636) (lf 891795195497594902) (lf 188423)) (node (lf 127005875298467) (lf 126450682724392) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 8265096218100487585864) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 8559964864919107715080) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 123154362794036) (lf 1071971071261540384) (lf 1695903)) (node (lf 4228243495) (lf 981879282807029804) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 138004682309640) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227907) (lf 1071961174046130184) (lf 3227907) (lf 3227907))) (node (node (lf 12282224791) (lf 1008916277022687304) (lf 130854233178160) (lf 12282224791)) (node (lf 16644513974) (lf 1035937872303685684) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034767) (lf 1130507970812559392) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375405) (lf 6493992581253686394892) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 7822239228152575868956) (lf 1044943972181147718) (lf 6375596059)) (node (lf 13758931077) (lf 123151745286202) (lf 13758931077) (lf 13758931077)) (node (lf 131407143526567) (lf 1130517868430622782) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277151) (lf 6494001592850987663380) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3539307) (lf 7231979442191768993812) (lf 286731)) (node (lf 53328528777233) (lf 1035913683047809052) (lf 53328528777233) (lf 53328528777233)) (node (lf 57729259987013) (lf 116555346772026) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032745) (lf 1130525565817438282) (lf 8121032745) (lf 8121032745))) (node (node (lf 352267) (lf 9328607272) (lf 792718202718519322) (lf 352267)) (node (lf 58827831877675) (lf 119852807749672) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 1008918473831350348) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 6272631650169745866760) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 1116992772206690358) (lf 936849888569327652) (lf 14026940553)) (node (lf 97318457409680) (lf 9150503889449974857772) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308436063486509076) (lf 1130494775867523092) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162383) (lf 999873890375893000) (lf 3162383) (lf 3162383))) (node (node (lf 50029859659795) (lf 123152416636939) (lf 909834889216999492) (lf 50029859659795)) (node (lf 105015575691422) (lf 1117019159478976564) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457250336) (lf 1130500274633703462) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473723) (lf 130854232883212) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3473785) (lf 1071984264595963924) (lf 1335435)) (node (lf 2886000675) (lf 954848890023739420) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 1035937872303685696) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 6493884492663606050824) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479126669) (lf 136347495235595) (lf 6494001599448057430048) (lf 112710479126669)) (node (lf 26941055082509) (lf 981901273039798312) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 9150621011627589025888) (lf 16040730831) (lf 16040730831)) (node (lf 141303956300009) (lf 828755799051681800) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013723795) (lf 7114014731) (lf 855785095410728998) (lf 12013723795)) (node (lf 1387172460461703204) (lf 900819985864507444) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 135254024700054) (lf 1130507970141470742) (lf 135254024700054) (lf 135254024700054)) (node (lf 3244315) (lf 7453151215494289850380) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 1008892084880736284) (lf 15973417048) (lf 15944730714125)) (node (lf 13356277955) (lf 100062672191542) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 138000118513706) (lf 1859747) (lf 1859747)) (node (lf 3162439) (lf 8559964871516177481748) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 792716003695263766) (lf 10000343173)) (node (lf 11611185315) (lf 981879282806915112) (lf 11611185315) (lf 11611185315)) (node (lf 8560226109437932765320) (lf 1117012562409111616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047094321) (lf 8191020976244990836744) (lf 7047094321) (lf 7047094321))) (node (node (lf 1187979) (lf 1116987273641295879) (lf 8560145022098342395936) (lf 1187979)) (node (lf 6936768500368374268044) (lf 94565113954348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223433) (lf 792708309060026376) (lf 6510223433) (lf 6510223433)) (node (lf 1941693) (lf 909828288926007304) (lf 1941693) (lf 1941693))) (node (node (lf 117108525670533) (lf 123154631229504) (lf 1071984265803923494) (lf 117108525670533)) (node (lf 105015642742935) (lf 109955995140148) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 1130512368456482842) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 7453178237092054122508) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 900805692213329948) (lf 909834882774548548) (lf 720662262378037388)) (node (lf 117111478853827) (lf 954863183674900534) (lf 117111478853827) (lf 117111478853827)) (node (lf 56631493189671) (lf 138001461477438) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244369) (lf 7231844334202947633172) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 85766202163207) (lf 999881586957287446) (lf 1237127)) (node (lf 1035927981061849222) (lf 100059853537320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 8265123239698251857992) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 7231817306008113594376) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 9060565044) (lf 6494001601647080685604) (lf 1140957193)) (node (lf 16040468655) (lf 900814488306450476) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1130491476795719692) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 882780299661443080) (lf 3318163) (lf 3318163))) (node (node (lf 5972877333) (lf 1008918473160097803) (lf 7305793455477668479024) (lf 5972877333)) (node (lf 1414164371814629418) (lf 1008918473160097844) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6376087583) (lf 137999447425056) (lf 6376087583) (lf 6376087583)) (node (lf 3178801) (lf 8560027917512914272268) (lf 3178801) (lf 3178801))) (node (node (lf 10805829787) (lf 819740901202378780) (lf 999913472794493008) (lf 10805829787)) (node (lf 56630151028807) (lf 918844280247222330) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 1130531062570352702) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 747678907909849108) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 8560145015501272629268) (lf 548899)) (node (lf 87046201075363972919820304) (lf 8043681221830785957916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453641) (lf 119853881704506) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 1130525566220091472) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1400971) (lf 109960223064104) (lf 1044936278955327514) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 136347495432232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 8265123246295321624660) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798647) (lf 738665111585325064) (lf 7986798647) (lf 7986798647))) (node (node (lf 7674638256168252833928) (lf 4295442443) (lf 8560145024297365651492) (lf 7674638256168252833928)) (node (lf 11879694480) (lf 954857686116761644) (lf 11879694480) (lf 11879694480)) (node (lf 117112082825364) (lf 1130507970007253012) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293455) (lf 1071984263790657544) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 1117019160485757030) (lf 936857586492899398) (lf 85232590831888008332066826)) (node (lf 105015575691422) (lf 918834384642457654) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345490593) (lf 1130512369261789222) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309887) (lf 882782498684698636) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3219847) (lf 7010483406417541988374) (lf 1597603)) (node (lf 12013838499) (lf 981870487788011548) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 981896874993221696) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941709) (lf 5682263782215928414216) (lf 1941709) (lf 1941709))) (node (node (lf 112711552835717) (lf 94567060160556) (lf 8560036935707285307424) (lf 112711552835717)) (node (lf 11068532859376786292748) (lf 1117009263874179112) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972615) (lf 138000521404464) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477928) (lf 1071950178929688584) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 7748434236364146507923) (lf 136347495383051) (lf 936849888703545382) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1008906378532012084) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 137998776336406) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440925) (lf 8559955859918876213260) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305635340) (lf 774704901304713244) (lf 7674728344649111994430) (lf 1279039888305635340)) (node (lf 13624729795) (lf 8265042165009354391606) (lf 13624729795) (lf 13624729795)) (node (lf 15638225061) (lf 1130507971886301232) (lf 15638225061) (lf 15638225061)) (node (lf 3293511) (lf 828747003763834900) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 9060220939) (lf 101165136805910) (lf 11074117765)) (node (lf 56627600613411) (lf 1116987273641295912) (lf 56627600613411) (lf 56627600613411)) (node (lf 1663051) (lf 1117019159478976576) (lf 1663051) (lf 1663051)) (node (lf 202317119488048) (lf 6124994647185017716744) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1695889) (lf 100064618266676) (lf 7674737335355692335136) (lf 1695889)) (node (lf 8707709974640019669132) (lf 7379517379178834346028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 1130511267736879112) (lf 123709085573321) (lf 123709085573321)) (node (lf 25636552766) (lf 1044936277747367944) (lf 25636552766) (lf 25636552766))) (node (node (lf 116558232961156) (lf 7114063883) (lf 1044936280029069354) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 123151745286196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 1130525562596212762) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408169) (lf 6272613637970259607564) (lf 3408169) (lf 3408169))) (node (node (lf 846764701413179532) (lf 1008892084880834588) (lf 8560226106682844512324) (lf 846764701413179532)) (node (lf 14295802051) (lf 9150566945342316298294) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777123) (lf 138003608961118) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490133) (lf 8191075026037589147668) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2751602697) (lf 954848892238331932) (lf 828750302701420570) (lf 2751602697)) (node (lf 22542605918217) (lf 100062672109608) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 9150593976835685220424) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056419) (lf 693629115311538184) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 136347495333899) (lf 1071947981785448484) (lf 2214731785)) (node (lf 12819226791) (lf 1035922479140831276) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1130500272888872972) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 7674737322161552801800) (lf 3482023) (lf 3482023))) (node (node (lf 2214764553) (lf 1117004865827602443) (lf 8191246178216592326704) (lf 2214764553)) (node (lf 12684992669) (lf 1008922871206674484) (lf 12684992669) (lf 12684992669)) (node (lf 15101321423) (lf 138004682506272) (lf 15101321423) (lf 15101321423)) (node (lf 3391797) (lf 8560054939110678544396) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 918820090991296540) (lf 1071984268622495824) (lf 10671579287)) (node (lf 12027736546106405347334) (lf 1035937872303685690) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8781695141208057757862) (lf 1130517868833275972) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490145) (lf 765693306419363860) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 891794095985967124) (lf 1204357)) (node (lf 1008894837821505680) (lf 9150485866255372320796) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933703852101) (lf 1117015860944044090) (lf 48933703852101) (lf 48933703852101)) (node (lf 58830516477995) (lf 16846274648) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 42333143932933) (lf 119856096297000) (lf 891797394520850458) (lf 42333143932933)) (node (lf 783720904639398026) (lf 1035937872303685672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 9150593983432754987092) (lf 5436465223) (lf 5436465223)) (node (lf 2023655) (lf 6494001586253917896712) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 112159514787898) (lf 999889283538681892) (lf 1812127763)) (node (lf 3959857203) (lf 9150566939844758159404) (lf 3959857203) (lf 3959857203)) (node (lf 14967005335) (lf 138004682407956) (lf 14967005335) (lf 14967005335)) (node (lf 3277079) (lf 6051198665889813790732) (lf 3277079) (lf 3277079))) (node (node (lf 711654513434574986) (lf 136348770959466) (lf 130855172767814) (lf 711654513434574986)) (node (lf 175926223028256) (lf 1035927976698921014) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589668512) (lf 1130525563401519142) (lf 140752589668512) (lf 140752589668512)) (node (lf 3440961) (lf 130851279667212) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 6272631657866327261206) (lf 2483101701)) (node (lf 15235080355) (lf 9150593952646429409308) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 981901273039798336) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040902830) (lf 6493920521460625080328) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046280383705464964) (lf 900814492534374444) (lf 8560081971703559094304) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 123152416636968) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 1130480481410842632) (lf 1712209) (lf 1712209)) (node (lf 140754200363192) (lf 7305703361494888349704) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 29139004465171) (lf 112155286831115) (lf 130854233096230) (lf 29139004465171)) (node (lf 11437512780695877238806) (lf 109955995090996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901717) (lf 1130491477735243802) (lf 8120901717) (lf 8120901717)) (node (lf 3178785) (lf 6493929530858903093260) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 7527046286976412385308) (lf 936853182003937342) (lf 88521223397517)) (node (lf 15235375299) (lf 7822338321638029361206) (lf 15235375299) (lf 15235375299)) (node (lf 15906414757) (lf 936845487368699952) (lf 15906414757) (lf 15906414757)) (node (lf 3490121) (lf 7674539170375017906196) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221798021) (lf 774704900767711243) (lf 8560145016600784257046) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 109955995041832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 8486421118188385828936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958515) (lf 7231799291609604079624) (lf 958515) (lf 958515))) (node (node (lf 1302663) (lf 109960491499572) (lf 909815091565248544) (lf 1302663)) (node (lf 3288719399) (lf 94562295431212) (lf 3288719399) (lf 3288719399)) (node (lf 123709085524113) (lf 1130517864806744072) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249009888) (lf 7453340364479616499720) (lf 17249009888) (lf 17249009888))) (node (node (lf 3691241495) (lf 918844284206678088) (lf 936842186887659562) (lf 3691241495)) (node (lf 1515702) (lf 918844280247222324) (lf 1515702) (lf 1515702)) (node (lf 1126021967331868826) (lf 1130496975696117792) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195179) (lf 7305631306099873546252) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 819740897981153308) (lf 936857580050448454) (lf 4228128799)) (node (lf 14295834821) (lf 109955995140154) (lf 14295834821) (lf 14295834821)) (node (lf 131407277777063) (lf 891817187676307518) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440987) (lf 6493992585651732906004) (lf 3440987) (lf 3440987)))) (node (node (node (lf 900799099506311300) (lf 85769020735499) (lf 7453205266386399789082) (lf 900799099506311300)) (node (lf 57727112241161) (lf 112155286781992) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124496039062568972) (lf 8265096220299510841420) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859763) (lf 828750301493461000) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 100064886734902) (lf 8560054952304818077732) (lf 5436088337)) (node (lf 1450033) (lf 7822320301741961707564) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1130517865075179532) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 1071965572092706824) (lf 3178761) (lf 3178761))) (node (node (lf 1261025489326342152) (lf 1117009264881107028) (lf 130853695586352) (lf 1261025489326342152)) (node (lf 4362592315) (lf 1008926169741606964) (lf 4362592315) (lf 4362592315)) (node (lf 1008928926708908190) (lf 138001058660388) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 8560081960708442816524) (lf 3522869) (lf 3522869))) (node (node (lf 14966579351) (lf 1035913683047759900) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 981896874993221690) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 1130514570432561222) (lf 1908841) (lf 1908841)) (node (lf 3408231) (lf 8560081965106489327636) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 101165002588180) (lf 286725)) (node (lf 2214830097) (lf 954848888547180572) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 981901273039798330) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 138004682817606) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1138699) (lf 94567328481320) (lf 738675007189975066) (lf 1138699)) (node (lf 10920940892388331929608) (lf 136347495383080) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 112713566560397) (lf 981896876067078220) (lf 112713566560397) (lf 112713566560397)) (node (lf 958517) (lf 720650713075810312) (lf 958517) (lf 958517))) (node (node (lf 14026940557) (lf 1008906378532012043) (lf 792723700276658212) (lf 14026940557)) (node (lf 35737416572945) (lf 8043699245025388494892) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544308436063486623812) (lf 1130488178797658132) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195149) (lf 8191291192222633558024) (lf 3195149) (lf 3195149))) (node (node (lf 32437539397651) (lf 1117012563684425818) (lf 104465953390654) (lf 32437539397651)) (node (lf 4228341815) (lf 123152416636980) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 1130525563267301412) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359035) (lf 936849886958714892) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3408249) (lf 999880487445659668) (lf 1335431)) (node (lf 1335331) (lf 8043735265026314502172) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 954873077803057216) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 5903588682303826657288) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136398098442) (lf 7113867275) (lf 130852219191322) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 1008918473160097832) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1008926170412744794) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264583272) (lf 8560036922513145774088) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013707411) (lf 119852807700491) (lf 7305703377987562766374) (lf 12013707411)) (node (lf 12282388627) (lf 1116987273641803820) (lf 12282388627) (lf 12282388627)) (node (lf 135254830104774) (lf 1130496975025029142) (lf 135254830104774) (lf 135254830104774)) (node (lf 3522841) (lf 7010429357724455305228) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 918820090991149084) (lf 1044949475108126800) (lf 1286173)) (node (lf 5033730115) (lf 954863182198341686) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 1130512369530224682) (lf 6913024035) (lf 6913024035)) (node (lf 3178821) (lf 7010438369321756573716) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 747680007421476886) (lf 2483200005)) (node (lf 29140078370853) (lf 900814488306286632) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035209) (lf 1008926169741606976) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315726417) (lf 7453151213295266594824) (lf 7315726417) (lf 7315726417))) (node (node (lf 647199) (lf 1008900880973791243) (lf 1044936279357980704) (lf 647199)) (node (lf 103915728511117) (lf 900814488306352172) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448841) (lf 1130493675550572552) (lf 5436448841) (lf 5436448841)) (node (lf 2056381) (lf 855785093397463048) (lf 2056381) (lf 2056381))) (node (node (lf 46731190509573) (lf 123151745286151) (lf 891803991590617126) (lf 46731190509573)) (node (lf 101717107859607) (lf 126450682773556) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 138001058578458) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 7010456379322219577356) (lf 3227941) (lf 3227941))) (node (node (lf 103914654638229) (lf 819740897712701468) (lf 8191246189211708604484) (lf 103914654638229)) (node (lf 11953832472922519257092) (lf 8043735279319965663286) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 129757942939812) (lf 130853695823920) (lf 129757942939812) (lf 129757942939812)) (node (lf 3457357) (lf 6493974571253223391252) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 85765799510023) (lf 8191246163922941165590) (lf 319495)) (node (lf 127005875364007) (lf 7113965608) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300426) (lf 8486457146985404858440) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811059) (lf 5903651732698609958920) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 123154631229492) (lf 999887084515426336) (lf 1695919)) (node (lf 11879702699) (lf 1008900880973905964) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 1130484879725854732) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3252619) (lf 7305793433487435923464) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 1117002667811340360) (lf 855780692129726512) (lf 819742003734659206)) (node (lf 2031801) (lf 109958276907060) (lf 2031801) (lf 2031801)) (node (lf 6510338139) (lf 1130512368859136032) (lf 6510338139) (lf 6510338139)) (node (lf 3391789) (lf 828752500785184780) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 8043600157037493141532) (lf 1071984267951407174) (lf 4228112407)) (node (lf 14295801989) (lf 126450682822714) (lf 14295801989) (lf 14295801989)) (node (lf 127008828350631) (lf 104461457096766) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293535) (lf 828753600833699860) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 7305766418486741418004) (lf 548875)) (node (lf 53330676293661) (lf 85769021030428) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 1117009263874179130) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 1130531063375659082) (lf 7047028777) (lf 7047028777))) (node (node (lf 614411) (lf 9060220968) (lf 891813891624452122) (lf 614411)) (node (lf 32438747488291) (lf 123151745286184) (lf 32438747488291) (lf 32438747488291)) (node (lf 1062963875027697860) (lf 9150593979034708475980) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147447) (lf 6493992579054663139336) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 1116992772475125814) (lf 1044936279626416164) (lf 11879587985)) (node (lf 11879694508) (lf 8043735273822407524396) (lf 11879694508) (lf 11879694508)) (node (lf 117112149942421) (lf 1130496974890811412) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211535) (lf 1044909887320686600) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 123154631311456) (lf 936856486981271620) (lf 50031738740763)) (node (lf 12819284142) (lf 136347495776308) (lf 12819284142) (lf 12819284142)) (node (lf 1585320401054597152) (lf 138001058676774) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506491) (lf 855760900920426508) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3506553) (lf 693636811892932630) (lf 1597579)) (node (lf 6644129827) (lf 9150539909450900865052) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745161) (lf 109958276907072) (lf 57730333745161) (lf 57730333745161)) (node (lf 893005) (lf 7010393326728413020168) (lf 893005) (lf 893005))) (node (node (lf 112711552868493) (lf 136348770959400) (lf 828753601639006240) (lf 112711552868493)) (node (lf 59926672416781) (lf 1008922871206674472) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893198023) (lf 1117015860944126048) (lf 13893198023) (lf 13893198023)) (node (lf 141303956299961) (lf 7010528434717234380808) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161207443) (lf 9329000506) (lf 882806693175001126) (lf 14161207443)) (node (lf 1387172460461703188) (lf 918834384642424884) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 135254830006422) (lf 1130512368188047382) (lf 135254830006422) (lf 135254830006422)) (node (lf 3277083) (lf 7674512144379207122956) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 1035913683047612444) (lf 1044957171689521246) (lf 18143888187405)) (node (lf 13624713411) (lf 1116992771199598646) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1130525563669954602) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 1071939184618553364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 1071953478404145174) (lf 11074084997)) (node (lf 11611185285) (lf 1008900880973791272) (lf 11611185285) (lf 11611185285)) (node (lf 1044945627757707400) (lf 1035951066443415616) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317388120144) (lf 8559955857719852957704) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 1071961175656742944) (lf 1187975)) (node (lf 8707709976289488486564) (lf 1116987273641361452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416017) (lf 1130500272620437512) (lf 5436416017) (lf 5436416017)) (node (lf 140754267504828) (lf 936849886690279432) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 85771907383428) (lf 126452897726528) (lf 828759099868315690) (lf 85771907383428)) (node (lf 135801968320663) (lf 112155286831156) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275482) (lf 1130514567479771162) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 7674539165976971395084) (lf 3260711) (lf 3260711))) (node (node (lf 846764701413228692) (lf 918820090991247388) (lf 8560199085085080240196) (lf 846764701413228692)) (node (lf 13490495683) (lf 9150539923744552026166) (lf 13490495683) (lf 13490495683)) (node (lf 65427854647335) (lf 138001998348358) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 7305631310497920057364) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 85766202163211) (lf 1044917583902081046) (lf 1368199)) (node (lf 1035927981531652230) (lf 900819985864507432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921925) (lf 8486484168583169130568) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 7305604282303086018568) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 7113965579) (lf 828753601907441700) (lf 2214731789)) (node (lf 11745452199) (lf 954857684640202796) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 1130493675819008012) (lf 1745107) (lf 1745107)) (node (lf 3350935) (lf 8191237149027105013768) (lf 3350935) (lf 3350935))) (node (node (lf 2214780937) (lf 1035940073810214988) (lf 882802289893998640) (lf 2214780937)) (node (lf 1414164371814629402) (lf 112157300195380) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393756454942) (lf 1130525562998865952) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211569) (lf 828753600296828940) (lf 3211569) (lf 3211569))) (node (node (lf 10805829783) (lf 9150404801462079504412) (lf 1044949469739286608) (lf 10805829783)) (node (lf 12027628456416746422278) (lf 954873077803057210) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805189808295) (lf 138004682752062) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408225) (lf 8560036929110215540756) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 7453367392674450538516) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 8265042150715703230492) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333745223) (lf 1117012562409111610) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712016073) (lf 138004682899536) (lf 16712016073) (lf 16712016073))) (node (node (lf 1663115) (lf 109960491499560) (lf 855768597501820954) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 954873077803057192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027648652) (lf 9150566961834990714964) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712130791) (lf 8560027915313891016712) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 9328656442) (lf 7674737337554715590692) (lf 1204243)) (node (lf 11879678096) (lf 9150539918246993887276) (lf 11879678096) (lf 11879678096)) (node (lf 117112082825364) (lf 1130512368053829652) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326223) (lf 5534689831825006821388) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 1117019160754192486) (lf 108863999901766) (lf 85232590957989897477251082)) (node (lf 105015575691422) (lf 954863182198292534) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345375905) (lf 1130514568285077542) (lf 141302345375905) (lf 141302345375905)) (node (lf 3350935) (lf 936825694213242892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7674566193072293806102) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 9150566931048665137180) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147973) (lf 1008918473160097856) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941677) (lf 5903624711100845686792) (lf 1941677) (lf 1941677))) (node (node (lf 112711552966797) (lf 94561892663307) (lf 765699903489130528) (lf 112711552966797)) (node (lf 11068532859376786243596) (lf 1008926169741606952) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 138001997799494) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315186360) (lf 828759097586614280) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1220629) (lf 136348770959418) (lf 101166210547750) (lf 1220629)) (node (lf 34638307581975) (lf 100062672109620) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288981) (lf 1130525562327777302) (lf 6510288981) (lf 6510288981)) (node (lf 3473693) (lf 1071938084570038284) (lf 3473693) (lf 3473693))) (node (node (lf 1279038238836817932) (lf 774704901707366428) (lf 882809986475393086) (lf 1279038238836817932)) (node (lf 14161600707) (lf 8486403093894271664182) (lf 14161600707) (lf 14161600707)) (node (lf 15235326117) (lf 1130511270421233712) (lf 15235326117) (lf 15235326117)) (node (lf 3342663) (lf 7010456383720266088468) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 136348770959367) (lf 1044936278686892054) (lf 13221601413)) (node (lf 56628003282983) (lf 100059182432296) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979623499) (lf 136347495776320) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657384043480219696) (lf 6493929528659879837704) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1302667) (lf 3892740107) (lf 891800693055733792) (lf 1302667)) (node (lf 8707709976289488437388) (lf 8043600165833586163756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 891787500862357512) (lf 123709085556937) (lf 123709085556937)) (node (lf 210014640521278) (lf 130854232850440) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 954848892909928580) (lf 136348502523968) (lf 130854233129002) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 126450682822708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1130531060154433562) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424553) (lf 828750301761896460) (lf 3424553) (lf 3424553))) (node (node (lf 1302559) (lf 1035913683047710748) (lf 999906875724726340) (lf 1302559)) (node (lf 117111747322053) (lf 1008906379203444790) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608643271) (lf 15973417077) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539285) (lf 8560009907512451268628) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4899282953) (lf 981870486713761803) (lf 7010483408616565243930) (lf 4899282953)) (node (lf 57727112241189) (lf 1116992771199516712) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 1035937872572366920) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 8559982879317617229832) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 136348770959412) (lf 6494019616045590200356) (lf 3288473609)) (node (lf 16040452263) (lf 94565114052652) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 1130507969470382092) (lf 1794259) (lf 1794259)) (node (lf 3514795) (lf 891787498916200456) (lf 3514795) (lf 3514795))) (node (node (lf 5972959253) (lf 1117004867103031372) (lf 936845485422542896) (lf 5972959253)) (node (lf 12684984476) (lf 1035944469373550644) (lf 12684984476) (lf 12684984476)) (node (lf 15101321375) (lf 1130494776941264932) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 828759097855049740) (lf 3424565) (lf 3424565))) (node (node (lf 12819095707) (lf 954848888547131420) (lf 1044957166320730200) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 109958276907066) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076843046387410583718) (lf 138001863344196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3514795) (lf 828759098391920660) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 7674755343157132083220) (lf 1335429)) (node (lf 123156108132508) (lf 7822338307344378200092) (lf 123156108132508) (lf 123156108132508)) (node (lf 57729796874309) (lf 126450951569466) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630362445917470794) (lf 138004683014238) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 42334217805837) (lf 123154362794024) (lf 909811793030365210) (lf 42334217805837)) (node (lf 95669055742090) (lf 109958276907048) (lf 95669055742090) (lf 95669055742090)) (node (lf 6376005711) (lf 1035944469642133588) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 828753600028393480) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 116557292929082) (lf 1071984265669705764) (lf 3422773267)) (node (lf 3557187619) (lf 8486511174787770613804) (lf 3557187619) (lf 3557187619)) (node (lf 14161600663) (lf 1130488178931875862) (lf 14161600663) (lf 14161600663)) (node (lf 3293463) (lf 6124985642184786214924) (lf 3293463) (lf 3293463))) (node (node (lf 8043492070650799079562) (lf 85765396955164) (lf 936859785516154954) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 100062672142390) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214564843680) (lf 138004682555430) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473729) (lf 1071984264059093004) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 6493992586751244533782) (lf 4630585349)) (node (lf 12013887651) (lf 1116978477548781596) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147913) (lf 1008922871206674496) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407076245678) (lf 828743704423596040) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980976582794) (lf 900814492802809900) (lf 1071953479075233824) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 1117015860944044072) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 1130484879457419272) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056411) (lf 7674638242969750470664) (lf 2056411) (lf 2056411))) (node (node (lf 46731190509587) (lf 116553870213131) (lf 855775194571587622) (lf 46731190509587)) (node (lf 101717107957927) (lf 112155286782004) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 1130493676758532122) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 675616915825278988) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638235) (lf 7822194192156302082076) (lf 999903577189843006) (lf 103914654638235)) (node (lf 8338874188302428700867) (lf 8043699250522946633782) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129757943185604) (lf 1130517867491098672) (lf 129757943185604) (lf 129757943185604)) (node (lf 3162443) (lf 693635712381304852) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7231862348606289805445) (lf 774704907143184412) (lf 7305793441184017317910) (lf 7231862348606289805445)) (node (lf 88859811120685952419553286) (lf 116553870114856) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 918844282260521032) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 7305586267904576503816) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 116557292929076) (lf 936836689329520672) (lf 1433735)) (node (lf 4228259887) (lf 900814488306401324) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322191048) (lf 137997836812296) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162371) (lf 7674701293364533772296) (lf 3162371) (lf 3162371))) (node (node (lf 10256632915856606773254) (lf 918844284475113544) (lf 1071984266072358954) (lf 10256632915856606773254)) (node (lf 16644513974) (lf 954873077803057204) (lf 16644513974) (lf 16644513974)) (node (lf 1126021967331803290) (lf 792721503199559712) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244331) (lf 7674566187574735667212) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 819740898383806492) (lf 8191291226307494019142) (lf 6375612447)) (node (lf 117111478853765) (lf 112155286831162) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805324288199) (lf 1130512370872401982) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473755) (lf 7010501419716539875348) (lf 3473755) (lf 3473755)))) (node (node (node (lf 900799099506311300) (lf 1116978478555529244) (lf 7674566195271317061658) (lf 900799099506311300)) (node (lf 26940786647049) (lf 116553870164008) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124497688531337228) (lf 8486457149184428113996) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1728691) (lf 7010483398720960593928) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 900819990092513334) (lf 828759099465662500) (lf 5436219409)) (node (lf 4362477615) (lf 8265042159511796252716) (lf 4362477615) (lf 4362477615)) (node (lf 14698569875) (lf 137998105247756) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 7674755336560062316552) (lf 3211529) (lf 3211529))) (node (node (lf 1261056276323024916) (lf 1117009265149542484) (lf 1071984266475012144) (lf 1261056276323024916)) (node (lf 4362592311) (lf 1035947767908483124) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130507971080994852) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 855785093665898508) (lf 3359031) (lf 3359031))) (node (node (lf 14966841503) (lf 85769020981276) (lf 14966841503) (lf 14966841503)) (node (lf 15503794375) (lf 1008918473160097850) (lf 15503794375) (lf 15503794375)) (node (lf 8121032807) (lf 1130517868967493702) (lf 8121032807) (lf 8121032807)) (node (lf 3424615) (lf 1071953478269927444) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p38993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ce1c980df25ee05bc93953178e520154960807aa62b20cc3a447298e52035c98b4729919e4c3c95f8d750d8e1b1439482d5262e07ec69d816f02d24c5298bc8cf26024c3a98acd1d19ca01649355313906a1caa394cd03119e4c3c95f8d7501de4b5c1758089054a1afc15c82a31b1200c401a804325f235640d580a10e0a1b84394839301ca07fc0fd846b1c3e34ec708811d0a960652987c6c70d8a0b4c16b809505e24c3a960c0d125814c4616b930f84660a8a918c46d0d7e499424384851c0e37ec70b8069093a0e94204930d1c3e12c42be857f24611eb641987aca61b127403481e52617032c38886e726131ec41f7530781964c163959303906a1c3a980c2eb0725233e4678dd8a5fb1afc978c09303414b3696681ab0122340a467c8cf00d6037c67292db260235d2467d2f125b6233c6e4839301a20c3296dc1f10725233e96d8db3119e0a9c6c482a91a064bc46ba92fd19ca4c0698081fb25fd4c061cb834525ff05bc69d52fd80aa4bee080807aa5f307dc95652f1a5e20e3a97bc17502de347469d92f58246059a978c0d301b24b6c6d988cf05d637241538d890552340c02a80b901c60d1469d805504a200c495692f1038a35d40b792f380f63392978c6c71a3a073c91e816b19c94bbe41986fca5db11b422e52db812a4b6a42fc1ab10bd4bae2428466a5d31bb43a852e7a4ca14c2972c04b00f54b8e42492e19076201296fc34502cd4b763a880cb0dda1c52969c6bf25a54b6e178829ea5b30d141c752d783ae1afc0ec81db1ab234ec062c09325a5030e06280c325ab08b412d5273a4e634ea969c12b03494b4618580cb0eda20cc38652cf8d7e03fc185876d0dc21c34065849b093a4b1a966c1a7035206ac68e8d032597014c05c52c98d7e129425192c79c0e499470852c5a57601ea961c0d101a60e5a467c8cf071d02060358080902f194437ac6f5102d4b060698392a5771b1433a804f00a21712954c68b0daa2c9690286a4919f1b1436186750cda0de470e92a9164a233c2e085bf0d6a388402e8b05085210bc70b921d19c9233e95492bb119e2c9a95dc37925522c9470e86c30cda1ae430883451a764aec5238aed061205c46e48d75257f0bac91952bb9c3a4aec70b8411083a381c6fd8071075a4a9a95dce1d0d8a19d495d8e0700e2488c95385c5257b008401a8250a57710642058ce51bf64ad6028921c919f1afc9548b1d0bfa0de459286770cda18a4467864f10221bec40188450db21b542b1865f0c3e14ac2a581fb02c64ab46ac48cf919e2c1470e86c50d7e12f4208841d0856131c7038dfb19ca2c3493280510926040403f4b2599764ad430b8613164e2c94314869125731b5495bc8450df620de41b86c0a56b1b1436186bf0cea19b42df86b507b20f3c5938b1d11a62c3423484571c214aa693992a8a567042403d52b187ba1442957c4bd091d4ab635f92ab81260692954d2a30d8a19dc33a866d06f24aa42df8e210be614ac29681ff2446385c1c982eb0c9a3722954ccbb0bfa48263459208a54f19dc3368405096a14aa952c3ad0d86488c20284b50b314a8e1a18dd8a4e70d146ec43918cee19b4296438f8722038c1c747858a7e1334305927287af0f5c28846f98df21e12944d2890f0d08ee11d823d0d011bde30a86b48d5314243ea86a90dee20ba950c3c1092d4a7e0c581b2a53b1a2c36b529b904e1dd641d8774a5331fd437b87a107394a5e9268036a52b1bec3cc52938d261b5a948c21307394a3e1ce833b0f321dfe423877ea51b16243bbc7d110761fba379c777073a1bcc3ce528b908a4a264238772a4df0cbc927c6c1249e1dda378c6f1107249ba943c6830d514a1639a87d390561f4a3ecc7d9108e1cc2392c6f70e494a0e42387d8a5031bcc3c1833aa4ff1cd493ec82b0eed49ee12082f3053949e6177829ca4ef18d41f1848ea4eb1b4c3278845108e2042939c6a524e31624274c82910561fc226fc4df01aa13a2937c62f0d8149b600e803307d149ae0359269821601ea933c127029d48b61da922ca4cb025c25783b508d5498e091814ea4bb497478284131ded1af636d86bca4bb497478484171de9498606880d50af9497e34c86baa4bb10a42088efaa4b701c434e8404a4b301ac084807ca4af1ecc92ac80f0e39494e03884af0bbf10142eb85df0d01494606d80e1006d493e415883ca49b08d411b86808a531a742948071095e1012925c6990d69492608481ef0435491e25c80e8a48b19bc33d852aa4871a5c35d52418ace163291fc10903de087291ec109044b01ac03d421f844a034410f523b80d6111c03f52398b2612ac273523780d6042c03f523580d6111403f5233821e0c52918c3ef09a21eb441987caa45f0bb4321522d812e12bc231452f8a5e19c4294522b8b2e1b3a914c5910d9d489e66d854b19c1489629585290d3a488a90dc097075e486a911c4a900e210d41d68404a44307cc2c984ab0af9487e03584a9087a101290ec06b021a110c03e521b8902129c23152198d820e6c41c883b0f35485e34785430d51485631c867724270dd43675211908e20da907c62b08ae188a906c6c10ed2206441f520b88ae154a904c6a7240f1b54902c8252407211c42252018266067a8ffc6830d1e1aa227ac4f309ea00da8fec631060a195a352c6830d4947ee26384cd191d) (ReplayFast.packedGroup 6 0xdf46a483451a3e05b46a9540f84720bbc151540da8162de40a189d8a81705040a28a2ca8131fa437553efa5a64fbaa03c2e904d1501635394038d82209c41d8838a8031de43acc8190eb14ff600e804b03aa068a6b6d3fd1ad94ffe4078712a7fb4ff4690817b19814ff60b98171198935b669a8d6d02de337a9fdc1731aa54fe606880dd266d4fde07180e50c8235629f5d3eb27a64f629facc0d028627fa9f9c2ed27754fc607193ef81ca190469d46a98d0613b429e86a8a7db13a42c553eb871e0d746e653e983fe14aa9f3c68b0d4d1f6e41d87daa7cb19b433b852aa7c718442e053e18876138a9efc2f925ad4efe33686770ac614aa542c30907351e1e3c38a8515260df4100839d277e1e6a9c9c54f0cc21b5a414c82b1051342638a80ca914f35249698d2c914b4afc9874787950a1e1c1be8a928f0f22a436386bf114e1e1c69e92d3274a07dc97c81a11a42342400e81d5114a4bec0b58cc48f0f1e1c45388a511521b1c35f93dd27be04dc0ba93e1068a347c66081f725f2068400e9392a7c32a1453a83230d260cec3c0883b0f120dba9efd3df03f64b4c1a281670246341a9efcd1f274a34129eecd2b25a6351a3e8c83b0fa14efe41d8789277d1e1e54293bf0f0e211c3b98a6702d24f56343831d065d229e6a48d6525a634b445388a502de05a46698d1525e7042c99b48a79aca36d454983051b6a03ec6a492d31a5a076c35f8ab9114e1b1c3628a5325e6368c16982db278a345408c93bf0f221e9442893d4a77f4efc54253d58daa1b64349856b26594bce6a492d3150a22a433c866d05160dc43c887a510a237bc36a82f30d264bcc1ad8a74a7a74f549e953db95d20df457b53d9a7aa2fa29ebcd411a9219e43368d1f06b60cdc5cf93d5870e0df45d6529587364a543c353d386fe2e7a9e8c2990ebe208c3a693cfa68e4f362e4863aa7970c7419653c981260a8414f803101c64ab29e3c1ed262d4b4e0fa92d2a78b024c35f81250382068a9e1c323070e0dba991c10326454f060b7816b1a124c5c67353bf86de0c7453353bd85f24eee2568640908b211c422929ca44f489c66153b98a624ede25c8640a76b12b407453b3897215f29d8c3ab002d4ebe026939ea75b0be49cc8396a7571294251937ea75307ec1a28396a74f0be432053a5824a4be29d1c23104a14b2e06880d725954e869d093a319ce06a467553a3835e06ac68353a19a1234f40d68ceca6f71a1c9bd539f80d601ec06a8640a73b05a465f52df80da07ec96f539b82aa16ec2885397a5ae0be49cb939981ca19029cbd2d705f20e4a9cac4990c814e4e97d81d4a6f70c749bd5373a6e6347c0ec8d20852f0a5c6bcc0cb26061d72677cd7919de33ca9c8c16f1a3d4e3e35f8da924ca369a951c09505e20a8c11392a2a71b1afc233937708da00ec051538b81964e2699792d4a70f208c3a6538581ee03c465e538384e609e46634d79855a0aa46bc470190461c029c0c6bf19b6499466c537f9b2e49946ca532d80ca4cb29bec0ff01954dee196928906dd4de64238786a6ef1afc04b926508ce33e42428dfea6eb03ec07b8cc4a6e7076c0f08d3c99df0a9c6775259809a49629b8c8350e0d4dbe19a92d4a4234ca491f481f8cd61b04908881ea6db4adc36b536b8d064adc94e46fb8df6211436b53699bfe148c70a536799f2148c6805365820e4d8e02a80b8a6c310f4994535f8e964d7641a875ca65f4cbc3a6535b80ce4d1a9acc1d90356032c05193578e1a20cc38253558122012c05c532980da01f4975c6c7009601340e946ef894e4baa376c7b701961bbc38b46e18e921d4437086ed0dfa1ed499446e78dce4d4e38880caa6a3032c38687110dc21b9c37e87b126534ca403c534f81960fc4388934d90461ec29a5c06700d236529a4c22705454d1e116825ca5d7024435f92eaa68b0eac1fb534380620a8a9a0d3171ac14cfe6dd92651b714b4e04992d2a67b4994701533b9a9a49946a7523b809e48ea99cc07b009a013c685476f906a1dba99bc04d00f54cd604b9333894e03a2998c8230e354cbe4118710a65b032c38886e70e36057a995c1e103ca34da994c00907e14c9e045808d1a854c9607f80f719b94c8e04881c525951c664198718a64301bc03d531f85ea01bc1a182688e5f203c397531b81a20e4a979c23905454b5e39488cf1bb149ce2e483f6919f0d0c1c74729a4e6362439492c11b3e233c13a931a919f49cc46786c70d8a4bcc0eb92d71aea4afc98ec2cf26330bc41c952f39b3e4bcc6e482eb263a0e4c4678729057a36cc170808d00ce07fc70f92c901961c44373874d26314c7639492f31b924afc6ba92c101ea4c6e672804b04494bce9398d891b3e08a43948091119e1b1c36282fd059e0bc4151803125f2356404592f3254603ec96d8d74a5e70bc439480910546009c9608499259203a40ff8e1ea5470b7403380cb0e221b9c1c7874d066a096a939c7292582233c15f82c500aa36cc6e4808d05b649cc06e81d703fe07ec0f88e1f1a7635d4964806501f6032c38886e70e9a4a8c6cf92f326334b5419a838ea5e709e497952efa5de1d22951c06f05ea08c49518268a5ef0bd41ab5273871e1ca497b8ce524e635d4960821b038a34746ec816b068a34ea98bc1bd25f94bde9398d750e52015491e52738726037c939931719c9)) (q (ReplayFast.packedGroup 6 0x5256252854b0116018c35f9495097a12b4a4e8da91aba208404b846701ea00ec2369359293f0b64320549d895a526e1798640a92b12942a5808b0e861afc3629495012e12cc233846b006a0e8c1d784970132525ca4c882105e60a8aa4cc08b261b03e420a930ca92f0b6416f80e9054604146d0549580c635a46d48e0901ea0254a0782f329270a8c20a8d9704660b946c19491819609d401e93e58e221c0403c47438e8607cc0f793e4a91f340c3778e16a8d337ac6f28cf70a9651a2410cdaf19e636ac2a586ef1b511d0e3a180f51041523669d8def023a522e1b58198a91335d46f792cd06d60a940cc801105291c5e38b80caa90f34dc2a58d30a90b508c6d3944b1b65520ea3b8deea903387c2a592c78d7e4b1aa3fc6bf1bbe37ac932854b1bc151f69c7854b1b5d358e6b1816f1a5551ee23684668e8750f43a1547981a2038c188547785c636caa3ac66d0cee14c2a39c46b1b511d0e3a180e501c619046e45471835627ca9f7c2e306d6004c00a819908b60a623a1c0e501c619043a15351850a106c97fc06326a11d0e3a1942325ae519497f93ef264e075c07280d700c61afc6f78d591aea50dc0f781f31a76387c08e92c901961c3c388883510461cac3d881990a963844932846b1c0e0e8c1d7946f87de103c6fd52ff8e860394071864125ae1b1ca37942327de1b146f78d591b66519c16782310e86038c06e82691bb20d1c97f546f81ca038c3208def06060c1453c80e501c619049f78743284650daa36ce0709423842a35c70d019551a63778de0a8cf0e641b58adca8cb513416f8da28e87039407186410e85518e1b5858517c951769938d43045a50fa99dc6bf0946129499d4dc59b8a176c6dc544986d630429a4c6bf094612946f092651bbd1d0e9a481fb0e864fc66cf82e51bdd1d0ea24934903de07ec9f893ef03ae038c06b80631b3e35646ba8def1c3e4b2404580cb0e1a20cc3a1945d1b660a8c14f822704660a946c48275007a092aa2ed3ef1ab2022c0eb80632592032c38788350eba1cac07280d101ae1afc1b5822d052a0a949668193032e004c002854b1c224994233846b1c0e11b41d793591bf6340c20786ef261a385a99ed33d1c1951269a481ef01ea35d2a1fd2dd04b94fc60fe9349a7e205bca24943f28aa517470f934927de4fdaa1fd46328c9208607280e3287d19ae41d88210cd5519607280e30c8237baa31c16f01ca038c96d943ea8c30df45355349866e0b949a4545f845a0dac1528294a69307cc08e81d701a2038c031815f0e3a203c3a7934904f20c546b0545d8ac6056c9f2544386fe510aa24c0e301ca5122a2dc6bf17520e1c5f1545980b2053aa2bc36b07155156072945381c61902a28c5c90c89513e6d9941f1b114b9e35f866d0cee023404792e71b51513617182db1b69512e2f68644a89319046cf53ab8d7e4eaaa23c16f1ae951162e4826aa883177432253efa8824fba9a4c0e301ae4b5412d93491ab94cbe997825ea8871afc1be8b98a88307b407280e302de50fe3208d74a87b03440718314a7df038c9f7543b8946032aa1cd3310e594c0e00b80cb26061b8a38ac715052a1d8e3f48762a86f50dc6ac541f8466507aa1bc36b1b651eae41187aaa86b048c96f54338f2e1edaa18c091057a0a7aa17c2ed0c8150b60e29262a6af4d5c065542b80aa0afc1198250a8531c3c065542786d64c160659305032550966d0836b1b69508e04a940ea84350541d0541f812a0ae4150531f84624c7aa0dc0592745344e0b58d12a8331c04384539b821e4e6a9ffc1f726014e6e96986790cda4afc9b1835a9a47023414a41a1a7d6341c0d08d2327354f9e9ff80ca9a474b4c04986c70cf219b436281ed262e2294a0c4d0b8d064f9a3c3d2ad024a07520d0cd0725a61e1ca0d8d232736024c35f81ed034206ec0b58d0aa837341c9f5941b04a24b4c33c866d006208c497c835a9a0b05e40b98d04a83b0c041d0541b81261b1c35f801d00b201540d181a503da0752a0cc35b281e0b4c94ac10f26c51e261be839a8f0f1e1c13f82451a0e024c9cd820103da4ab498b80310f12091ca0b8ae9252a2bdaa0bc6c70d8a0b5c16a93bf85ce0a8a3c4cd0725a62d249df8b5907420df43cd87a310761e943c4885106de502e33186d6a52b0df418e937b06de09fc94a53fb90924f0641d8788a75f1b1c04986bf03424ab409281d501324b4c9e08d0502ea34829cdcd0700e64b4c6b6539181a20c52683d3eb0f0e4e6c6a293fb1a7a341c66182791a8e35041a393909a0f502c683806b009a01ec06993af1ab14feea058d0727f6330ca09c06b009a4aca9fdd39b1a8a4fac3c382791a8e35041a393e9a7f6347a9cdd40b1a0e4e6c979c06b25e54e6e9cd8cc2a7af1e5c385539ba73619b433b82eb072607ec9f4539ba826355ca058d070f0e19dc6a4941726c635049eb8275024634fc02c939aa82f354c3618113021e354469e85a10b0e306c1be8c50a82719b436185fd0d6a0d9c6a3536385d20c52162c091020a0b149b15411a57e3512a05d40b1a7e04dca088cc300d6504c02792fb00f648f49d080d301a2283c4ff839306fa3522a0ac8290f3950460bc8d52a8174fac3c394111a8e502c66182751a820d1c0b58d1ea81704dc33b94130a26502aa09c06b0d8e074c97592faa8234fac5a48b591a8e) (q (ReplayFast.packedGroup 6 0x103c03c4dd5831a36ca410cd93031a20846ea93d1a84636ca410c0970e8603ac07b80ed01f22084151802701d2129c6df943119f937560c6837927e2364c96481e50116018c065870d10661c146ea4df9807602926eac09701161d0c35f8db3053e0a8c1528035046611a46c4846d246200f40528d029b27152c0c68e108ebf12a40c8c66d0cee149a0c7c0d50629063604580630d7e063c0c8818d012e499425994a508d6380c6d783af1bf200fc2078d931c2a1bbc68080ed29560b6417682f71b863674154822d04f20a5403c87010ebd364e045806301f2127432082d905da0bdc17c8dc31b3a37ac13c81e3271506360c8818f0116018c706818d095a364c16c82ed05ee0be41798dc31b3a37ac6d780f7045a09e40f18dd508b24f426eac4ad00c64c326c9d3bb031b0644706808b00c6385407c849b031a039c16c82ed05ee0be41798dc31b3a37ac6d78279045a078c986418d831a1902147c49b00c60eac14749a780c60a3e20a83f0831b06447068e1501b612dc70183ab082a0a3c6f5818d1b5e269c6ea932a934f1d0c1cb8415032238341d5849b00c6364c706849b01f2022c03187b110461c4406582db05c2370c6ce92bf069a35bc0b79486831b1d0c1cb83351c2a03e40458063281e0a8c6ce82270466361c13a803d00f21bf441986df002e06340c489a6851f064425b8e03082a0eac06d849b01f2022c03181e3051e36bc17192ff81961c4441187b11b270fc4373c5c90c790a3e031940f0546367411982e52922361a0c8c28f097a064417982f705da0b6407380d90a96079404586bf288a499423386ef090211ac1d193e528d2018c31d85c90dce365497f8db88dcf018c25286e71b2551a607b80ed19e9364e03187b10e9a0fc42078d931b6e08b413c825ca7cb152c0f2808b00c620846d0938f1b163694076803b094a09e49f2544585e60bdc17682d901ce018c6d48dbb1b2e03dc97fc27925fd4c6e07b84a50b964d4297fc22d0c7617242b5943e851f064417c82d901ce03642a586bf051e51fc6f08de508d60e8ca4c428f83220bdc17682d901ce03642a581e501161afc147931b24ca11ac1d183af279a4bfa9f2c40f27174f9406552ff83ca022c9c58d991b7e37fc6fa827901ee129420792fea7170794045806301f2127ca4c8d951b7208b413c943ea637018c7048dbb1b2e03e424f822d04f24c369e6943e851f064417980df0a96079414741918c8206442a5866d0cee12dc25994a90a6106469dd81909c1f0254151802728890646a55819105c6383c2a581e5031e022c03194871c12047407c849f01961c343878711106620d441187cb0e561d743d8874d03264c3432285c928d237f4a258d97066e08b4130530d9c12127c07c80db01c2035425b8dfd082a4e2c98d82948323152c0f2808b0d7e06449868097096600a42354e0fa776383aa4accfb05a651ce1549466a88b1b1c3628095053e0a8c0748233294d383e036818f261a0b8ca55854b03ca022c0318e0901f2127c065871110461ec43a694450c8a1724a348dfd2896176c6cb8e0f04fa4d1aa34c49f00c610541fa54458116152c70480f903ca018c24f80cb0e22208c3d8870f106a1d74395870d10661f2c03680db01aa12dc6fe841527160a5498d81932763004c1f7538b80c6089c00a822d07e251146cb531b834e1b14152931b017202fc02b848ea637382424f8cfb013e159c268530d8a9607940458191294a0a3e9c79497292906467048da9093e0254a0782a32926089c11994a2831f063c0c8828f261a4e2c17c931b1bd54e2e69b931b1bd605bc96d8d6ea61b062c0c7808b00c64e2c98684bd27620b6417682f905e651a46d193491b6a03b401d82a926ae02829d4c02901d14c369c5808b0d7e1b149d480970966119c23583a3075e125c04c93b105b20be4a34930d28fd4ec6a5593a9a716152c14794871bc20be40b792db1ad14e2e2a586bf06d6528401380230052037c07082a328e50a3e0c8818f051e4c6c6f582f91bab4ea46ea49a79c2a022c24d89a71b5e0b849c549a79c2a126c22a808b03061b1c36292a31b8650c495f8d010926074423889a6a637022c1b58daf012a503c17994a505463674706822704660b946c38275007a4c6c9dd8e14a637018c07c849b287e032c2e4870f0c8a20d425b86e32762380a147c06d29420a3ca3f82f929590a3e03694a10a9606440c5818f0116018c35f84a5263652bc25e84ad277a51a46f080ed0076025c233846b08da0e8c05187090e0e208c41a86e50e1e005c14780caa95f152c03694a10d7e1b14a5480970966119c23583a3075e125c04c94ad05b20be4a4c9468a95b152ca5494ab89661902a54cde105f252a298dc06d0e8652ac04b84b3294a368c17c931b01d152ae6d48de105e252a69d48dd0a943152c0c7808b06d65284a3e8095281e0bcc1518227046652946fe94a309521902a53c10705ad529604a82f3054600d435f84b308d5528e0318dfd1c12365c6c184b701f2127c17282750c8a1724a1f54a186d6152c0c5818f01161d0c03186bf094a5254a4b84bd022212b4a4e8da91042025c23380ed007603a423680a305b24d5aa4bc4a50a96022c3a186bf0d8a524c04b84b308ce11ac01a83a3075e125ca4b8103293203a41798daaa927018c6d48e09012a503c17980f92925) (ReplayFast.packedGroup 6 0x6260c4818d0b9e12c4a22836b05c612746cd94af1beb025c35f84b108d60ebc1d1803300521d0c2be846706d60a2c36386c5285e37d4377922109ae0b4c9188df715be0c145ee52318d8e060c0e88db719ea358420794709beb0b8c045874300c636646df8df5045a09e401f840f00f21bf441986df0e92005c96a811d066a059c6994d9b812e1afc0c684b108d60ebc3a1857d08ce022c0c186c71bf648c4a478e17081e488426b8d7503a251c20c4c6bf031a1d0c2e784b10afa15fc04b846b075e0e8c233846d24ca511417181e30116018c065870d0e2220cc41187050f961ec49e98df1007e06246cd8e011b724e349bb82a901494e3621084d09c03025c35f846b075e00a423386c505d252840748105092d06262e780970d7e0634258846b075e49943a1857d08ce11b41d1944505c6022c0f1806301961c3441987cb0e22208c3d893d31be200fc38788350dc61c142bf822d002e06249c68e01085613429e9c06307de37de20c840f1bed173e0c685cf1c164f4ca62544b85ee512a9e9c18d288a173c705849906d6126c22c93d3295e533aa68c523244235b29e9c49906f219e433693d3285e51b4a638d9f0a460cdc1ad8b9ea7a70de433c866d29a2148c1ad93d317d1534635f8dff1b7248846b3839917d1382e35f84a1093a38249108d6902f6382aa62cdfd0a4634c40b98e0a8b9f173c0c694c3299e52bca6254cfa98e05cc70e54cd85d21902a62c18d29865114171808b03c60dac6cd822d2862531ca6294cb9b8a18eaa64d3691a65371603185c9287e09e413e8dc4a98b0bb4a6254c79c0e148c69d543183c6022ca1854c5a9860de43a186790cda190470380710a4652d41ad8d3b066e23f2a61c4b50972381aa5dc0d501ce0c422e7c18d0b9e52eca60ce11297f12e4a5754bba88a0b8c04581e300c6032c38888230f621c3c41a875d0e564fbca6182f7297d173ea60944505c6022c0f1806301961c44411874d0e1e20d43ae836b031a158ca5d8d971b7608b413c8299052a4d1c31685a50c3e173c402c8051076212436954bba88a0b8c04581e300c6032c38888230f621c3c41a875d0e560a2c1bc818d27de511ca5c94bb05f64f341fb54c3a88a0b8c04581e300c6032c38888230f621c3c41a875d0e5606349f79447297553060c694c128de3842a60d44505c6022c0f1806301961c4441187b10e1e20d43ae872b031a4fbca2394bb05da52fea5983eea977018ca5c83ef07ee10642e486451c3952e625584b91c2d511e03194b8a88b078c0c6808b0d7e511c22a80970962119c235846d006a0ebca229477281e529415182a105ce0a9496386bf24ca12746fd948f27ca00fca0c80a4a8ef025c35f84b108d60ebc3a1857d08ce11540c186c7271e369424e840f1b6636ac37794ab2442135c67981d105da35740d58da10732280aa22c6bf0962025c23583af006a49941bc806328ee503ca5282a327e20b9ca2254778d7e12c404b846b07461154031938f29761ec4411871101960b64a559476a97b508c1d594bb80c60fbc20c8daca97310541f74d9b9b2a148c69281731b3552de6e081731a5152d635f86c3096a15f40748113021e1682a23c18d29261afc70894b528da126c2918e171a764884a2354b59b660254a078d9f06f24fc40f1808b00c6032c38888230f6252c47038523286234eaa58c3ab296252ce20c8e1ca963018c1f7544f8e22208c3a68db3012a503c6cf837927e21d0c031944f05ce09d411482a304b6009c0188335066e059c69d54938972524ca57c2f70c81524e25c946f294e524ca568523293636b40b98d26a95b52a46fe8da7093652746ff54a9894212746d4949d1c11529e16f82e51b19524ea3784b903c6022c03180cb0e22208c3d8874d292652646d3949729470bcca2854998972078c04585232936362ca188d26a92f018c6ca8da71b72025417982a304f2089c12e54938972018ca3d83ab07ee0fbc2e484190c8a0bcc6d6547b9b525274a49546f897250baa18c11d10430cdc996418d831a208470f4d9385ce50c2410c821031a364ca378dd503ca022ca4c82e9292e5264174947aa933529c17194a328f74b24171806301961c4441187b10e1a20cc3e587050d7e49947038dc92932025c35f948f1c2e0aa4253947b1bf1528e3a194a12592018c065871110461ec438688330f961afc9328e072932385aa37c18d1b26528c04b86bf01ce11ac1d783a305b2499496481e50116018ca3794a7019551be38888230f624b24031946f1c0d528e0c694a31ba9528604b86bf2941528e0c68d9310420794045836b2946529e07680f9291d528e6cf822d05c61afc93280972592018c065870d0e1e1c44419883510461bf43e5875d0f620a54a518dc927ca0aa41d78d03090e11a2a51c6bf24ca381c04b92c90e86526470b94a1894e044c9d4d3a908d552660318415012e1afc2b383ef09a20e8c2368468a9230e5c1a68530904306344108dd5a5ae37ba410cd93012e063496481e50116018c35f882101ce0b64233846b08da0e8c1d78dd528460ba4a3e8da51b4200fc20780f701961c3441987a78f4e0f1a6eacd931042039c16c8dd505ce5244a4bc0f701f251a43778dbea923063435f8d9324ca025c23583af259207940458063288b032c38688330dfa4f960318d9f1c0e37246fd8279007e)))) (q (q (ReplayFast.packedGroup 6 0x329c05f94230116018c20a8d632906032c6ea871110461ec438788350e5602fc0c4808b0e86018c70083ef2966004ca4553d7817e508c0458063299a520c0658dd5194e02fc174942300de06240c187430d7e4f5c08780e9286e24a29ebc56327ad53366538d63a99a02fa4b5c47112d5233e95f8397119e0d346b14dcf896e373aa62c4b90a6152f60f18dd4a9671c4441187b1284652f46d4532f86d60b8c67ccc150196186c30e86d10e1e20d439594c5033132ee0f181e51bd50e2625e86c3040216142cf8388994f03549b180be87131afc6088ca705220e246d149a78dce1ede38888230f621c3c41a872b051e269c0c68de08b9b1d0c98040bf8e864c0405f43a3a65e032a090c2e125a902fe05f94dd0f6e02fc6f284ad1ba902fe3db80bf09320484a1794cf0d7e12643a1857d0312060c1f5946d1c2e025c23394a12436135c1738df7286e2fc2090c1212592387a090c499285d02fe0f187b70116018c05f94b9285e4fc4065871110461ec408fc063299e52cc1d140bf99f250bc6cf81e30116018c3db8cf9285e4fc4065811f07d6078c045806301961c3c41a87c10eba1cac0c486bf1c2e513c963811306d608b49f7845d1252065c14a846d013e069c15280bf1a05047e9f886750cda17ec703870f106a1d7439581e30312022c35f8e1f1976513c1b5822d182a066414a8c130da2048408f862d0b9a207a67cc7b719f21d7aa75ce070952385a3afc75f1c2d539e60a94d38332186c30e86d1298b048408f881e99f3039c0f187b70116018c25984ad096e38246cc8dff07560b94065871110461ec437383f68f6f33e43db94d329b9530e41a87c099f333e424c849d093650bc9634cf983c61edc045806319f250bc9f880cb0e22208c3d88d81299d512604a82e701d137c604b84669b03018c20a83a299f3078c3db808b00c612d425c84b127e2032c38888230f6233e46ca94c51b2d33e667c8415298533e604581e300c6032c38788350f821d74395870d10661bf425c84b50962062467c8dfd1be2360422e4cf98116078c03180cb0e22208c3d8870f106a1cac0c48cf906d64ec69d8819899f3022c0f18063289e032a3dbc7b719f24cf4a2494dca67b1afc24f849b2679512667c942f27e2022c0f180632892032aa2fc42b1c39512638788350e56078c0c4808b289e0dac0cb81a70e864f5c087821aa88b018c065870d10661bf403c8007287d33e63db8cf91bbe12dc6ea4cf98f6e018c0c48cf90932022c0f193f101961c3c41a875d0e56078c04592c7289e4fbc38788350f821cac0f1849901aa036c0c4808b258e513c22e836b08da11bc23881971bf6340c0d38057017533e60f1849901ce036c04584b3096e37f46ca82e501961c343878833106a1c14395875d0f8237c422e800927de369c6c9829f19f20a940524df185ca035406d808b08da11bc2388df119f2364c02b8da728be02f26c0c1e30116018c00493ef00f2369c13a941f1b011ede0458063093a10543db942f27e251246f581e5288951263db942f27e2105424e808b00c6078ca22c0cb0e22208c3d883a2a7af12f4361859f03121afc70f8d75289e1614a2443a387de0e8c1d594d91c211ede3db8deb1b2207946ea80e7093a06240458063096637841d593d70dce0a3a9ebc7af0f6220d441187c10e221174065847105c233dc6c98da28f6f1274045806303c61edc9f880cb0e22208c3d8870f106a1cac0f18415093a0624045806307de004c0cc836b289d1ede25981e301ce036c20a849d0116018c4dd80cb05c60b94a3d8d8b0756364c14f83ef19e20a943db847127ae37e24ddc0630e1e1c4441a88230e561ec41f7818d83c606240458013075606641b5947a83131d0c0c68189137603d407b80f929be4c04a2254d5a74e37524ddc1891baa53549d389bb031a06246ef85231a5a05cc6f449bb831a53540c494e7137652bc96b8de902f6537aa74c00907dd26ee0c489bb1ba9537e35f94e8937753540c494ed29aa537ca73949f29d612840c686bf0e8615f40c481830d8e1b1432080d905f20bcc6f28db51bc2368c377922108ce33dc16981d11aca135c0d582a9137553aea6a818929d653b620c93a71bd153aea7394df29aa022c03194eb01961c34388883310461bf43d883ef074600241d594d900f236ec13c8d96a9d706240c686bf03b2190417c94e99bca48846b254e7a9aa0624a7394af1ba9539ea6f94d503123754a72c415093a018c32082d905f20bcc6d18d911b6a08b413c94e307de0e8c1d594d91bc1538e3da87e90ea24f3412e5373830607649b98d6529c30d341cb54dfa9aa0624a6ed42f1ba9536e35f9221257e3792a6cc6bf29af025c23554d583120634a69c4b91ba9531620a8063288d51c6065871110461ec420a944787560fba2e7c03b075611c4051870910461ec4a234189831a062407a80f901ee51142e79470a91f01bc17480e8a8e31afca178e17244235d2a22c6bf1ac248846df53d399fa364c6d54d9b9b66364c68145cf831203e4a5c818c83130634a22836b0b9e115425881891b364ddea5792c69b37025c35f818d096211ac1d792651be20e8c233846d0516060c36386c51b2a366ca178db927a64ddc6ff8099055248841698d6703a206ac4db53d384f200fc031842100f248c637f88350f520f1a6cdc455258d) (q (ReplayFast.packedGroup 6 0xb7ca4d938f1b161d7c203808b00c6032c38788350f82004c65c80bf0312190431d80d31b8a3606271801525d9269e0f181d929be32ea0c6c18d134e02fca2687b70312022c03186bf01961c3c41a872b0eba36046c8836b125206640cb8011034e0a5415282a9054e35de67893651aed360638888230e9a12b40318279279d269e3db801303121afc6cc89a71bc906363db81890116018c35f8ca7095a5274a4f8da303c6032c3af870f080e103c41a8da50e561f0490d818d0c8251ec0698cb588ba11b42714ca78f6e004c6cc8dab1bca0b9404a82f305460a7c0f188cf844e0a946e747b7817e37243db8379002602fc6df84ad29a91ede05f8dc9017e004c6df84ad295e004c05f8dbf095a36d40f18cb50312022c03186bf294e032c38788350e561edc6dc85cf2936233c6d0942529ce370a3dbc0bf1b6a078c0098dbf293a36843db84191b81004e05f81890d7e19e433680130932127424d933d258e4ddc9d385cf194e49942918de11b2e3604a494ca7893a126c963933d03121afc6ca8ddf1bfa09e4a528ca728ed36061ad8d31196f0dac19b8b98934f09e465345cf8d7e4cfa009c01325ae004c6c094232906022c03181890b9e32dc6ea81e301961c3c41a87c10eba1cac38688330dfa269a6c0c0130b9e381c6c081e303c24cac65d4d81802637546c0809500264fc4045806301961c3441986fd0b9e32dc9638d9f04f24dcca2f8078a6e7022c03180cb0e1e20d43e0872b031200e40048005000e00ec22e81951b9e340c23681a7054a03026c0c01327e2360465b4dcf8116018c065871110461d340c4827925a2096c19a94429b03022c03180cb0e1e20d43e0875d0e561c3441986fd0026173c0c489a783064b1c6d9943727de269c263845c996f02fc0098dc8919f148ca5b40138b9e1d0c00982f9072e233ca5783431b9d233e05f88cf274e1d0c17c8397066a022c03184b9096e3654701827905ba079495180cb2712369a467cdb9096e4e9a009c5cf017e062404580630d7e36040099423295e519425c84b3096e32ec65b8dfd1c06377c4678da68027173c00981e303c232ec6ef932b8a4634b2009c5cf1b024cac05f808b00263644a4d82dd0e52368a009c08b00c6173c6c082df01961c3c41a87c10eba1cac38688330dfa4cac05f81890d7e18ec9b9836b134e06640098011098e371422e937ea6e7173c6c0932b0c76172432082f30116018c065871110461d3405f94970ebe176c2168db0a65702fc045806301ce12e425b8cbb1b2a377c172827901961c44411874d0dce36540319347292d360605f808b1b6a36e40f184b72936512c6d08d8d294e1ca611694ca8b9f173c96b85cf297a173c3949423017e4caa394c5cf0e52022c03193f11b0252f40654d818e22208c3d88d808b9f1ca49d380bf0e5252bc2e781e329c9173e20a80bf0116018c2e7944d01961c343878711106620d441186fd0e561d743d887b7134e0dac6c8827929d201e23dbc08b00c602fca2680cb0e22208c3d8870f106a1cac1458189284a4ec22e7c0bf0b9e1edca5382dd1b211ede2e78729082a022c03180cb0ebe529417994510f6d1d7e0458d8b04f24f34a2245cf817e36d46d094a50b9d1ca63af94bd017e1ca4a11875f25ae4cae6e49483082a022c03180cb0e1a1c3c41988350dfa1cac3ae8db3134e26ee1b58dd4934f0624045806303320014008807906060a523afc72901ce1d0c25c875f19765384995475f89721ca407383eb0e8619b433b9491096602fc04580630ebe5134065871110461ec420a80631376511c6f0475f89661ca4a1184150ebd1ca64d394bd017e269c3949373051610546e48d9f0116018c065870f106a1cac38688330dfa06240c1827900f200146ea943703311ca639493f0a6e71b1436380bf01ce036c4d38db3053e0a8c11982d7006a022c03180cb0e1a1c4441988230dfa1ec49b994b11c214dce1f586bf08d2121c9f249a781ce1d0c25c89a7072632ea4d3c9a701ce38063a18392994f0dac54049a78966039c06d8415017e022c03189a7194e0a8c11985cf1b2236d46bf82dd04f200f49c545cf882a02fc0458063294e173a4d3c4b301ce02fc0458063289a269c0654ca789661d7e05f808b00c636846d182df0b9f26ec06540bf8e8602fc03782e90b9e12643af94850c82375496481890e861afc70f836b1c0e24a4a5a475f8ebe126417483eb0942329ca50942f28d9329e7008e088ebf126424e849b258e512c7008dfc8b9f02fc17487430b9e1d7c0f19373257e536c65d475f8ebe173c05f82e9284601bc0c487431ac619046ea8db30d7e329a997cde50952377a6b1d4eb197312b425b8dfe8ebf1d7c65c942f25ad32e63af80bf0e860ba41cb834d19724b5a67cc0cb29861c3a65cc3eb0cda19dca62475f817e0ba43af86411baa022c03180bf28460ba42e7875f0c82520c065806f03121d0c35f944f194f0dac49480e90226385a3afc75f0b9e329ca5c8e1e994f12e42568e148ebf173c05f94230312018c65385630b9e1d7a653c08b0d7e12cc2568e091bca32e49978daa919f0dac67c45cf817e0ba4037818901161d0c35f8ca7119e078c0f09373257e043c65d8d2d01d2148c04880971252377c67b8de1030a173a467cd63017e1d0c17488ce9ac7329c05f8d6327ae52bca678e1e9ac7) (ReplayFast.packedGroup 6 0x35346a0881f0a464fa240fc0132936350c116808f1a8a03dc0c48d552676532a2a4c549103d32d61f58cb525a60e4268bc74301ea03dc9a09468997334940b58d0c996b1edc0098d4f295e0eac25080750026351416f8d4104f219041798d43045a354c03184191377538c1f748a7a89a51946d047b780ea12e43db92d30cda19dc25b85308f6f004c25c8189095a1edc25b849900c635146a78d511a9a0b7c047947080eb01d4410c76d0d7e024c3a181a5024a4b4c69d816b1a391db60098d5880eb01d4009818d914e352435f80930e860694092816b1a2901d617680750c8102fe35f86c50126024404b8ceb092625ac6a74075a7e6004c3368677097212dc0c68075017e35420c6c013096e036c3a186bf1a9a4b4c0d28d2f024a05ac68b4075802612e425b84b30cda19dc03a8d4f017f4b4c2984075831a508c00984b90312126407080db27e61edc17687430d7e02fc96981a50062049413585c900ea0b8c3afc75f1a4d02fe0c69423002612e40c4849927e61edc1768d4305c602fa0c6c01309720624259849901b64fcc3db82ed0e861afc4108d97031a353c172808d0ed9208600984b90312126406d82ed0e861afc41081a500620a8c4dd82e3194f0b946c549bb8756023c20a93f30f6e018c9854821802612e40c4849927e61edc1768d4105ca02fa3dbc0130e8603d407680f91ad633f498b8d508edb4b4c0d28d31022e20823afc16b1a1d119e3d686fc831b004c3a186bf1a9e36a49a181a48313079c0f58d3725a6355205fc6e700eb018c04786ed051d004e00980f501ee01d405f8d6125ae0be496d40bf8b9a01d605f80751ba9047e40e87a50f460e8203ac6bf031201d400980f7017e372400980ed1b3602fe05f84ad285e004c07b87430d7e062407c818d00ea36d205fc01301f203b407b81890d7e36fc6f293d300eb0dac54080750027004c96b8013023e12649d34013823e02fc0c486bf0ebe004c9648dc90eda119c1b58e1f244235d42e7c39917c5119e6f78013823e004c17b939480271edc08f80730d7e004c23393491bd653446ef446780261edc2e7875f03121afc33c866d06d6119c910892517c60d6c1cc85231acd119e23386bf03121d7c1b585cf1b3a09e45404467823e173c9d582790ebe0dac0c486bf1501004e3db85cf0ebe047c24c80130312060c3a186c70d7e128425289bb1bd637842be94df2442025c377921b08ce135c0e88cf71bee06ac50a49bb823e12942508013017e06241b589bb1bea382a4ddc28b0d8e1afc3628e0d0dde0b4c68089a785522b923dbc75f023e126400981890d7e19e43368de5295e0dac6cc87b71bfe499470484a329924da419b835b17311ede08f8499295e004c25084a51c1237d470a45cf823e1264a5780bf1b6a1d7c08f81890cf219b43db8db90b9e128c6e1852306b62496a21945a8f6f047c00980bf094212946dd8df51b851d7e08f80bf03121d7c9648dc90f6e1db2467c39928b51ede35f8dd51b66387c04a940f2442367c6ba827907322a323b6c0131c2d1d7e08f87291b461d7c9c784550946524c6d7475f894a52a4a3b8dae8e531264a4d418d9b7e36841798e0e823f047c0c692d6888304740f0932c831b047c17c8e00823f06346ea8729031a004c4d3808b00c61edc05f811f28465194065870f106a1d7439581890d7e0dac4948199032e004408d81a7052a0a9415482a71c2e34746818d8900b21102394c11f284636cc0c6c013134e022c03187b7017e047ca11946501961c3c41a875d0e560bdc0c687291bca12b4322944b0b9217746ef93511bd91ca617b80130312022c35f836b125206640cb80110236069c14a82a505520a9c9dd8d1919fa3614a57805901aa02e20c6c2f7284636ac2568645289617242ee8da726a236c208fc013134e1edc0458063031a4fc4065870f0e2220d4411872b0e9a047c6ea93f11b3e004c4d3808b03120dac0cc81170d7e24943a1806304f24b5419a81672919047e08f8013134e022c031818d27e2032c38688330dfa1edc05f81890e861afc3948de51bbe4cbc6c88da324ca383c13c8de101a61d7c9118ddb007e01e42128de88ebf032c38788350f8219d433685c90be650fc21d8d808e5306346cf811f0026269c0458063031a4fc43db818904f2385c3948095074617243db82790116018c065870d10661bf49638e0726e6488c03c8dfb084a3872394c18d1b650e8e04a80cb0e1a20cc3b683a3287e0cd4113944305420a94185411f8026269c0458063031a4fc4065870f106a1d74395870d10661bf43db83eb1c2e047c4dd80bf0312022c35f89290332065c008811b034e0a5468e93e5054a0aa402d8d030883041c05c411f831a37540c68d9f017e004c0c68e17134e4fc43a187291b66383c0698189017e004c70b83eb0116018c065871110461ec438788350f821c3441986fd0f6e1afc08f93e51c3e486c98d8e111c420eac2208cb48e53004c0c689a727e21edc06d80e71b660a8c467829e831b004c4d380bf0116063465c875f289a329c6bb87291b2135de045806301961c3c41a875d0e56004c65c87b7017e062435f836b125206640cb8011034e0a5415282a9054e532c6bb4ca78026269c04580bf0ebe51340c68cb90e5236623afc013134e063465c875f2936368a3afcca70026269c0c68cb90f6e))) (q (ReplayFast.packedGroup 6 0x50dc0c58d9303a227aa480c09b01ca50bc708809b01ca50bc9f881d70e3a23f40f9946d0116367c69d8e171aea0cdc08e80fd265923f6a3a871d81360394a1780e301ba035c0f781fd104232d46d9818d831a0a8a2a4c6c5092615246cf83370e391f060858027003e1d8621f807e8e3b1afc70b8d9b290211c45df428f822602fe25580e8813702fc04d809505ce0a8c410818d82160a3a05fc09b012a0b9c1518013031a035405f828f198502fe04d818d096e035404a82e70546004c05f828f19a506361738640817f022c05f93f301360254173829f054a0a8c6c9941f05164d2ca1794ad01aa0a3c0c645498d8a124c35f94871a6633a42388bfd070e2efa0c6c013031a336a147c027003e01ea0c6c013199233746638cbd05ca010c23880f303134d5c052409b813602fca5e8d58817f02fc6a4946f031102fea378cba81374c9c14780bf1ab215246ea8e110cf219b41ad818d1042042c04d8d9f066e34ea2e6c92508b7152ca4383371b39026e1b586bf11f223f45cc8b9f08b234ec22d811d1b3e08b4a18815f0e3a1c6c40788230dd21d843968017052a064c01c809b054a069c05c8d028a9302fc6d944bb809601fa05fc6790cda0a3c1ad80130d8a0bb49f987c11a0e35246a78cc31a82347c6a8806b02160cdc25d84b701d202442e680be86d31b441b485488f834fcc17686790cda0a3c1ad86bf0d861b143e084bb00e20fac25b86450bb62404a5a857d01220ffc24985a10402240c6f094df1bda33dc6f484710852257a481c36b11fa0dfc48b4901a7e60bb433c866d06b61afc3628901021603a4048849312063784a3f8de512d633da481c6bf06d623f4494892f123a521c22b83371b2d240633c866d06b6004c35f8cc91982334c9138cb68f834fcc17686790cda0d6c00986bf0d8a332c6d18da91b16349c035810b066e12ec25b80e90122242c48185cd8926115c48044bb8cda19dca378530851f1b0c14781911ab2208425d810b0f82148c2e6822324924d842cc45cd851e06446ac84bb0f8220842e68dd4980306ac67b45cd9ab20dac29183eb02161afc6ba9481103e10f499485cd13f22fd60d58d02903f387c361881e8f8320840368bf50f8249225fac8211baa38441b5810b00da1afc3618cb50afa1684653866d0cea17ec35f8d9f1c0e387471084170b96304c60f8bf508ae135c6004cb58cda19d42fd810b0d86381c70f854b196a329c40fc59f1972385a25dc0d503220a3c36188211a0a12ec25a84a907f6166490844bb904201b425d8575103d34160c88e1103224c9c036828f1042341429184ab031a37549a5849901aa0dac70b8d131aea03f4065870f106a1cac3ae9489032d344e1b5934b093203540368d9f1aea08b407e80cb0e1e20d4395875d052a0a641528457259a064c002811b26b23474681805325f5341625d83eb09523844361859f1c3e152c6b18dd519731afc1b58c110b0a35d225dc0d5097612f46538e111c3e19b433a85fb0a96358c6ea8cb58d7e0dac6098d9f0b963882653c447257601fa410c01319c906460c8942e8f6f1edc0b34191896e12e40c8481fa47e1f0697592b28f6f0074959476d8eba1cac2a580131992334c659822d06d6534c14c47499bca03f46b247438026331407e8cdc851f0a3c6d945cd8096042c036807e810b0144042428f80da50bc6d493f31b56126c6c580670026332c0c69327097212dc14780cb01e633cc235c04b25f50a3e6d48da70756350c6d7854b0936004c66593270e1e20d43e0845d08de11c46d28cf300a24bea0c6c18d05c60b846c8418d994e368a07ac2ed0629030e2a580758b0a15ba009c07500261d0c17a83928027004c03a92d700ea0be4a5540138026207c03a4013831a01d400987431a82351498c82790026353c07a80750e861db46a182f9072e0cd406187510c8218f43f484ad096e17243da8d51051e353207ac07501ea11ac3af92d688d703d404b87430d7e17340d2803308d6039c3db45cd81ea063403a80131a82351416e874925ad03d603a80f50b9a4e9403a874305ea0e5c1a18d1300ea1d0c17a83970686004c9ee45cd80ea03d43a182f5072e0d0c0098d4681eb01d42e680f527fe345a07ac0f701ea01d400994111a79173603a87430b9a0b641c945cd80ea173440fd3df0f6f1d0c03a92db275d17360c6807506f2004c6a28d410b9a1264a6a45cd84f2004c6a7808f00ea1d0c03180cb25461c443b68d4310460be43a6936f072d06362e68075802601d40c641a189321284a258dde80eb068403a875f0d7e499404b87430cda19dc40f87b70ed9207e00992d31ab11d7e25994ae80eb01d40d086bf24ca025c3a1866d0cee1d7c96987b7834a00cc23584b10a611d7ea53876d0e931afc93280130e86018c25994a529b200cc1d792ad1a9635146a68d411a8600fc20780f704f201e437e88330e924f3a0d0c8210f6e52bc65a87b700ea1d0c35f881f01264b4c0d281250342079c6828d34834301d43db8cb5103e024c96987430d7e06940928cb90f6e068431d471f948a0df452141a18f6e1afc3a18075196a207c04992d31a2e0694092864105e6045ca5380630b92346413c875f268e023411687511b8a1fa438f81a11a62349619b815e834319e4336835b0026068422c89249a3301d4694816b1a21207ea5380131a9e) (q (ReplayFast.packedGroup 6 0x48847048493093a2b846fe84bf08ee2b7c21c8df2832f36a41b5801319b601ac6dd86bf0d8635a41cc81970202012c18384b90afa168403f87158cea19b421e844718250c1e35f8be30d8638342b3859d17c9065e6d48dbb0d8e1b14a4a407d81361afc0cb8911244232e403e8715177e0dac35f92210136529c0f1808b002633249138ce100ce128c3b688350e1e1d2c065892517c60cd418392d48e2b0dac04d94a703c6022c36386bf0d8a0b4c4948903055203c457288b315d2152c22c8d9d019608b438a492980261afc91389a7197901f61b581110d7e488400986c70d8a19dc6678dc300d6152c49485cd059e35ec57282ab19ea012c05e932300fa48741eb8d111b6e37042828c0699731afc91094a703c6004c6658da11b1636bc03384a30a962efc0098ccb0d7e48846d78111011633cc07880cb0e26203c3f28cb9043a15fc2b74cb9a5d648f2488c197095a026ca5381e30116004c35f8cb91992362c6c68d5b00d604341b5839901f624445f48be308ae11642a58bdf01963674386857d106615fc26b873d042a06a40d58d0d19e2014c03e4cb98136065c25694a70d7e173c2be857f12d632e41b58cc713d633a2676c4d700fd33a600986bf198a337c9ba839917d22f8c22b845917be50c424584d7198233545ee852308163362663c09b032e173ca5384ad0d7e15f42bf896b002627ac6674cb9802627ac6654cb78a460d6a4b5c06703c6022c36386c505a6074465b836b045a32e44b58cc719da0aa40788ae9052a11646bc4cc7998e0dac4b586c50732519c5f48cef08ae013c5ef921d0929331e0098cc528e632f265cc36b00ce022c00986bf199e358467a806b021a03bc0d589b713fe27e4155845708b24d640209338996f078c04586bf1b4233cc6ae81ab01e20e6465ac215141e28243a0845927cd2f4e38980ca8b9f026c25d89eb0a931b1c36282d303a215241b585cf12d6152c6b794731a0125ae35f8be315ca0e641548cec8b9f1afc6b08cf51b8606ac2a589f88a931afc6d08cf31aba36bc0d583990a96282225dc0130d7e332c6678cc5244e0dac2e74197813615240cb8d8b06d612ec5df8d8d1b16366436386c505a6124c678847105522b8225dc1971b160dac04d8d8d0d7e1b0c6ad839917c6152c25d8d9c832f026c2a4819712d62efc5e94ca789364df2609c5f70c752f4e25c86bf0afa15fc2b18067294e1b1c36282d30926304c1b58bd31b7e33f41548ae915ca115c5704bd380ce078c045849b194e33d467f80ff019650c43888ce910462f4c9b34ca789360dac084806700d6078c04580f308e2032c570870d05520aac4198d7b0f96013c2688c1f880e01f2609d4a703c6022c6d08cf31b5636b4078849b019652643888da710462f4e1d58411261125ae4b58bbf809648f25cfc11b032527ae025806b25f525ae36386bf0d8a0b4c249896b06d6240c4f58dbf1c2a0aa42a58ae492071b1c36282d30d7e33d4680854b12062b924f5c6bf08e22b845fe82a90a96370a4b5c6c70d8a0b4c35f8da119e636bc6d5854b08e22c1c481ccef0b9b013c91e419781361524a5386bf0d86173425d810100ce078c04587c106d608b44af870f106a1cac3ae8295054a4d5448181a7032e064c08e948692bf242c6df8d6b1c2a03eca1d490b8936032c07f80fd1ac1240e0258101012219b4362867726aa02f4994848f0872149a3e0c6c30b3e1afc6d08d5d1b5e36ac38ec3990a96161462345cd8d861b1c04d86bf0d8a124c0e884bb0d8e1b1416986bf0d86167c2e6836b1216152c4fc8bfd18222f8c572809f041e33b22e6c6c30b3e36846798d5d1b5e36ac23883990b0a30da2a4d4a703c6022c0098cc919ba332c667806701fe126c1b5822d01961c3c41a872b0eba0a5415282a9054e32f4663809100aa15249918103197e02e408d81a7032515261b586bf0d86240425dc4b9031b16842be409b81364fdc0c689eb1ba906364f58e110136038c06b818d0546507c4f5871d0cea1b1441087c10b81063604d854903e619e4336818d06b627ac9f8871d01a2037441085cd087a12ec33c866d06b61b1c0e88db306d6367c6ba8d031a760cdc0d589dc8b9b20840f980d101ba240c025876112d60dac33a866d0be61b146cf8d3b1c420cdc5ce88fd091e180421c8b928a9319e4336818d06b627ac38e83eb0136038c06b86750b9a0a2c6c982a3006a152441087c10be6487a2a4c3eb0a9117366d9836b0b9a257a0c6c9eb0e3a0fac04d80d101c6035c0f781fd031a208421e9329177e007c02582a3173d2efe06880dd00fd2e7e35f8db306d652044fc8bf51ae9257e35f94811731063604d81fd03de27ac38e83eb01c6035c4108165031a257c70f881f8a96207a4f5d455013525ae0f98dab1aba362c693849b01fa50c2481c6c70d8a124c0e8896b06d623f44f583371b32356c4818cf093d73484699890319d125ae6d58d5d1b1633cc693847103560cdc4f1495f8d86167c35f8dab1aba51f46d7858517a20e1c608490b9a0235bc70a8903835611c44fa49018d86167c00986bf244e338466e8cc50b0a304247ec6bf173e2e6422b8b948e3b026c072942f1baa026c072942f1c22240404d80e5285e19b406880dd0cf21c741ad88fd03e619b433a85fb00261b1c35f8ce51b3e34ec7038ca7066e38842e58b9d17a6) (ReplayFast.packedGroup 6 0x17242ee8c1f0e2a0fc46ff864d1c0912eea1184bb297e208214ac1fd0a5901f603a807d05291ca61ff852c80fb01f403a82e9276d1c56250849b1bfd0e260098ccb0e86337466c8ce305c6126c03483ab08264d3a03ec07528464c9c65d807d1bc237ac2a58dd51bd6128c6b2942327e611646f287491bbe0e242c280690e1b032c389880f0fca15ba03ec07500fa0a5614a882088d70b54188407d80ea508c9f9829500f9116e361859f00d2369c7018dff1ace0dac2c2892a88b312dca2542958d8e026c08582e9284601bc3628311032f4b9416a409b809e49aa03ec01319960dac480407580fa01d404d8d491a8235140098cc30d8e1b142e6845b1a7e350c1678273054e1c7a03ec0751a9e026c6a494a71a8a34f403e8d591a92350468386790cda065c25084591a9a32dc467419781f60774033808f01961c4441187b108d635440cb829488d712e4326863b1aae17242ed93451a9901f604d80751a923504a538d451a7a03ec0ee8d5526760e6403e81971ab20a5603384ad0c8218ec17985c928b9065e0098cc3021a09cc13d8d3f2476355a03ecd551a7a004c661806b1a9e341c35f86c30d8a35442cf8585188e115c61b846b092501d604d807d1bc201d46ea82011b2236d40098cd3032e537c6f482950b9a35fa14ac4b909360b74033808b045209cc14a81e11a5a148c6ef83ab082226ea14ac273045203fc24d82dd00ce4c320cbcd911bd6152c6da801319a617346bf827308b636d46bf86c70d7e1b146d182cf054e293203ac07d013637846ea8db51aca36440098cd300ea065c38a829509421ca46ef42958026334c086871b1afe08a438684b901f6076416e8067011650fca5182948e7b0bcc322471b80d61c6a394cde90a4605c469642959b4603ec0ec82dd00ce022c14a80ca8e2b12e438a471b809e01fa386c01319a601ac139807f009e35fa14ac71110461d3438688330e7a12e407d81d90026334c35f82950c820364071857d0afe1ca46008214832f12e4a2986bf0d86063203acd6503b2022c6f584a30a9601d4a4e84ad1b6a03ec03382dd01961c44411874d1b46065c14ac2dd00ce0c249e741979b46004c669810d1b6a0b7403386c70d7e1b145f18c4b051a2bc496882cf04f648ec6f640759aca07640458db501f6019c16e8deb0946032c389880f0fca152c03a8de480fb01f4708809b00fa065c35f871b24420a5238ec37d11f90a56a5381e3011637246cf8e1700ce126c07f80cb0e1e20d4395875d052a004c22d8ce4852b004c672810903c6022c6d99437045a0a5415282a91a064d5499181a7173e347238dc07d1c22065c03e809b0e35116e084806b012a173422d807a8e37529c0f180130cf219b46728dc91b3e387c08480672592152c49285cd066a0d6c6c481ef045209cc111825b0afe1d443f487e70add116e00f804b282e0a820cbc07d1c22065c07180d7013601f422d81fd0e360a7c1d182bf1aea0a9433c866d06b62494a5381e3011637241cc80fb27b211646cf8d8900ce09cc968471b8cf219b41ad94a71b9235d449281e301160e6407d93d908b234ec03280cb0e26203c3c981e31b3e36cc19b945688b7026c03e845b1b91173e35f8be30a96387a0cbc07d1c22026c03e81971b92116c2e7871b002627ac662471ba94e367c03380fb073202540f1808b00261afc3618ce50e3a15f42d087290e7e1d04411880f0e361c4c06584a1298e047469247298afe0404025806b042a069c67680ba8e3b019c04a80e729720a7c15282bf259e09cc6c445cfa94e1b1c35f81d10746039c2be857f1aea078c045839901f61c7467881ab10da173a38ec1e30116019c5fa85cf8d7e32d222dc07d08b627ac410445b8d8e07446ba83990d7e387c681854b035628221d1c0950d8e1b14988829e832f026c03e94a703c6022c17d8dc90b9e208403581970122040407484ab096a4d2c6d9836b1c2e329c38788350eba0e8c1168d9e8747040402580910d8a0a5415280bd091e48d43268e20832f026c03e86c71b921b141698db3032e173c04d94a70d7e0e8c255857d0afe25aa1d1c09b00fa37246d9822d00ce529c0f1808b074620d4387890b1c2d0e8e1b5808b0eba0a541548d0280fb0e8c03e82f327310e8e36286c7013601f404a82f3053e0a8c11982d708b6040c013801f294e078c045872901d212b425c84b726961c7497d82f3012a0a8c11980131992489c99293830dce0e8a38ec01325f6333a22dc07d05e602541518233053e0a9404d94a703c6022c22d8d971b76360c6b4806704e60e6407d872925a1116e04d807d05e64e6436286c7012a0bcc14f82a304660b5c1138031004e0a94a5381e30116004c394845b097203a4080876d199d116e36194a703c6022c35f84bf0eda040407484ad096e167c9a5845b1b32356c38e8d9c88b7022c0f194a712be1c44411874d0cf219b4459835b124a152c22d8d8704e6096a459c08b03c6529c4af871110461d343738261066a059a3b6c013199233149ba938300ce0e6496844bf80261afc3618ccf1ac2370c080854b01d212b42cf8dbf0b0a311c1be8c1080fb515403e41979ab651cc678407d8136529c0f1808b002601f466d8d971b52019c116836b032e2efc6d48dbb0026336c36386bf0d8a0b4c67d82a901e22b9414a875d106a1c3c065856b1c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x2022400c81910011f1e40c87c68f7720643dd47fb908e200a3f5c8470ff51e5e3cb87ea8f9f1e5c3e747e5901e1f923a0c80f0e811b8e41a86e28f5320d43d44745906a1d12360c8430d8120fe42086c0907320e4360483d907e1b02375c83d0d81005e37580168dd31ba400b46e58dca005a371c6e3002d1b7e36f80168243019c090486d8d0e4f2a40fc6990d711fa604a927a8fcf025493c47c380b2499a3e0c1112471118e04b84628183024406040bd812202f2134c06f04d1119604b846488d3025c234427180de09c2136c06f04d909ae037826a84df01bc13742a3812a0a8a14ec09505390a7e04a829e85430254150455d8d7e15722afc6bf0abd158635f85608ab71afc2ad440580e210120b3c06d02cd020e03580828177024405d40b9812202e203fc06b00fd1ede0499200833f024c0cf419d812606720d1c093034501ee22a807a8f6302549df479580264e023c9c10d24751de60098ce08edf004c66f476d802633723b4c01319b51d760098cd88ea3004c66a474d8026333a3a4c01319951d1e0098cc88e7f004c662472b8026330238ec013197d1c560098cc28e27004c66947118026338a387c1ef0e0f01b497a46e78ef2187640c87688b9f39c483e817b213d152631a86ce897f01b40f7816688b718e4167445985be03ec1cc830a871301b40f787b686d31dbc3ae430781a6190a113c639091d06962be84f70ac1065e3f4879480fb1e5c3e1407b80ea0bac9c8839280eb01f46e8807500fa373203ac07525a601f403d81ed0cf219b41aa81970d7e024c0d28025006209a417b8dd8832f01d433c866d25a601f41aa93eb00f61afc0f693170d8a19dc0cb822709264884295407b80ea01f403d84ba8143022407882ad00860282065c8230e8e092a061c01728121d4203ec07d00ea024c00986bf018607b40d28025003a4acc66d8cd3011e07b497e81bb034e4c5c96980130d7e333c6609385197a32fc16f806503ce010418380a10e0e20d43878ca701963374251922119c10c1e00982a505524f2466540c380ea004c1c4807500260c1c03e80c3284601d403d92d30026333c6608cc507324e740098ccb199e32cc36386bf0d8a4f140928cbd05a64ab415493db15e207e456e861b0c3a0da4670438980f6334a183c07b19b5030e03a92d30cf219b41ad835c80f7030c22d806b0d8e01ec97d80d1060d030e09293f9255901f603e806f00ea024c35f80c303da0694018939b280d030e03e80750186004c669845b00de49a20c6c2d5020a0c52061c07d0186042c03a845b2641030e03e80750026336c6728013198a077404782e9284601bc04986bf08b24fcc06183890b92191413580e50062069203ec6bf00ea024c03e81ed034a0074012810f25a619e4336835b0026063403d8cd2831b1afc04981ed034a0074012931727d64b4c0c64227844e24920cbc1971a5512ee0098cd0831b043c03d892500261b146648cdb19820cdc22b818d19ca4fcc249407d80ea01f400984bb19a501f603a807d097749ac22dc04d01261b1c35f93fc860f075497e422788ae06320cbc3371b1d063638e8ba480fb4b4c04980131992336c6628cc105ca077419b8ce5011e019c00982ed27e633743a1849b01961c44411874d00fa0984113822d0546332a03ec2ed0dcd01d603a807d1a9e356422c8d4d00d212841d5818d032e35146a48d470026330c08494231a860b8c993806f0b9a01ec69f801d0072012c02882a708d633ac6a58d1f01e211cc0f38188832f508c9938d491a7a077422c8d4d00d2350c1718d4501f6032c38888230f620e6417b806f032e08c4939826a832f351417b94231a861b1c3628d3f059e0a9c522863d050217746ab418d80fa353c03a94231ab211646a683ab09420bdc6a48d4305c6004c661932700de042c9f980c31aa2355c209818d060e34f20c6c06903ba03f497f407d832e01d403e818d1b6a004c66981092846368c6f0806f0d8e1b142e6807b1afe0b3c026804b25d601441538d1519ee116c6ed418d8026334c084942300de1b1c362818c88d701bc0f7834702cd065e0cb807500de01f408492c4832f11ac1b5819700ea508c00986c70d7e1b146678821097e2a045f1830115ca33441678231097512fe00994bf244d12ee22c82f700de19b433b8269068e4ee2235c07d00ea508c0cb806f0026332c0848da91b421b1c36285cd00f60b3c026804b25d601446878cf319de369422dc495035a11cc4de419780fa4a5403a418d831a065c08782e906210c1e972810f05d2508c36386c5031a11aa0d0c1ef01d10636037804f2565030e17485dd0c7901f603a9423264e01f40c68de11baa0bdc9dd81a11aca07646da80fb2846229c22c8ddf00d2032c389880f0fca3794a5784b9018637aa0c6c07d00ea508c0c68dbb1ad236a41cc836b29820c1a0c6c07500fa12ec22d818d27a20dac25f86c5021a01bc33a921d00fe111c2df418d80ea01f425d942308b636cc1b584bf0a9201bc03d86bf0d86034406a818c8a931f0440f836b1b8635bc1cc85ce88b701d417b93bb08b512fe35f86c5009a012c9758051274212544fc89ff08ae27d222dc07508b20bdc03e84bb03c6508c453932700de52bc06d80d501ca12e42a487c108b612fc025895f0e1e1c4441a88230e561d743d893ef0c7a508c22c845b00de) (ReplayFast.packedGroup 6 0x24a419d52478d1e0c8c1bd928ea47f00ac06b81669e9f06bc0d48f4ea477036406683109f6f1bd441e4d639ac61baa6d0cda10a0d3e267c481ab21893d1e7db81af1e8d48e60d481ab1e4d48d60d68f6085df0bbc11c826aa44f0ba490842b18d0e1dd43fb82b106650906316828d106e4de41b6423f847e0904340521d811a0b6c6845211846209aa66ec3ad19b948066a994d6a2b31a4436a507d821e41c60f880e89f5f043c0f980e89ce345741739176908b21144124e2189da153a1dcc4f90a420ee43404e1f87f200da700c06d1c013876238846f1e51385e341940323fd385618292189c23201c3104e0f8ca2383637a882c9c17382c0b5817920e1382e81581731f5d382679881731e2d381636d8e038d320d7435c4e0180e214ba6ffc11102063cba233c49d082a119c1fa4dfd807611c40514dfb8a9611726fcc05902a9064e0f0811d032537de175830c9beb1fd441f4df3812a0bc40744def85ea09a26f5c2eb072937a609892aa9bcb1e6c1ce4de180ba00da1b4c22b0556348a185c2db06160da46914ddf8b8a18d431b80c09b67039c06a826b003e01fa3efc4af1b650e360fb82f107190c5e3f0884f0fbe200c30f865f0da50c3e18b80d3061d376e93e879c9bb30a348ac4dd5816e07526e8c6030ca1373e90186d29b93162c6e2c7f5109d370e0ba8ee082b304940ce415382b200740a94dc18c2e492a6dfc5110cf616fa6ddc8030c4536e627885109b6f1a1441e4db5820e13926d9c3b5080936c631b86ce9b5b36842864dab9aea11f26d3c83d0dea195a6d2c1070179368e02b8487075e0fa26d0c7d5107d367e100859c9b3b159c2c54d9b89e2144a6ccc4f10a2d0dc61be83709b2f02240468d489b2b18bc3754d9387c6145a6c8c6a10a61363635083548a2b13bc28a4d8b87ba14626c3c31b1b0b0dfc19d4625907a200c3124d838cf617042df805d07620fa26c0c4ef0a2535fe1f185c49af71e2c93e93d49af30f042e34d778e7220fa6bac7fb0f8935be2d680369ad7159c2a84d698faa20bc9434d678116023c69a84ed1acb1f746b1c7d30a11358634592869abb0f6424b4d5b904e4a1a6abc2130b1d11ee264862f08f535566aa832e99ff16b467f4d558cc64a1a6a9c4f70ab93546047808d0c4718a43114d4da82a0e726a5c219042e03a26a4c3050569351e0a481b69a8b200c41e4d41906e0c749bc83729a7f0c741b94d3d84660a72403c829100d34eea0192869a6f022c044820f036934d627685529a67019c3da934d25d24d4c006825c9a63024408180e89a5f00741284d2d80ae02ea695cdf129ae0ebc24b4ccf8222333a694d3710f5d34961f8846788ce01e268ccd191d8902fe0f98111017d20d6032883524ae057a690c7190e09347e01f80f7050a109c03c4d1d88e601140c44d1985be3b9268bc40f083245ba68ac04b0175344e09584be8af315e427b855a9a2307d4095819c9a1f18e424a4d0d81aa341e06986409a0b042c681c051246934060fa816699ff16ac01b4cfd89ee15c42ad4cf7824a07b467ac1bb033933c6079804508ee0292677c0e709c517a60f782228bc7178c2f48680876f0ee41db868099db50cc1f74ceb811a0b8ca134ce992be0fa2672c4a90809338e277851099c30bac087830c99bf044c18a4cdd886e101266dc49f0f7d336603681fb01d133562c9822299a707f40b341a180da0682668c0e30435333e2c9822099971d141254cc383fe330a1ebc4ef07ad33262c384d0998f0e941f74cc589722efa661c2f9248d330618e836c997f11dc0514cbd866a0e3265dc445010132e60868224996f040c10d42cb85960b243674cb58b6a1a02659d379106d329e1d683e8983f1efc38b86fd286601e400483ee98270974600c75328660fca5fac1a7029d2efe17c8642973f078408e835895cb009c1284ae1a5de04824dec3ad08090b463d186c0859b0b4436682cc9377072405c49a7820e122c05e496b8d821e8c1ce495f87660ec4340492b85f20e52494c77f0ee5249695b86d2922301643e1926306b5242e026822492071fd42c449018e9e49540af48fd82465162467c6a106a50d66998815e86a30d443398358916704740af418981120622453c067287d211e07793588bbf01c42ef46e180d21b82294c5290a55210e1da9252908303e49c6483b8ac64b9a41cc2e5286120d62519344906701c4953482b80e24a92411c5fd24b91d860388760903302246fc480f80b2094203cc06300f1064e045819284b7019c12d40a5811202920cac08b03290666045819887e701a41f943f180d20fc21f7c06907dd0fde03483f687eb01a41fa426180ce098212ec06704b9097e033825e82bf01940af445d811e1172051c0890145029e04480a686631a1c198432f8d0e0cba199c68706651436342850c8a171a1428545098d0a1422196c68706590a6604682988d4f1a0c35346ab8d061aaa283c6850a0d202603693368fff20ac3ff47b990561ee23c1c82b0f051d5e41587568e4720ac39147f7907620e23b3c83b0ecd1cce41d87328dcb208c37247bf906651aa36fc8330dbd1e9641987be8f471e943d147918f4a1e423bec7a50ef91dae3d2876a8eb71e943ad473b8f4a1cea393c7a50e4d1fd63fb87f48fc31fdc3f047d58fee1f523e4c7f70f911ef63fb87bc8e731fdc39c48039032)) (q (ReplayFast.packedGroup 6 0x105420380e1019e139c8e844e19b9e4ee44c8840701c2033c038806b09c2391c4bc85391dee471421093fe9c8f338c270cdcf09c2391c1f184bd27722644038806b12f214e47268e489c8f373c07080cf080e139c72349058cc60cba472cdcf277226449e788e50d42342c4828e67904e1dd49754e4780e201bc03591451c8e3bd2270c40701c2033c014801909c20fa472493cf0d421a749e24e4d9dee391e72285bb1c86391a724c07100de451c9ed91449c8f446421591169c8b3914215842d23c939168ee842f23c138e641387d10a19211e423806b00e239140368fa902e64072423c8470836106481488471b9e101c71c937f081e105480c8e470b763f82723c06f1fd6390e13a889e9c73211c20c8415204e408c03685931f5605bc7e9484780d6393471c93b90d321b6c72586b50822102ca088e49108e390a71cc06b1c9a373c03594170822105c2058e491c9e390ca0888470a8a2642423c06b080e018401480190ae23604a07921b0b760fa471b8e471c7211b42458e67011e128471188471c69505e0358e4aa82301ac0378e3b01be033c16e83151c79503e2c98e4b082239226e7c57f1b9d50262738f049e171fc439181809b9f373c20380e1019e139c78553fd8b521702423c043108d4e5633d866f0a593a9e9ca8ea69e1713349dc80e101be01ac78294090c863c2a9fbc6190b52171283dc5570af9373e9fb85fd099a373c20c907b1b9e106420793f7099a101c9dc80e1019e01bc273914923a216ec88d82751155373e9dc93fd0a7e14cc4be93cf11e61a24350890d25d6373c3b953fd899a101c9fe54098a7e14cc4be94078d3a4f3a9fec0e1019e01c49ff53f7899a101c07080cf00e24fdc9fe842f27ff139c8ee53fd880e0384067807109ce47829fbc4190836133420380e1019e49c627391ee8bf31dd419945f58bf219bc2fa507ba4e21aaa7aec1cb01713d2e7a5907b035a3d727a5c1af03523d2a9f8c5b90d9d364e2778d92a7df1a2c36953eb8c7202dc24b53e986fa4a72733c0dd004a4aaa713c8270eea0cb2712ce251c6e388c0d58e349c4b389471381ad1ccd38960d781a91c494f9e37993d49a4b00540038d24a0d341a40b790d89a5334a405153e58d321ada9efc7750f364f7618483a0a24f01c4037806b1d4643c6878827f224d4f6e038806f00d610442158ea2a7b30c2449c4961a79e25829e5c0e101ba01c403693caa7af395c0b68e3ca7a71a649e753d180de01b40358ea5208e05bc85953cf80e201b49e6c4ef0a5925864b0853b0a6e258a4b0c9790a8225829e5c52d09ee15f28bdccdf22f54f16482898904b2227a9dfc6410bf14ee670080e101ba01c4036857d0d3213dc29653afa75e01b403593b79da205c472c53b182d239629d7c06b1cf94eae9d5816f02ea3e929d5cfc902d640ca480c90104c14e86012801902a9240e36b8903109d4e761bf929327370e6c9ccc7a310a14e561398ec29bab0dd46ea53918eea0cba9c7c963042624e273cce7904f639ea9c6c0df019e0c52856c27d050a42b29c5cffd1c7a09f47f25389a54e4f529c2c27904ea43fa9c1c6370b8d4e062d485f6a6ff038406784e68dc31b8412e537d874a102c1f753778a2205529acc04b26b14dd69288404a6e712dc20250b5a17a09e485a536f81ca0354111536985ea5382183c0d5060d4d9e1d78462a6cb152c0cc48b383c222ca9b0c4f9077a1a022bcc1e702bd117e22f8578a6b3040403f535787ce01642e2535586ea07440ea812525554d466a5859e90e74d44430814510e54d460a1814111bd4d3e037826b005a03a23ecc54f0fb206d29a4c68d0d494d1e27793458d421a029a1c04d01014aee330866325754ce627b855b0fbe14c2402c6290ace4ce43328661100a187a9a0d2d705f218f299cc5670c520c5c99c533f83a2073c02980bca63716a498d47c7907a1f1c23f533d8d42149a99dc03709ea144c0a5821aa673159c2a653378b4a187a997c3750c7202dc169532b879e0f8401b532986fe0e72993c05701814b9634392e4932f265c30188aea64716a41ff85f6a6431a0c29f8d3aa637184c2df4f71855a3dc298bc4c70c9d4c461d59302a61b13348395309805a09a297fcdf50b154bf626b85a0a5f7480c36a49738c6625ca97acfc91f6a06ac79252ef865e1df44189286919718ac46552ed8122025431b82d2a5d70c6c19747298d3a1ca2973c683070e48227bcc2ab054e3de2972d24f10d94b6e413877510d93da67b482a922014b5634192d49f6702547d992db035606b47e252db9f66024404a8f2103523d5296ad403259f183435349738c5a25ca966c4570c3d4a8e048802b0036024c95152c9828a0cbc95392c78a6e4b162768508a54705540e948e3829e360243ac09701264a8a432c86502860504471486590ca051443a52bb8a124ace19792a78efa1f5a952c09101260742951c4f10ac14a5600d802d04a14a3e18a82cc8bab17543405073907a1bd43274817902e20f27d9c091012a024c7a19073035e3eca940c2d324f703640668314a4f316a434052739a8a18827acc6290c62232a7a3cf591e8d49ae347926aa473404c0d68f8e9eb348e47e581ad1eb141de940884a9e8f3d1c83b526b86764a1c37cc6f9106149a62738492a4cf0c74937525d812e024c929c4f70ac124a63478323065e) (q (ReplayFast.packedGroup 6 0x1d8c90e4441835e06a47a8406180c205ac0ae4029880e038406e807100da00a400c852f08820fa46cd857c80c305740b680608883364c9dc89790a6614e44c841c98742163c08cc7f50f4101860358e4902ba037406781691d0e018477684091e0a3a04111406180d605740b48e8701ba033c11184071c9201ac0ae813702d23a1c74d8f0501ba033c10d806102323604472411980d61dbc72286ce80c3069c24e806f00d63a9408c80df01ba018401381c9037e0dd47188e75053a022407981e11d660b846758441197a3b8275ad4150d553a6e740937e9c930574724816b00e201b40bc90649d2b0c141d04e818b26380272fc1c90d9d393613a910295cb00645724e4982ba01c40358ef700d601c4036816d1cbd39162ca8e0092f325e429f897c9c8719ec28b4e3980e201bc34e85f69b9f0ab40524d178b5216fa66bc37f22b1244e3be833282bb057442cc5631c012156353929b065d211e20b84231dcd208e21591948b2316448e2842f23911646212842723c91386207841b083247620aec0df09c2208c2c8815d108e48cc2d0484781be337a0aec82310aa211c270859110b2057474d85a082bb211c270882310aa216420c840f00da3a6c0ae90d302de4182441c22d114d057642384e11046215420c88591d36106c036815d21d205bc837415d908e1384411885508322164037806d02ba413482385bb04f241044478e4d1e7e0ab4441488f804a0064740415d908e208c42a84191d3605740b790ba82bb211c411885508323a6c9e8882310aa335c447848b054a0572447c82304f2223c4894cd7880e390a489c2791105057620c846d02ba05bc7b0415d85ba09e407b841900c200ec0528709270e05bc2dd90ab0452244c0ae825a90b3164442c8419081e004c20380e101be033c037806d00c2009c3678e3923ae41848a18d170b26373c07b82dd21a6138c8e681db08da18e424684a1053a3e5466b915a90b3106420d840f082a004c8f793f123a1215642384e110461644038806d10aa2164215817320c521660388e45002647742108eb52389215642384e110462154038806d0b262164832816f21ad391e170935a9c87038406784e290b3208c21784e1108e21542c9807100da21648344e3981c2033c721485990461094270884710aa164c038885921a201c4036816f20bd335e01d8e3890b3033c20380e109c613844118591002616ec24486cf10b2335c72383751106223e182888e9c8f211c0128019029d335e17e8279224d2166038806d271a05cc82548558b22004c20380e1019e01c48f184250856471c8ef859d1d36391a2c8c0df00e2215442c8cd70b22337c8ba4cd780e24e348b8842b22e5216606f8415083221642c8938d22ed21668bd91ec90ab101c07080cf00de01b403080f710aa1054207841b0832216413c8cd723ae47b483691f70b76165c271911d21ce11b4245803d03b6244c7cc4cd780da16542c890df116b05bc8354859a29616448a4485590b201c40b9816f10a92166038806d20ca419c215859120c521568f1859521ad208e270884700e201b40358e01072222d441188591dee392477a8e5f1df6107477385bb1d2608a475a86db0b2a4e347418ebd01fa09cc66b84c310a9335e035807119ae4824455485980e201ac4118e0107223d747828f0f0812127477685bb1d2a3ad4037806b1d4a08a40368e6301be037403086db0b2a4e347438ec103b603f416e827310aa3b841ca833504b64e1c9a992a910b1215616e81db00c20cdc1cc825b10aa4b727aec07100d6208c700839100da10442058e611e123bac75a859502e23a12780c8451a153ad62d093f11d37009400c81c7029d22d62708e010b264ebc20380e1019e22d427148b99df6102c77848b589c2211c70088b51171244e16e8229055a244a726c0cf00323d72489c189014a0fb4384938704b922e645c846d0b2616441c8840701be033c038806d00d601840138e4d1dee398c7438e951dda076c0248eb50d9e373c31c848d1e020c4414e8e3109423b0474d80ef1226062275ac06b1d2a01bc75280df004a006466f8ec104e6223c18288831d030dd40a74e4d8b2601c4036806b1c9a397c0b88e829c9b01b4035840b1cba05c474048b98722009400c80270c6a203c914837519c6055a45ac4e1108e38041c88489245222d40128019004e203c1ba8e4c916b22e406f80cf116a0c54038806b1d6922d617e884709c238042458489072248a445a8fa9a7a60d9a1c8c07100da0e4275acec31d7a105c7604e9b80de01ac16e82db1d3539361f181569173211c24484e11c021204726922901be337c2dd848b1171254e314924e92270aa41568e8c91730f8c45ac0e101be01ac0128019004e055c1ba829d0c8222d44898e2d1d1e0aac75548b581be03741c9806b116a22e41be8ee4922701ac182891312a60a3475a4e4d81be03741c980749c8f1b3c721c48909c538e6154818880f701ec3b44dcf81c2033c24184e291cb00a400c863507d113862708dcf27722644a0389890c0a2392270c4e11b9e4ee44c8840701c2033c03589790a72390c71c8eed0812502271ccdcf277226444bc853900d6390c203807107824dfc4118e390d55390e6e793b9132225e429c84e1080e038406784150836391c93880e1019e01bc2dd84e72292390c88d4e47881e) (ReplayFast.packedGroup 6 0x53b6a768c3ea9df0c041cd54ed8a7e309a934c091012e033406d9268a9d713242668b5ca9d31a0c3fb54e789925332310c5a50c41539630586011719538e264864ea9c3182c3068a5ca23b1a0c88e54df819a035c11192a4a9bb024c04881d2a9b716b4121526f8d0e49baa6ac1cf03a6040c1115453a8a61252a69c3af08c9534634592eea99f115c40254cd8a82522a8a1d1430a9d52e631494b8a997532c315862d1619532e593863319251aee30886ba961718a458554c9a7361b52a63c2470659383e7078d0aa80f18d4a0354c5a49a094232fc61f0cbe1b528a5c1492295530e1239482a9831fdca5ec79b074152e63188b26a96f0ab419954b587c61442a59c3af08d12c2e3178631161552c61f18ce28bf317e435554af841e162aa56c20b036552ae0a08209275d52a634f85b10d01529e03b8180a32b1a0c8ca54a58d0634ea902c20f2409528e9f69286a8d304dc9755195a8d21bac33191949f331a7c7cc54a1841e4ca2a4fc4f100ba016428b54878d0e1fda99bc2fd290d4b8e99b92e326c9527613485f6a9331a34a344d5b863619ac6ad5497828a4ffaa4ac20f275d4ace959850ca927199c30f4d6f8b8e17041f28d6ea9231a2ca34548da73650baa45c21312f149e627b933ca3ff1a8493c4da18d0a3682713ce2723fd52263eb87270301521e10083a0a90b1f5c393817ea9070c6c196491392261b02a40c53502924ffaa3fc055017551f6107896aa8f714d49ff5477894e16629ffd2bb27fd4ebe1bf93aea8e720fc927832f0faa51c6334850aa8df041c05d4fc19f823f640d58f36a8db060c6a9546ba286142aa34c6871a75519e1da84af08c951968de91bb081246daa2fc44900a21142713c31b1c4d51762d4945b8d3a1a02a2bc481094e144427984f129ad51562fc9286a8a7535c2538496a8a303941ca544f899a163a4b3c02912cd24e60148938a89b0dfc8eb544ba7ee171aa23c03100660a8c07394d6a823038c0729410a88b04dc9ea4d3f830634faa21c03300420552a1fc145065d50ee34586a8a86f1b6c367543189f200daa10d421250d1aa60a286a8a85f1a4c1bf86d4a6ff1694346866b26fd499e3439266a84f4f5494dd29b1a15509625982f32821505e1de83af0b7d5046151803529ad4d6e5b9935b16f1201e34688071ab1503e2ff9365238f471c42553498bfe4d22a04c67b0cde149aa03c3d92635067e0fa812b033d500e1bf8b36a7ff4a1c9f8c827228b1dd43e89144a7b719a428453c58222139a9d7c6f325d54dfe41386a6920b1fdc375882724fa24143535369a6c2535a954c6110b524aa268bc6111a2d4d9634886d2a6b720145ba52dd8d32149a954c6970be14a2693e8332a04b192c81245f98bf2209a91ac149246949c627d8680a47319ec0b18134a41348246575235841e487697592179bb60e82904c567195548161d094150d4d480601380df054547de071822289d3163c27486aaa3cb34fc944886c908b211494351e181be00da26cc4d70b310f6e26c83db092d399e73391fea3af35348ff51cd87ca472612785c4a38f20a46855195a4fa0cba8bdc6830d0a2dea8bac3e5092d45ce3fb88271a15351631186291a8945c61848da6a2b70b9c18a514b841e06ca8a3c12502ad451628491438cd20cba893c68b1a754476a0186aaa233083c4bc4ceb83c633aa85ac4b3240101862528060a15b04240414f79a15a42d27b4cf791ed1119e07c8466906b07a441a4dcf821e17a22c8c0431b9d13862708590a22f07949b243178c520c5a65fc0f3197d41f6175907c9077056c41d50f18d06482279fc1f91e7d439e1769232a1af07ec9b44d598c524cda6a7c37f252524ae0ff892a9a0304ac6804ccf83e6333a3b0c10b0ec1206607688189a87022c0478d4f011a350ca528d58a1a31afc0d1803325e20394a6b81f700e941ee3419216a0df1b6c40f48cb8c66232a6cbc08b011a34fa464c4b905e603a23b2c2b50c6e41bc3b286870c4e23249068d96a0df1d944aa48ef8116023c27584f10aa626023b2c08f011a1d943114889846209a23b2c6270d0e351215ac2b50c6e22c41818888856b23bc31b88b10c4e023c044808d056a1d943fd8622a0db204c328506985d209ba4ddc1031375419e118826c900f201c9434e0d8cae383435550658cfe0d5a692c3a507e5116615384588e7b12cc39e46e19a4a1b82831c1ff0af941863e88508a0bf18c458a504ba472425a220c441246a4202820c69f0b5217c254ec5ff0c1a2a727f5c22905ca096a68ac1011a293f86278855c82b307e40ac4f998d02257c7cac5b1006d2c963458b250da53d862ed93728fcf08e43f34e4da1e209e47264f5d8092107c1e34f3f896241ea77dc12b25bd3a6e01083af26ed18f634e85f08c7718ec073863c9cc31b5442587830ffe0ce433385d29c930ba41354859883a11dc02280f3093a0e949be87af269a1ea43e683c50a6e13420aec08b023a07849814061811601a40f286ed26f900a6036840702ba3924030802908321054835937f00da0184724815d0052106420a906b10b241b42c98e5d82ea40e2014c06d00d604dc73184110816398472e80291c0201b40358e630b26394e0bb8e528197032c3844e8181c2037c3204e4589da141a718c6d3240a4a1a6fac74b04b532f609b8d8092f337d42c748e59a46)))) (q (q (ReplayFast.packedGroup 6 0x16c1f45651a4fe4f526a6cd4d0d4d593e18e964d82824bba942c4ed02861424942929eac970bb47d7554faa9e57c2649c6290c5e324ab24d0071da205ac82a564780a20202b22c37d2991590e04880970929590604980970ac156e62708eed2b723c3ab1fc163272958f60b1852d2bea14aab1dc16306ad578eaf095e2ac7319fc6c64b9f973e1cb2b1bc101017958d62d583d50b7d58ce2e385c10b560fa2b18c37d1679478606c91e0ac5f05d40b48e5692cb150c2a289648bd717ac340562d8ac61672b15c1ff072558a634f85f6ac4f11a403a56258b5a09342e051f781a647dab11c1ed255558860ea81d1024a37e2b0fd25d2b6e00daa95c6a12a5558762a18c7c85670a34159561b8ac6367c1ce56198ae24ec40df859ca76315c46a953aba75639f49d88e3eac2f0c74b0555ef848e57bab0ac5710b3913ce1ea84f30a2d584e331836eac23091c541560f85163302938c69d24e158360f892c10445581e36581d4a1f30df4a774f71a29e3dc487c5601910e01dc45f5151812e580287dc6bf2c0d3dce7b591511ef60aac8834f6b9ed60a9c1568f729ed73dac15490fa95a30dfc1be8ad0ac170df41b75397a72e01d2b04c36706a5581eaf09344ab2f066cacb534589ee4d123c3c6cf0f0e0742b02c1a50abd37de9608df6997f011465f55438cfa08d4aa1560383ee4aaa697c0311a5d4e961c881d103aa024c97c8125274a016c03a9601875e00daaf6d5ed17e614e460455ed8a6a57b272ece5d1cc73f4c725816f1f553976aff8e5d1cc557fe0b4816b1d0d0bc617882a2a5f300d401886bf25564be407295fda9b201d2afdc3bb08c51bce379832ca2f71a1c8bd55f985ea09aaafbc7df2a12149aafac4b5080957ce3498d86abe30df41ce55efa9de376c43655b9881a3bdaadbc4ff033656dca848560ab6f156c2ae846503364942ad8d5b9202554fe34f95e10d015186ad8953e94f30df45c946338c660ada536ca7928c229b29c2d5b71d224e1487755ed8a7e2fbaaf5c24710d957a6622837d181d579e0ff852eabcb0d0429655e38d4249c257ecaff0a6a2bf2af0c3252bc1566e03780df2b35269e02b89a6aba72c145918533162d4dfe341937eab6f574cadb55e1864e00daaefd16b1dc609e48a04a7986fe0e1c53c55dd80522252aedc2f704d5319629e854318c955063459540abb31b4c36c869118420df462a4e318d1638c2aebc367097556a6ad494d4aa7f2fac1c38baea9e753cca9f8c9cabab066c2b055d384fe09cc74f55d1898a10caae7c0bf0a5d573676a95cba2c609e489d55c9a656571e35084fb064e1a02ae2c4f5006e052c28955c3816e124aae0d33d2b7f1a8433f83529a831a1c6a055bd8a6a2e5aa76d4ed186231142998c52a9db53b429c8535185556e6adc905aab770c2453155b982d63b82adbd123270a3adaadac05b02a956ce5f08387174d56c61bf837d174136460b28d90ab5f31342b38c52ab5b049c0948680ab57184434b85f6ab235644891827d1d6d56a60f981ceab4f0c7418d8b9aab4b4b6c68555a386124e72ad0c681025a14b2acfc37d22b1564e2639592ab3b36f46d3559b80da03741c98350ab3318bc36053559a9603a40559354ab2f13fc2ae559586fa2962ac9c62f1b4d564613d82851d3d563e31792d498b313342648c58ab1b0c2440b51c7a38e4fbaac5c53d0a8a31a2241c4830d9d562634e85f2ab0f14b46698526a8bf1144a2f8224917b00a445e53a989664ea2ac2c5631a9d560e1ff844eab031a7c2f9557f86fe0e6aabec35d0d6d5496a928836aaf74e6436a46f78d2e1b6c37b5579863655da9f6c20127d955deab58512aaeb1a743408f958b5e3e52ab9c6690a9d21163458844aae30ffc22447a58f4a1c12ab7c22d11cb0b6c4724d5b8d1e356a953d2a70a1555b697d8810a91b0dfca4653a9812e4ea2ab5c13724dd50fe18d943eaad3060c0e755678c2a492a6e4cdc90dad559634292feaac714dc2c555618cc2153aaafc4c912f14f6e29b81450dd649bc3e993daaabb0c14a7c555b82d64132aacc69126d9555e10994c0aaab084c0e4411f823e195aa9ed53d0735554e08481d4aaa34a44aa7cddb065d55363ba8720aa97169434a82590ba55526295852d096a15f2aa3c1cf03a2014c0aa554586364b22aa1c5bf00ba0942aa0d207250d54fe2a08c6aaa7b1bd43cf553b8a762d8aa9cc60d14dd522e3428537291554de088822301ca1392a9ac30915d94abe22a92aeaa6713e41fc83bea24f1a0c8935531860a0c0c546552f896237c2a96c3030ca154ae27c8680aa53129c6f84e0d8c1a0c0c7065527860a205aa92d2830a9d548e00f803102a954863fa881aaa3f0c24526551da9ee546e02b81d2aa334cac2df551787c2170a3f5c7eb1021545634c95138c221ad2a88c14524dd543e0a28332aa1b1fdc42486d8aa1713dc340550989621192a83c3051c1d53ee2d494faaa0b0514963550385ee09a2a80c3ff08a153fe36485c6a92f091c55c47a78a7a525a36fc6df0f4d53f62d485c2a9f70ffc31e54f984260e826b4c68f1ad239129adcb6b16e62de422b935aa9ef073c0e98103017945d600f803507d134ee360877d065a198c69d4e119c221a9a059c635016645d2a7ac635004202cc1f29452a9e714dc29d8c74a0bf18a482f4e618d263982a78c70f2449) (q (ReplayFast.packedGroup 6 0x17f482080db01b2190203ed27b00f90a467a58f5680fb01f406c80d7072d06560488095013b38ac04e8e29054e38b204ec2a905563a3a03ec0970122021c04a80931d56242442b890f133a256c91f89371bb20dec7358eaf1c5e3b7475c8e5b05220a3414980f109420eac0f0811d00fa2f4c98184570e5e02740ca49099d5617f44848e8d131e2542746c0d9005a16a434b949c92133aac7468909131f036406d8645131e3bf2484c0d901b61914484837f1dc93a3606d80d90c824aa26ecc09501263ac4b618e6e931f172c746498586fa02541828dd922d2263c2b38984ad8f024404a8f211e3a0a9c79156c581b6035c04b80930d3201ccb024eab819a006c1124e8d81b2036c32180d9005a09c47544e2b9c563a341568eaaad870dac76d4d6f8c6a35bab60c7df19ca124ab5fc6350b7d390e1f18e431afd512616a82d724034804a2453b9806613f42b093b90ab5472631b83e72391041616a810501755af62d6824d1afd515e1f193eb28ae343ab5dc629294955ee1be957b2be15ae6190813d065d5ade1be8933926657c2b5ac1f11b195ace0d38d28ad63523c2f956af85ba0972b56c48b1a5934a607994a308e234a26a6c68f1a995aae2a18c98ad5328bc0a289daad4f05145c656a58d3e0d6a708c5a50bfe3842b51c1590ab5030602980c0ac9718dc2e055fb82120872af1c4c70cad44aeaf18036a1e712e4b2546f9870e1a3c30383390df2342a753c4f72bf50ce612c83389d2f43cc7538e96a1e743cc13c8275221143ce879827f22555a8618f832ead3f0c24525569d8ace4fbab1bc04b2c6d5a6eafe83af00e95a662778d810a225a5e02d92629ad314d46b456919b02016c288436d870e0c8c1b650758d1e4b3a7a2d69120ea3d12665c2ad002a0024665874aad2b18d42e35693824a04a42ae5691835e3d126f7c231069a37ba918c03f074e11cc918968f81da01e295bc2f30545196e314968f1006187c32f865b256d5a3e426883d0cb21b52ab0d561221e458c139913aaac3558414082772245558687f827b21dd4e662b39203250655843695079a7324ca27e7c599022216727adc6850fed3d267a481ad03523d6a7a4cf49035e41e27abcf571e553f36010807e9f773cc47df81ab1fa53ee67dc81ab1f993d5e7e781ab1f753d167ab81a91e8941d60d69074ad1b18c46d340cb80860ab40658590a6134c24074568b84f2411a9dbd68b276d395e72b817b02de413272bce5702e23b02b45c17b02de4152b44c26f04d60d2411d5687823a0652b42c2390bba09aab41d5ad029d5a068688714acff0eac25083f0acfb034407284e2a9a7129ca69562f86460dba9dcc1f9033938f69dc962f1c790c2e11582a7061559ee02782510c6e16fab3cca3904262832b3bc1090bd159d6086844709ce4d6426f84a7092959ce36d85a0a7c716a49f153f982464fe40b35671911259be02780d304494d8e0859362a9ab53540f781ceacdb0134931566b809a0552b34c1090445599e69983f1001f003c00a88a6a7374564184939aab970bb40c7922e9993104466443bd877a15842ae85c328ef0ebca84433d80ca019c19e45738ae651dc2ad527fa4fe4a7a6adc6871ab52c265248b090c1a2c32584c5fd0d322924ae5924b0d92180c58483ff0b52345c2e083e1274617dab32c6db2495598e35f86ceab97183c57d43bd8cf615742b083bd2a114cce2588462a60b19fc339852aa5cf17fc973517389ea1442400c801109941de27d852c9b6b1a0c8b94aa980ba45423bbc4851b6901ce36d86b4800b01ccac895ca8003022c000800526091c5e314862f1551141e3499077252511763bb8506817f02fc2548526814f07b40498111266501f61d584a100d2023c0f08717285201f49ae937108ba348c0c580a68dd30e9c02486e8acc3025404882cd110d597e2f08cdc9ebb11bc7ae565d894a4df2b2dc49d26f956ae08485a0a94712841d583ee82bf07a40af53ed820e129c24280bb0042118a9dcc17502de3e8a499c9330f3541ee89b8337230d413e07b80789d031eac1e34995a4fe06ca4c8d28b27a925f69cc95f092bb1a644ab4933a78223fa486c14925d523fe18e836e91d3150cb26433986460ce246fc8df11d21a6407080dd121a259a474c6710d421a7446f88e90a2200a449986a111fe19c41f195790c5e2572499c0e101ba2436700857d11e70f746dc48e98bea23a446a907b104a480c700856326c9237e34c86890bea01b40358025003238042b1890d11e6237c29a81551cba080429a94a2921b17d44868e010ac61a24036806b004a00642a18155250e4fb472e490d8d3a1a8434c899512fa0514486893327aa0e1c3b9920322b126260b581691d11227e33e866f06ad17d644f8e810be9258e2d4807100de56aa4a4c6371c8617122fac94900de01c42fa80290c26258a4a4c949019e037c18a89892772264434692cf10621e8c184806d00d6413c762816f0741589617994bd847e0a8a7f5c5ed2bb5030e11480c31fd5343e05b8d0ea39b18e48e64d7f8c6a35fa2c8c0f10b2152de31b96249c0f1afc70392d724ca01d274dc3bb1d350f260238417074a14141e45217809e4a5a157c2af296d0ac690b93d4855f0abc15894bca96f1fdc375879b24fa52dc1d04dad8d0a36b2b2cc05b24da0542b2bc14127a959560a493d4aca7) (ReplayFast.packedGroup 6 0x61e71580fd00d2126c047806b19923c8c74e818726a607740ef81d91e4e3ccc78c80931e6e34346614cc99a0a387407e849b1e6233240c387cc9d3b0b6416d82dd1e423c7cb428f369c5710247948051080e0202527c23904624d8c166438d84623c741c6801f00fe10fc11e8a4e871b08f411c824501aa0424086810b1e460b341c6843f149f10e42e1438d84723c841538f311e5e3c6c2c3803519ce10146c685e10b363cd41408a4e82bb3a5c78f82dd021201a46818f311e520e942e6923d01063c7401c8447045209cc797849d01fe596c0ae87af0f6a3c649ae874525d2096c19a83371e4e38ac1c68f209d2f3cdc17b85dd04d6007c91e4e91888e020a747c64d1e453a3607c80789d170bb40848314889317f408483eb097a3a2c22480829d17014491e4e7d88223cc273cc3471e49220e04688829cd71204a694e3b9e2e148c7994e2f9df63c922abc557255524ae7178f1b097e04ac78c81e503c63ccc793892b1e6d38be0ec8d011e3138b613b809b1e3938ae11582a70492348c2eccd7b11fd064e4599439032517562ec85d49c5310dc7b04e15a9de376ca634dd99bb23bb420a91d09bb310242078f0498cb53cc2a28c6495bb3d1497a4ad386fa29fa568cad115a60e1c56e4d8d8a36148411d4d65a18a39f40b99032921351846b2837d12120dfcade4d65ab6614d45d5838717c92c260b9817902f63e8253cca7905560a9c79e4a799e720aa481f49bf8a6a2d5429a8149141526766228a1102922d6a4cbd5e11b19264e0b2898f8d4214aa4c5c98b137e05144da498b8282050c564498782a6017a4c2ce1d203125fe4bf901f08e63cba4bfc47708de3cb24bdc021080925ce1b38d8c92df25bc887913b04ea3b524b7c96f04fa09dc748496fa1de0a0c74f4969945605144eb495bab2257324a8cf791cf23a224a0c27704fa3a622a6c4ed1aca1532484c37d06fe2e6a471c8e30426082c4d148e3951e08244d648afa71622bc72782791fdd22fe098819c915f22bc13d8e3a91533a5c45f896f11523a5c45f896f1d1d232e135835a91870dfc53c48bf9d2e0a0414182771d3922a613d8e8a913b042c042489b8216020a44cc14928e249ba449c37d24312236107929e911713bca2d485f886a16fa157c4e508a506560a4926e800b00140ca82ae888318d442f41a588823eea0cac195000a222c0d2801b005605540488093039a21948ca93ff0c5225ea445c0050c1a069429e889a834b00ac00d81a511c5217e1f19642834b001430681950122024c0e68909026e3d64937831d111906560ca80050c1a182c44b8635131d065600282af0402001406b80cd0436217c09b94dd06ea0654305888b034a24ec0a28d8b1281222e09b88bf028a362c46141a5860a069242fc00524ba217c44c8893000a115c4454899800a183444e485f800a217c449c60d1131217e002885f11171834454485f8c560014341883d24de200ca4942af8c1a222a10ec31d2591069634194c0832b25cc4658b08810f41e46a74005834a00140438987132621d44bf853701ae0334015801b12b6088c10981550122024c0e68fd302862202043c005034a065449b88811326024404988f70d0e0c7410e81cd121204dc469895b042655441578086843b035c06681a5044506562a38005034a264c06d80d7019a0244015801b0126069c105821d0afa159c7b19083035a053c7ea40238d7e036c06b809701265812002c005005e00ac00d802d032a4dd4011815189de4ac2011c0d901ae17f400d802d0056065406d924b034a08841c980cd0c86497c0a8886506ba008c135927b044a22bc7284195834a06542fe924b04431b2ca6f41958d2e069406b819510ea13bcb4c9548832b033406c8315034a006c015815110ca217c44980cd01ae088401685fd032a094497686cb249522be13e82851fc9065600d80cd00fe024404a82cd032a580442d96c690bf035c0668221012a3ecc7e28871042621ea0cac09501220b340498e351c6e065442f8e2291270ffc002485b85560aa47ee41a58bfa59940d246ed8c72484a0d2c997000a0ffc4b4860f115d021e048809501263d041b58f5480fb18c470a4013863a553a002c07d01b203344a8885b000a0c549764005834a001406680d9061a0a0c1428063012e0244043801b012a00b40498251002643fc882908522063d9487b826b068e0d0c25083ab083603b42e4903f22020fc40f082e30dd9216e365885a910f08240a08fc690b717f492541a5852600142fe8023911a1a6c015801b1116008c0a7807329be1b2c35a40239126035c06680910126008c42d81cd2cca088a011c0d7019a025404981a70412050410d8fb11f8a0dac7e5400586ba0012009c0d9019a006c016830d04a225ba002c02301ae036c06680d9261217f41ca93e50bfa004c06d80d901ae033404b8091012a024c36486cb0db619040d283150abe0b4c00280cd01b20c54449888d130a221a4b7c27d050a0a0c8764951926e22bc4ce807d050618a497288f691471284988429381b2035c1c94187a69a528a0c2c185030e4c0a03ec29324f601f42fe89970d3601cc75580db01b218fc451890f8c6a3762451c02d01b209ac06d80cd09ca243c4518951131625bc18484c91d7d243e4878ea89bb349a44c7c3d92c85243e2e58efc92130dd4952429380fa))) (q (ReplayFast.packedGroup 6 0x92c069812b1e32009401581e503c63ccc7938cc31e6d0e5e2a394d68497002c1258f2702c60e5a125c12b1e32045c0188f370e9e1cbc12584b909663ccc796911706d617ba125c74f0e5e3cdc3f2812b1e32092c78f812f025a00ac0188ce71c5a17242f185d51e563cd445385ef03c6057c08b803306d6220c4d7c1990942151ca6b8f2c914f002c13d827d1e463abc71148358aba535a3a7cf370fca04ac78c81e304963c7c033808b02be0094015800b17a6126407488351e661d3c24e85231e551d3e79b812b1e32078c045815f04963c7c03387e517a600ac012800b093203a441a8f330e9e00c4797828f021a3c8c71182790c86172472385ee906b127c79c47e5804a00ac00580eb07ea03a42568f2e8bdf0a8c790424b9cf2092a170c5e70bde1a02125c03104d1057e79b82e105b2045c018824b095a12dc25c84b31e5e3cac7998f2d106a09c419a8e7d0fca3c5c0af925729451f9601882e105b220d41388ce7025e0d3c1a68f272c4a1f9241ac24b0b9212cc79684b91e6612dc79582e105b2045c018800b05463c841718f27072e435c19a88351e2d092e17082d9004a00ac018800b01d20a8c79082e31e4e09ac1258efa8bd717942f542e19e3e0b8479082d900620a8a3cbce0925b23c922b7c4070b02127c1fa87cf0f2e1344236922d0a8e15bc0f481e503d63c5c78c8e2f1e4d1f961718f208f9705ec78d47bf84f2413a3b0c4b700160bb4757801b000a1d8479a438d888e044c04142b985da4ed20fec10d0105002e6098e230016101c7aa400b9e623494797800b093e3ccc0fe8f1703e600460b88f1a8017004478d800b1e4e07ec030c38d1e2d002e6928f2f07ea0ae40058f1703fa0184799400b935e3c7c6928f2f07ea0b94005446b88d63c72008c9af0022229a1fac0f901fa3a5a15cc5c907ea3cac6928f2f1826388c0068f1b1eae10fc21c8f351e523cc42c38f371e960fd47958d251e5e26bc78f806703ae0ae47ac8bd30f7e1f943e584d108da48b42a3857b0ade3cca7acc3f51e560ed44d78f1f05ca3c9c0fb81ff21690ae66928f2f135e3c7c03381d701c63cb44bf83a709a21f343e587ab0f7e3d7417082dd1e3a3c84791823305720a727abc3f51e5603940688fcd08093d2e046808f1e421cf47964839807e3ca21fac9af1e3e20e478b81fb1e4e0b940eb81f51e32022c6928f2f03de3c6c07e80671e96388c20a849d26a64d3407280e307e93d2e7a58f54998f10246634f4b9a4a3cbc24e88391e2e07d478c808b03ae26bc78f806703de3c6c07e81fb1e4e0b949a9934d01ca038c20383f587ea1724716c6431e6d01860308f3690733cc46928f2f093a26bc78f81711e3600440f681f11c463c6479380f9107134964d78f1f1826388c7ab8f351e963c8c7168c131c46003478d8f311a4a05c478b4d259e963c8c6098e231a4a3d5c79a89af1e3e03440fd809b1e4e3c7411282e5045200847b1825c9a4b1d4ca198f591eae3cd46098e23135e3c7c203843d08863cac79485cb1a493d2e7ab8f351826388c0068f1b135e3c7c0eb827b05ba03ec7ac8407087a110c7958f290b960e94b338c011e953d8e2e485cb243e3caa7accc131eaa388a7abcc131c46111c7aac0d101053d2e06489af1e3e172c252825f1e6607f40ff8f17066e3c9a07bc0fb01ee3a5e78d800d1c45290e7908f1d1e460b341538a42935f26bc78b80d101c6304c7118225003e39e41344e8b868e22224d7c449114f304c711427786223c8a103c1fb2bcd018679880d101c6304c711800d1e3608940b8801f1e2e3c940308f1f068e09a2030cf311826388c0068f1b02e23c5c0fa8f19011607340688225009e3c7402881d705ca08a40308f3504ee3a2c453820729fa26ba745cc131c460344798800d1e3605c478b81f51e320b940308f35010603942e485cb1e5610f4797864d245e3c8a030c17b1c46340c7948083087e111c7958f2f01fa0182609cf311c1205ec0f78f1a88d716ec7944449801a3c6c1c6c1711e6100361c68f2b0022003479a800500d611247978f25247a007c00e846b18263a2caed8f369d17099cae74c13a47a007c0068f35071a3cac2248f2f256a173400894fd04d9240621e8fcd243d0e3679b8011071a3faa3e0c75328663492008c0111e6d098621e8f2e80233c7c0068f3502123a2c79180111e56020c21e815d8c9a3cba008c00d1e6a09ec79884491e5e4ad479483a5082e172c16e85cd1e3a08a4609400d84c23cac79b800d1e620044252849d1e663cbc22387c0802304246818f291d2e3c7c79b8e9d26fa05743da8f1725d20e2419a85cd00223c72130c43f21590046114825b04e600368738f228017079c032833700164d4c996938700220982005c00b001a24027a2ce091c453d0678b834d1e4d092e2ee8f3501aa034406980cd0496388c0868eaf1e7b3a3c797424b845617b479585dd1e6a03ac01e841b050601e437f8f3d0e8a3c8c153824a9e7b044c797803d0b923cf42338f2a9e7b17b479b4d1383d207940ef8f171e32344c78d4f399e5e37fc0868f1b1dfb388c0bd8f309df73c9498f8f1c9dcb10fc0414edd887e17846d984049d63006c04b80cd000a3cb479a807f088e3cbc21f81871e553abe035810b01d13aae20c8f309c57067478c4de1811a0b8c9a94cc992be37820eec64d1e69) (q (ReplayFast.packedGroup 6 0x172438081e91e520eb413093731e6d09860068e2302ba0a6478f84070add07a601f84211d1904b601780071e5601c40ae82991e3e0b740068e2304f203dc031800b09523cdc15c800501d20bcc790808d025a4d4c44187010b92347c9118f28825b3cdc0038f2b00e212a400582b9000a03a417c8f27018f079c0f58e3a80730044005816706823c92017c00d1c4638240038f2b00e20034711815d05323c7c13c80110016339c0b383350a3e148c7988f33093e128c7978f371e5a0ae401783b5266a10bc1798f2102424c5437e87bf1a3e00e479495e11f32488a003c007018e04b2003c00d1c46057414c8f1f04f20b740038f2f03ba03dc75586e0825b04b40368261094207a47964261800e3cbc0ae82991e3e0b740068e2304f203dc00781dd8b9607720f4c0071e5e0034711800b266a3aac0038f2f02ba0a6478f800d1c4609e479b82b905e6172c7908e470ea64c54a1986fd07e600243df400787d6057414c8f1f05ba0034711827901ee002c0038415093a3cdc37085c904c23c8404a82f301d201b478b81e910a60fc20f4c1e703d23c9a130c2991e3e0034711815d04f20b7424e80f7082a1b842e48f3707d6001c13083f683d307a46628f3287e3018c60f426185323c7c116808d093a0034711841502ba0b7413c80f700c6307c24e800d1c4610540ae82991e3e0b7413c826104b61d4c98a86fd0f7e0024676426183ce098214cc29905ee3cda14cc2991e5e01bc0ee800b000a03a42568f368533057417e82991d1e3cd214cc2990bba3cda14cc2991e560574005826b0bde4d3a14ccf370bc2002c25b934e82bb05747914277801a3aac7114261866a24ac78b41dd85723cda0c3c4151d19057607a8f3680c308ec135400d830e17241308061001a3c8a030c261030e17240ae8f2b1e6e018479a800500d6002c0ee8f2f095a4ad40748f2905ee0bcc20683a51e3e3c8413d8c011c8d077603081dc830f018479a818702ba3cac0308f3504ee3c7c2e58f37000a01ac005800d1e46193413d8f2f095a4ad40748f2905e6103479087c11c8d00360ae8f2b1e6e018479a8005001a3c6c035800b05320bb424c8f2f01d23cb41fa849d082612e41d58f3307e216149a687cd09a2387422cc051044909de79b80611e6a0014035800b05ee576c13080e9095a3cbc527864d04ed09860308f35030f042c0868f3c82bb018479a8f370ec23c8c0c3810d02b9061e79b87611e4612dc0308f35000a003478d806b001603a416c82f705e60be478f8f211e4e09ec11681870b9209749c3877108b23c7432682610e35061e79b87611e46018479a818702b911ae03f8db312f5061e086890080c3003478d8061030e3cbc10ac44703f9061e0068f1b0022002c10a81df03b23ccc78c85231e56061c2ab8f2c842b003478d800b042a3c8c7588703001a3c6c796818708d63caa381cf37093312cc1768eae88d70854791810b1dc90856008800b19ce08547958f25087e020c0b3808101aa147c1a080210bbd085610a8f290813014465d4215874a10240068f1b093a3a741fa8f310b0e3c94034800d1e36004400592df1e4e0fbc1cc87b3269a1d049a982150116069c71540079e563c7c16e806907ea126479b84b309723cb4799808f075639f498580110016077c0f48f1b1e2e003471194a30f6a50cc974870308d6001a2f7cf3709663cb425c8f331cfa0eac047806907ea126411c8f2105b64c2c68981e903d63d022f6c4b71e6d175601e80eb02f601e478d827f021e3c8a2b7c2dd0022002c380938704e23824235c33502cd11261d6864d1e6a38a479b43ed8e061f7c2b78f330a46382215ccf311e6a11240868e2305720fb479144499e623cd415c8f231d22388c1f6c7cb095a002c00681111c460fb413c8f1f05ee17749a743ed9e6203dc25683ed08d63c8437e84491e3e0bdca20446b801a388c25685d500f200fc01e846a8bab109420c8f291e56176c66e444980224c5472381210b920cd425f8f17066e0fde5df8f2687db00347118111095a025417981a11c110e361d68e2885733cd41c68e231e62439c3e5429982260ae2017c011005a006c0178097000a3cb479a84a11e56176c21d9374801f34cc00783f6849704c409982e0825b3c5c2248f44802304b478b8f31049600340084007800e01e2138c2790f7e001e003825a8497388c0968e0882bf0bdc2f68271066a22ca096c15f022e00cc0958f190116092c2ea8f3705da0be417982f71e463c9c7908f1f01ee0dac033812d1e56148c79990b51e5a445c2519306825b092c79b82f71e3e17bc1798f21045a057c00e80d305da3c8c3a7825d0b963cd4033812b1e320be4793836b01ee04b42ea808b025e045c6738a43053206643978bd3094a3ccc2928cb48533007412580d31e6e0bdc78f82ed1e461d3c1798f210bde08b40af825d044a388c03380f70baa04ac78c808b0a8e0a6437f9429094212741f68f2d1e5e1efc90d88388533151c1258f3705da0be409582f31e323c9c790836b003a034c79182f71e3e1d3c52185ef045a057c12e85cb1e6a089471180e700664d743d4829929ae16ec7968f290756115c207803f078d1d3e13c82251c4517be1258f3705ee3c7c033812b1e320be479382f31e420dac1768f2301ee1754073808b02be045c019874b270e4c4c4d793528bab) (ReplayFast.packedGroup 6 0x169e2d386de99af09ac91385ad0b812cde2b3890286772cdca018d330d260a5c5c385630ace2e0435f84f71a961e743cc87832406335c5c5869d0b521a0418c833b02b614aa6a5ccd1073534ce53395a3166d1af630a869707fe559c92f86c927fa1af495493810a5e0bdc7454d258c5e501c5b74087841e021a475c62f29c51af62d49381297e17c22d7c2132ac50a5e6fd8b8f0b5e0a5c5b3840d8c2e01ca14bc40d052e27646fd8b8f0d7a158c533807716b20c2410483a10f3a1e643ab920305120914475862727c64d945c548eb881a2d6414b8a67061227646fd8b8f041201dc1d0879b0db61af408f84bd0aee168410d87bf2466042466687f68b5f37ec34c8b8e881b37ec5c78d331bf62e3c2fe8072852f37ec5c786db052e54545c54297852e37ec5c7840d097a59ca206c6bd0ac64d9442686f514ce180c32a830916b10a5e6fd8b8f16b20a5c34d8697280634945c542979bf62e3c36d8dc111e223b435e85751a960b645ac8a67061208642c988eb16ce020c03b840d16f214ec7608f05061e0bac17382e90986133c1528ee11d663a941c1822d052d10365b386bd0ae22d6453383091bf62e3c36d86b50bfa164c10084ef0a223824206803916de18bc2d74e099bf62e3c36d86bd04022d645668e950f32480c35a856326ca18445c54dff831654926fdccdb0d7a158c7808b4906fa2d626d9c1372ad1367e2d48d7e8d7b1af436d8b8f0d162d645338309259e20c43d187891691361e10495f09aef0dd405b962105ad0fde34283f69acb37045b346bd8d7a2d6268fcce31a3e3602699c69714ce180c5c546bd9a6617f466d8b8f0d7a1ad434d835c9a67367c6998b8f0d161a9c6b1c8310f4657c45a44d33aa2a367c5c586912af62d22692d39b14cd347e2778c1e9a273a545664ced8c7640aa673c6310dd5336e3068a6699a30c245334ccba82a57c213bc27723b91d2e7e784e30b3114360a4850c8e8b05240d94249a19241640b78ed6827b18d423083d309290286139822900ce0ab402180890e96332c9b887450dc602842c88249064218bc09e926e99931a742964cc5919e059a2e9c5a50ba529e6ab6864e852f023414b47cb8f9629e479d4cbb89e215c49d88cfd075e32d66888528983f1664a78859c9827043c1114c018a5a048cac34801a2b220042e94bd3861255fa1aac6032a950cc618e833085eb0d541ab82f500c12efe317955e92d31a146b146fb8d065012335c3230cd5160e34387f726d652443cd858307391bce345831d10da25a437987730b061bea591c31d2aed293e2a18d6094871e8caf849af8a0e212442887750f4626bc9ea47818d260c6c34387f724de1e043cd8d87135f05a4af84969a5b635824a0c68727b524ae0a08145140d24064368333114f05040a289f69147473487d488387b25a52429c98f267a058c70f4839a53a21243f2d3c10fb655cc1b7440d896210323e5c09914f240f415690488f8302641548f708f7f034c66847b5806200d46b791748f5b25a40a1814116ed1e5e916846308951dc65f9821317b91d86365859c861703ec1cc836b0615118e25384628ea7128c6fd474f83a2014c0e7474180b201540e94703811e228a370c12928611886254852e8bdf5a8c92945ed9aee4a7a2eac05328dd02ee0818053017516be263811e8b0b013c04045818c5e36d22b7c6872431155e2ab914d223e09d478a455792823aa414190f4897358fc67f44a58b52184ca8b42b18412050415844998b5e10042f84487aa7a1942224c14124dd10361d794d687ef050c6b143f5806600840a743f3828605144ea43f187e2289c0a08b7287e3050c0a289d287df2c8c2648b0c87db14f4b55400b80163df47b682a71ee90db626b8496862f07b4afd42b983f24aaa14cd64905323e940bc8e58853305cc0b68e3e84ef37642108ef684e318e4271426188ae0c5c2a8425d80de001a0f4c7050dfa2064263968e83bb4edc6b2415d86365932096c1492712143208ac6290c4103f6300864e81ef18dc2e240c78ce24ac203cd28b252500fe146836c807318e4ae1402f8cfa19bc1a9401185f241c2007c1532755003624394b28017002c8a982ab2211002e15682a921f9002607e8cda800f08c46644003801a388c70480070006043c78d800d1df9000e798800d1c46000c21580091e5d000e0018f2b0a463ccc798800d1c463c8c0178f1f04f2001c075856f0f9a0024797849f0b021344224864d1c3a3ca479a8f2d1e6e07a42ed83ec80133cc40068e23000e04443e540039e4600bc78f82dd001a388c13c80030dfa1eb498a82770012077412e801507e5002600186fd0f5a09dc791802f1e3e0b740068e23000e09e498a80111e5e045424e83ef002a096c19a84be800700440058167001a388c791802f1e3e09e400380eb019e03340088ce7066a1a840018f330a3a3cc420c85d500f23c7401f8039249a3324794400385ba00347118279000e129400181df1e3637fc73e818704e2002467687528007001c075800d1c46018c00781dd1e5e1054001402f8022002c73c81668007307c0018186800f001c793800d0f2e388a003c02f000e031c795402f805e3c8404a80071e5601c400580f701d20bcc79b40f7800e17b4795402f825a3cbc01780071e56057414c8f1f05ba0034711827901ee018c046888326a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4e22a86d30d0e26bc1be9559103e319c5e5834502a6087c7048f468da728b49718a2a8bdf17bc369837d0d0e5432369c9ff25c627f22f7c1491eb649bc42486630da515ee18e844889731a143438a5e890b1b2c6e040b5a6ca2a4203cc2090025017e365805f1b8201e46b285710ac60dd42f7862f016912063148c80859719f41939518816b02d46fd853d2c3902d64fa8c8f0d164a1c413882f0eea1fd405a8bdf2cae2d3a0cec327265502d669994af17fd01e61ba846100be35942b880790bde1b1c366940705960f6424085c5033a123c24b8f3f016a15c433e84f72c82237c25c8cff0a46054c09a419d87b211842bd857109ee590421d819d088e237c92984b9090a261a240c37500f211846b285710d4213dcb20824f0b6a4f2c87d42cb86ea01e46b2857b00be501c23084f72c821b1c36682cb033a494c24085c70b7e093c45f806d0a4612e245fc67d0d420d9c6ec419d8d420672165c05f0d8e1b2c36683d911060b2c24b424b86fa4e6a0cecd11117e0d9c17a405f9aca15ec03c86a109ee0dd436386cb00be344445f819d0a5a299c1db95f50496175c1ab86b506cd017e6b285710ac60dd403c85ef0c5e13dc365925300be281440f88a38d421b1ca8494672bca4d8202fd25306ea17bc0a980791aca15c446f84f72c821b3423088a30b521f7c25c963f049e0f9405a805f1ade59d424b4a05843e054c1b38c6513ea424c86281a9200d27d64fa8a05139e2fec51244b9897243ea5fdc31d17f538269ac84851b4609da5fdc68b1a664bbc5fd814913e937ee5128c8f99062dc40a48c8e9bb347fc17a4d6580f213dc1ba8d531a22263a170c6c705c20d6a665cccb1ac12f5e308957c8e8b59443a24bbd842608244fd48f3914e4ffa03cc5ef0c5e0dd436588f300f22ef45eb8b3f17f627d40a49495275e35945ff4bd78d9632d45eb8c1b8c524fd25ebcbc10c520a5ca4a89fe978318a460d4bbd8c522fa203cc8f306ea17bc31786cd17822f5c1c38c33169e28145de81490ac601e49ea4bd78bde0dd41c78bc111e60e1c3658cb51bb22f5c6e0835f0c76462a5ebc5ef06ea0e3c5e088f3070e1b2c65a8dd908be118419184f7080a2f5c34c85270a5a158c0ad85069bb31b2c34e94072a262f5e1af94ed230d2f061ba88f313c61b341bd8bbd0ac626be1bd8323135e353a5dec4f71aa6156c0c18d1126f614ac922852f048a0ed4257925b165f171421b85c091e723cc4f1c629052d23ce1ba862f0bde278c3658b2f17222e5c4ee820f29022e846e08b930a6613344798a6a965f2cbc3148bac965f0dd431785ef13c60df427b8bbd041e5adc1ce81830f3215749018b2e977b18a44f64b2f8ac61b624f1c6cb17ae2e945de8b2f13c62e545e081490ae21674100801297af1b2c65a862917ad32d62308cfd0ae2166426b8cb49b8b34442954db98ac651b26b2c2012c29358e17083569a4b1a64b4c852c991f2dc45128c051876349464742e385ca0b8c89045ef86ea36e41f183d509ee366c4ec85ef2a125a4a6a5c3750d8e4724b414cb589ee32d46a9452982a213dc34c8ce31b02492c1f383d50bde498c30885292bea14b24c8c99127d115ce2b885730e9534ee0d495f09a670df44224d25841e004a46fc8df2795344e1ba969313b104c609881a299b713342638c848ba71a442e946538426194a230c46127710ace31682b299ab07cc66a4b6f80622dba663c49d198d126634e84988eef00ecb4744a7894e1dda668c4b32935136636d84d88177071405d4b8f89de5a42062c1f5018912de33686750c7617dc25b86bf24ca4e9c03a4b8b820e5ab25c3c06b242d2e069f795d896f31a1c69d465f8c52197a5b7c01d2b6d2d9e36393a496b31b2cb0c4b498c623832566c16d2bfd299e35f934487b70c94a5440a981520f6a527c6830d0e2e0a521c059252d27660a7815300b636e2179c2f31a7923c6338906484ef09dc6ec84190822102c775427784ee23c4212841d1de923c68e1842b1dcd09de13b91c491db1b6c2cc47f38c6a135c35ec3d9091d194eaf89415149d0cee10781c8852f0a5c19d8b8f170e2d64109854319b6358c355433b8fe6194c35e862f0c622dbc566833b16ce185c6928b8b0c76299c30188f123610cee14b8b87099a0cec5c5860111d923c635991f891db194c5ac88ed19a21952476c297170e2d6440d87f51aad0cee36186c916b223b447886110b52345ca5b91cd07a600dc27d953f06751af632989d916ce185c35e8b8b0c76299c30191f893b3194c14b8b87099a27645c5863b0c02386c83949d98fe60a5c5c384cd0d922d6468b89d916f21a14a6649d98ca60f8c4ec47f38fe6194c6b289d9852e2e1c5b784c90c5e2d6420384df1c26539a3f9cdc113b22d9c14b8b87099a2d2431a8b5904261fcc56692130d7e2e049208a430ff11fce5b38631052e2e1c5ac8213099a18d4329858f29161fcc5bc86f507c647f468b8601171527663298297170e2d644ec820f1b822d9c266858f0ff21e8c68986350ca623b44788d3307c652d4b5e85150cf64d5c27a4d33852e087c5ac8b8713b2083c5bc815302863f4a479c30903911b7e6e294ae8ca70a5c5c3854116ce14dc5bc83d716de13243178b5904261b7c5c092410fe6299c37a83090ca51b7e14b8b870dbe14dc4798b788dbf0a5c5c3854116cd) (ReplayFast.packedGroup 6 0x1b1c02f80012582086c2d0839305d60e3c98c8a2509de14445c78d811716053c16685b72b8d000602f8375086215dc97885750d961b1c59185a1000213bc2888b8f1b024ad409b888f029e00ac091812703264f543be877510621e6c6b0820514221a64b328d25132a56b2102c37d042257c20c9c9f1040a432c84081932071081610282119dc205bc82d420587320dfc72b89dd051e1a84174835a800315dc978856302a62cac3c089f913e2219c4fb88a713b2081410884ed0a12404c7df854d0a461f5c1c0901d0efa128419796a100020c84381478182a628941be87812026228c0ba9665173708547704b2ba1963f4c595837d12552c8e02f8375086215dc978856304022c8c0a98b2b144a57c41be8799166b480c36c4b2b93f227dc45389d909da14240ad9484964708042ba84ef0a222e3c6c08137029e498c0938b2b1a4a4f343508b2306c227744f8837f230d2cae27782010ac61b1c36585210d0226549258b231c622802591c31d0026534450844318d960dd402f845f0b323f3c2ce8201043607bc0f8852f130e054c4ec8431144b2824503892b0af510c61f584bd199657c41be801311461e7482d81452cca1ee40b585fd087610c450949d993e2229c7d590131f7e064e1bf8192932b175c66e498789de489428849098a560fd421b814f096a049c2ef48f3999634cc46fc2012c59228e51b8159145e15ec50047818df223cc4fb46f986fa550236fc18100ee2aea344d3d5041249fa2c1c39d0f361e743ba88291aa915ee9c492c48a5328245038a112876272a22fc3750d963f3c2ce81ed043511269ea820913290566b54814302822dea02fc6cb00be0dd49d88d110ae233f427b86cd0a561664922852f0d3a48943ef843b0b7d017e1ba845f00be13dc0ac86890d421124294857b0b061b7c37c8b232af2277237cc683264251f40a888c28dbf1a0c893853f0dae51f41bf837d16511b5e0a889cc8b070dd402f845f02b21a8422485290d061a242c18b3b16560e1c9b68d9b0ac6344a2c1c4f717f655e45c8457b80be056435084490af60dd402f845f02b21a84294869d0dad15ee27b8bfb2af22e6a294c529171228f462994ab17b114a6a30838f0a52160c36f8a110af62faa36fd47d0df1160e4ed947d16b514a61b08dca88930564350868908be0dd402f844922f61b7c29487811146160a3c0ca110df328043c089ee8b07160c29a91268b07160c50345298fee20dc3cd937911be228c9b685631aa6060c29488ff224e14d45f046dfa2f61b7c37c88dfa8fa228ea308909224d1be64ed88a30a6a274236fcb5b224e14d45a8444988be056434e86a108922e2436bcb85168a4b9c59a444982b21a841ba805f2b4e11244fd8195181111260ac86a12b4e117c1ba805f0d3a11240ca8a3d147227a437c89ac88930564350845f0d3a327464c8bc90df22aba0acc4f702b215742b1845f06ea017c46f8a25191e112436b8d9b09ee2764091852d0dbe2d2c34385410fee2fe442483ff17011b7e591854102a22da236bcd9b026e2e2460e80791479112627b855d0ac6117c1ba805f130e0df422486590d0e1b5c5c486df13b511269b68663196a2e242248a3c996b084c97f4c8f97d62d6c5fdc6870dd649f4a228d9a944b13dc2ae845f06ea017c8bd86eb24fa28944fe8bea944b017c22f856322f62894af4950c944b0dd402f845f0ac628948bd87f70fde16ba512d17b0dd649f464e8b89183a595451e48df8d161a0c27b81590aba158c02f892482b3017c46f81590ac61a0c3fb884927dd287e9f493fb2c2d05661ba88df02b2158c0c1845f00be366c50f4987983a2fac5008b4b041e261a50fd17b0fee1bac41b883f109249f49bc8739143e30745f58a011696452c6074a1f93fa0df4502d40b2c1527f64ce93d516b5237e27b83751b89228e89389da814b348405247c78d8e358a294c5291742518447f4529a7862faca508a0088bf0dd422f84c58d3213dc9d885711b89117e365837508be14a402f84c50f8e2cec4e48b41168a3d6c107879b07420c2452c47c786ea017c22f84c50d9614a43e388df0d0e0dd4365852900be1b0439d87a317c2302410784f726522e5c0a9821f114e3f240d9818324a6228c2ae48df8d9614a426287c70d0e20fc3ea889912822ffc1e18dc117e51f1e4fd894113ed131636584c48cbb30dc1e18c2a898b14a446f84c513a23d6c3cd8a04898b131432e8f5b0f36361a32ecb7506fa083caf8896b0f361e6432c865d2782480c36b8db92c1513165a78b5516a213146e08b4c898b3d6c3f78685078613142998dad0b1e06bc3e348df8a52287cab389fd141a28ac9338a0711be26a24fec31d0d0e27f250fc31d0d0e287c4fec19513f9287e3438a0d143e281c51494e71425283618e951088bf1a64365845f0d6928164ea89f5139527f693386c10f4605045038a2913eb0df494849af841e57c21fbc14107ee19a493749878d0e4bfa46fc24b114d22fe7eb898920751b4e872864d217d17be342868716a1117e1ba805f08bd118633e82f488bf18443658cb5090a117c230869909ee101469285270a5a158c688925308aa17bc3698687106e1b04901877d26ca2f9c620965514191b4e5ab92e3052d17be22a85ef052e4b8c5b28b8516ee275c299820f2ac917be22a8d110bde1b4c60692e31815)) (q (ReplayFast.packedGroup 6 0x57d49ca428f8126036406d800510e2245c4a28645031616cc854421186ea1b1c07d811b04222d6a115d5ad14850846108860b02a22d32108c58129622d3a08dcce31b022e3c27786990422599207dc3750d8e1b2c08d859901f6061634c966502be14bc982843b076e1844672415f8b3a07bc10240fb81f6017c61e8375140e2d44000811b0d9616742cc8c4502be1514613415f97c21a1c10084d7186618bc0a085ec81f7000408d86cb0b3a166402f83750d8e1b340c2815308be08140f781f10a5e4c14922815f0406064c07d818b028625cc1b08fb484071a64b32906f076e10ec67285e12d4a0d720afc53d0a762fac0af8bdc83d3062c0a4874483af52dca8c41938876217a0c2c6cb0b3a166410281ef0a7a14ec2978c4d1852057e21d96648237000402f83750d96158c2bb92f1023630f429e853b189a3704614411b82a61b2c08d8be116a2281c0c5831d028204e4622854503260cbc9378c2704021dcc3bd92fd25061ce4619855108ea06da09cc1410d9659940c9820102f6168410a8e3482371b2c08d853b0a523704501411b8d96046c29e853b17d637045ee411b89da062c2a787dd0fc249f4427811b0a7a27f208dd6550a762d34ab3936516ad03ee5088539140503ae0c58838808f0364af080468193052460740c3965227740a48b9680cb022c2a584a30e19011e35092f7132d000602f83750d8e1b2c1528047171e3604671814f111e0fd4018802b0246049c0928001205e019495a80fb1cea05bc840406580ca338c5c784ef0b32168485085770aea1efc99d8d3107263ebc07581091ea2425c8468e7505be079c01d8239213e4d9c23683d703121274853909d0bc61012000c0471b020dd45c7814f024e048c67184ef0002017c36386cb01861efc07d85990ac615dc2ba8393019217f408d8cdd1a4a4f343508b2506c251848c3411b89de222c2eb8cc881930dd4152805f0002011c6c0888f01861efc3658b8f029e048c07d85990aea15dc698839300620fd4015933b02123ebc0938ce309de15fc064811b23d652c49b3411b8c8604e466440c981d634340648f971f3619347bd40c98236032468c815f08e2206438587cf09a210b48fc415fa37a0b7c8bb411b82be046c24d91f082bf078c0f0905a82731b1c2f186428237046c7828ec10c9a3c3a08dc08b00c600ec9a98239266241ac8de917723de22cc142837f25a103ee9108986818736045c7814f19c61b1c365859d0b42030c29092230b5256b2061cce30b422e2c6c08b8f029e048c2778d25279a1a841b08f88808f000402f83750d960a940a981d70aee15d497880c300da148c0238fbf203a022c034811b0b4206947e993ed05820b241638b8b03b240847fa8fe31ff6406c25083ab05b608ac02480fb030a239208dc06906ea4bc47df806d054a1efc2c9821b249234c41c9902301d6043c725904b000612747fd803b03c60b7c11c8189051e4082023c37525e2054c28483f10316427402382010f7e34c418583932095011e03483750a120fc40c5886525e2054c36585a1034a4fb416082c9058e041c07482d92102427c846908b210e03ec023822b040604e438140c380be0dd40eb857725e2054c00080c325820e4c10d82f92056142408d818b07e1030e02f837503ae15dc978857502a6000436582a501861684100821b01d60424081810f20960c2c7df8fab1ff6408c725800302be00ec7f6833704f222cc38c81e8861714241be814116a64a145a8415f8d8e3efc7d58ffb2046392c00181e300ca0b7c01d823920420a3c0c4881920561274384901d266236340af428f88da11dc9b3901a847311c414740c380be0dd497881532442069404893ed05820b241638b8b020e08e407480c305ee40ac08d81a9219642dc1b5850881870c2c061811ba10205a481740c3811606a408d90392196437485590bb21a642cc03283a7008e0cdc13980c286173f4c7df90131fc63fd47fd8fed04e60c2a11cc15300d621cc73141d786ea000402f845f0d96167410281f10402054c0eb90a5212e3efc368814102861424abd8b5083af1b2c2ce820503de4c1429781f103ae054c218818b07e2404c1be838706d62ea47fa902b0d420d6c11c8fea886314248098fab086204745f1819906fe2e7a284c14102862d02218d0270a964994810428f893606220c9c1b30e6a1cc493e92832285000602f837500021b2c4e489cb0d8e1b3414789db0d3259940c9815309de14445c782119a4a5a6448441939392272c1be89d310c236044e88685032616642d085770aea08043df8d31072657c44b58f8f237a1e6c23c87d1139e4a8472241938422064a147c6cb11e508464e489cb06fa5994837835d02ca0d1480982052442432c0ba8b9a840b3f3c10d859c832727244e5837d03260e3c1ae91868327272c35081930402164c0888ccb0a5e4c1410d89db09520edc0f8966506b610ec2f084048327167472e8563021a34cc4ed8e912cc900061ba86cb0862158c2bb800106f20e3c960821b0b42064c4228a01040a08420c9c6cb086215dc1ba805f00024b0410d85a1071e158c0c98d33040a36044518211acca41bc1a28e911cb9081636584310aee0dd436380012582086c2d0839305d6037c06c838f0d424c640a983f509de14445c795e117161a042db82cc83271b2c218857706ea) (q (ReplayFast.packedGroup 6 0x56c2cc852f248a064a0c4c37b064616742b1820302e2141a078c6cb0f3621241ce88df27d103ae347837b1a9a1a9c10088250b3a480c2b193e88193000405a804300965384061c37b064624a419787750f3605c41ce404b80861b2c0258431016a030c07580c91b0213bc6718c1f0ac60dfc94e8f0110921dd4305815125d62cf2064c0b500860dd41bf8153019103ae5a593af25d608043b9859d24065612064c4310186012c1c7835f2001030e05a843100860dd409b8d8122f60dfc34980c30daa43c442488510fee1e8c324957e81872d2c0648a00808710c402580b50002017c1ba80eb008604dc6c080c2808702d4025837500be000421880eb16522e8434586cd076e1b5402f804b06ea000405a843101d62e6436586cd16522e8423a845f0ada15ac2ce82010b32010c1d0879b0f3a1dd441483331a1609142fe85c727fa1704911940880872ca45d08687008620c436086491a15010e5948ba106ea277439d877d03720ccc02188271a160a04535404391f2010c1c082a501e2062459486870de111d605a804b06ea017c000843101d62ca45d086cd0ac6117e9f783b79092212c3ba87d110520cbc1998d0b0cd209142fe85c727fa0f045ce850b0c0a2e5c0a88b9281d70df422f856301d611d44c889ef17aa062c1db961688eb0df407581371b0211d2075cb33138e03ac59c447588ea05242948bcf0352287a23ac9ef0a7a279222fc6cb0b3a080422f81371b0211d429489ef0d1655ea294c149178e12b60c596b688eb04dc6c08b390a7a2cc222fc37d00262ccc4e38b39253e1a2c97d8730887708240d94431809638121dcc6291eb50ede3c787910fc221449c9430b86121e22168c57713250b0e29e854514250b0672081731f4d0aee0b88e32851f19247804239861226ca101c37d00260e743cd87990e66480c94e816597064a7c4ed411b8c922152025c37500be000405a804b023608e4101815902ca158c1be929d10a21e8c3c48f010c924daa0b2c3750d960592101c04b016a0dd402f8001023608e436582030ac605962ce820502ca07c4982897284070a3c15d853d0406274215dcb8313b608240c2428f86fa0a3a11cc6a109de2e3c6c08137029e048c295856306fa08e4147d3d5166a1dca11cc20313b6151436b420386fa08240c28b8312fa4a720c2c37d03164a7c398920326f2281209cc62f249d046e1ba86c702362e3c6c082030056053a08dc37502a6017c36586c7000206142bb92f10ac641bcb32804b016a0df4242815f0472046c09c4239824214ec52e939b16c9057e30896648273057c55689a9031604e20afc37d06124e6c1588a2a8243297c9cd8b7682370df43658145002608040bd81710b42085472083451c65012e00083750d8e1b2c02582390406046c4fb853b1b8227ca08dc3750d961b1c000804b0472080c08d8b410a76370459e411b816a0dd4365804b0d8e599411c82030a12017c0c2857725e215d40a986cd02420aec160828f02be168424982010f7e0b44343811b058620fc9378a7f14fa1f54334897f0a150b46308864282bf1b2c36382030a1206142ba815302be526c7e04185830a1662147c05f009641bc350828f05a219fc932852c85a3017c025906f051e15dc98c96650d420d6c30882ee85871a1c9ee811b05a10a3e35086c706824da2101d6650d4213bc5c78d8119c64f3cb4c852b1a4a0fd421b85752bc2177a090c0b500965994365800106ea1b1c1528121051e057c2ce8575042a0c2c2918203064e0b0c1d9c15306c32e3c0a7430b8d420c2cb4c815304123f62185d3cd02a60b0a16cc62920e50b0e1048b091c6d080e363851b08760ee42ef415f999e057c982852f040a07c4101428f8d0e1b2c025966506ea16642d085770aea086c9608103021e0b3412283330efa0a3c08d86c0851f1a840a9891111fa338cb2f93cc824304842cc85a10aea1efc32041218d420cd4256864101a60b643df82ed05ee3a440908153171e338cb4c93cd132a0b22090c209110e38dc7e28fc304f208b4090935f1a4508e605a8375003600ac06680d701b2036c43588d9029e086c0a082090c823f62025c04b042324dc1088629125d08460028db4823740947ff40fb8cfa48e2025c3670d96012c2bb81650b3a4c14b5a404b8d420dd4363959b009613bc5c78d8107ea053c16495e1024658fc3e382f480971b2c1ba8001040a15d402f92f1016a1b341528153023614247da804b1c7e018c07d85a1200a086c07c92c10206043c80080031fee078c16f803b047234ac80140fb86ea046c28481530b2608247e4404b86ea054c02f92f10a123ed407d82110096000c0d58fc884231b2c65c85a0823727dc29e8a0081f70dd4084821a816b1b1c07d8211051e0b0c1ba805f0236360409b8b8f016a0cbc3b9877d26f220c41b083b3061628421d9d29b065d0d866858bea85870c6418d831d06c102d6147821101f61b1c16180b506320c6c1b0d347172102d607d8d81026e084405a832e861731340c588ff28c20b26ae3814e858703ec6c0813704224f5405ac773240600142fe828f0d961b1c1ba80fb0236338c6c08b8f09de1b340a894b70b820f5449c803705861f0c2c295c706ce222c60f826d0ac6256c05a428f8b5203ec67183b306ea017c6c08b8f051e19bc9e784ef02a233fc091852b058f) (ReplayFast.packedGroup 6 0x51c6c041338a6e04cc3f787d11c8a0f0468b41338ace16ba098c5410237084c07cc309099a0722077c6cb0d8e0dd40008043018603bc07c89db1392271cab3837b042627341ce85410f421fd4a2740f98d960dd4000804301de1b1c06180f9140227bc18e837b2a8a554465e8a2e81f31b2c34e8bd681df380c51e40eb828a15ea061c9f113962844505831d1c06272c9648a0709de36046718d252496016c16484031329010e07580f90086509c30580eb01f2010c06180ef27aa1dd43cd89f481df017c1ba80c301d603e402180ef02a2280c0988c2881df51ec9ea877326f24a0c18e926f187a281c0c58322818703ac07c831d0086000402f8375054a030c6158c471416251c0a8818b187e13b408d8bab27aa07a43b9877b25064de439c87d51a6a153c1b781b70a16128c0f5838501de347208dc00101f225342fa80eb0086080c627868d063a21543038a8e818700042fa80eb01f20c74021805f27aa1df4418811b0266062c63689830d164bbc0618bd1040632941478ab6826703ac02180f927aa1df441880010bea0dd450b887b02a228a49ff80c313d2080c51c828f1359046e075804301f24f543b993792c2d03e608d80eb000203e4021815117e6182c5e086831209046e075800101f20dd44fd80430d9a30249ff95ed0236184c60c8a830d1a2f0496a411b97821a0c375927d0fa60ccc44c82451af103e61ba80eb008603e409f81330a6a27dc107819f172e1a3c18d921d023649ba0cfc13f06ea03e402180eb026614d44fb819f18161a3453f8607061248120cfc0f9008603ac000813f026614d448f8923040657b2099c37527fe27dc1078132827f03e4075804328f62f8207cc0eb008604fc2a180f91cce2e4207cc375008603ac09f8543232a27c41528335033e2f9c3469455250e209c41787330e4a1fd4052c20b030205fc0d981b90b1e03e401e88b308f202920cfc6a106ea000409f89f100861a8c10f820b028e0d9c7e441478b52352a09fc05f06ea00040758043027e150c4fc8bbd29a2198c943882f0fea367209fc0eb0086083c2a1813382660e84a10879b0cc64e42099d1950c92083c8ca86ab105e1fd40a340f1847e0b32075c00100be0dd40788b4516762d0c5de854301d61fc46ce40eb800203c45a2854306ea2cec5de805f1686010c41487230fa64a1c0bf92c701d61a340ad8b41168e13bc39440f181e2000402f804302662d545be8209253e1ce43d095f0826703c402f80430262194c5a941318416150c341929f0bda1cd439d88290ff21aac323858e81e300041ba89d50a860dd402f89d30002275409889c88193068c099803301e1010e65e805f06ea010c09f83f080870dd40008043197a03ec064865316a104fe0218375000232f407d85370192050c098c13f139503ee1f98b7481e31a8409892f1033e03940fc8d9103ee0b842024043808604dc02f83750d8e03c419e84ef0a2e054427983e706e624e407d814113bd0dce0a0887081f713bcaf0934723fe33fc07d92f101ca07e42028d9086470dcc1918d6a867b03c41ba892a8647186c62140f1828203c2147c68d0c0e1a9a117c20f27b9083630993fc8407184c10140f1841a04dc6c080c900be0dd41be80f10a6a1bcc4d4822f0ace289a117c37d27d23c0442887a305021e22078c68b01920df4000837501e2010c2fa89e910f626b49038d0b0bfa181c1018a38841b1be406442038d8e1b34a5b931b0b5257220c4c5a901ed04fe2b38d3281e304dc351800101e2360463240f1827e03c20a3c64b0b1d04fe10986a300020dd410f8367218903c60008375028a17d40648043026e1b1c0a089e9145221ec277851719960f9c27983e32bc228848ff9679293218ac51d40c9826e360406440eb86ea00045a289c9167a083c266860b09d103260758375139200045a280c9016a1a0c07886eb223220a426484cd26922cfc59e9407168d03c61ba8c1a81d70dd406480eb02922684306911d0c5227fa075c375016a03241ba89f7000230241078a7f0c1a3ad49ee40c986ea04dc6c0800101e2229c5a0404380020dd402180eb019203c629a89fb02922d12064c0eb06ea010c05a800101e205240648b4481e3017c1ba800113f627e44e48d6909da389c1e08d5b048a168c07b40eb86ea010c09b80eb1b0227da075c043026e05046c08b408193083ca2640b593e2050459d40438d1e1a0c000805f06ea0c8c02180b5137e03ac20394a5250e5aec3178827104a1f443bf80c9067a04fc0a4814716a6236c5a784ed1c8a501c33583a90b4e2d5a075c3750002010c05a89bf00be0c8c3478683250e5aec4138825105e4f043e8877f0fea0cf4064813f0292051c5aa8b5311b62d340c584ed1c8a1e14266962f06e619ac1d485650ad2163c1c2822f041a4c0a064c375141d02d602181370d06360405a882720ea2a2a05ac7f7009718a4621404386460dec02191d702d249aa021c17702da491a000c375016a10c4021804b000204dc6c0917b01920dec07886cb0fee03ac100859d0ac60a3c9ce40eb8d1e55ea064c1371b020562000c043016a012c19186cb000210c402f8375019203ac19787730efe004c0b895f281d72e0c4ed818b27861e3c3c8873910a2059446f8d4e8193010c05a804b00be1b2c000843106ea1b3407580c90312080410192470ac6)))) (q (q (ReplayFast.packedGroup 6 0xc8eb3883230662417498f9056866301ac1a6880902460d2c1a78ded019a001a191d67100d60de4191880902460d2c1a780cd01aa5a6c0034323ace201ac69c90572cde242c9088349067e16a406695ad000d0b86a098d71009e08c40359671044a0334069921126560c9c09485eb21d508ae9fe85a9045503ae66f80e701d50b362d081f30b310b263468e10858f1a1c0a489128563185c92f428fa24e10a46da42398c26410210ec4ff0269080e21f8edd0bc200d423580d304d507de922958883d3025446441b381a20394273419f858e49120b2c5390a6a2bfa09fc4f70a5503be42d800281d7044c27340c9a8020a22061c1f909624ab401994d8816b19cc33e85f2814b18bc41b405fa96a19ec6bf4043830624ca000c3750002010c07780b5014a017c51e8a01018628bc6c08213026e004a061c0a500860dd4280815900860dd4052805f01de280405a93d50eea1e6c11c878880bf0004021805f014a02d407780c3183a050416440c38086017c05280b501de083c06180c901d604ce9ef8aba819303bc05a80c32a0a1f443f78537019103aeb2a8c168193083c6ce40c3816a083c000804306ea029407780c30d8e03240758a87043e0d9c0a08fc902660cbc3bd8725027e05445fc413389de0c6418d8ba10d420bd40b1836081d7029405a804300be03bc0758abb02370c2415840eb81de059405a40c9816a083c021805f014a03bc64b84ad181d029605a80ef018600041ba86cb054a04cc06480eb0236083c0a08165043e054c7e4835d066a067c4a095050a6e1f5c3e887270e761df43f780a51201067e6e08bef0a823f4a0b2c1410599046e064800106ea1b2c0618133016a03bc10f815302ca101c08d80ef016a0dd436580c302660324075819f0002087c0a981650a66084c03b9505028a52220cfc9a1043a26a20b2c21302ca14dc0a28fd282cb370450940eb816a032402f800106ea1b2c061813301de05940758485142903ae513821f02a6084c0a280ea82cb03243658375018604cc077805f02ca301c2428c63033e2ab20b2c0c9016a017c0008375018603bc0a4820f0d9604cc10f8153090a03ac0a4820f00262fc2064c05f00020dd436580c3026602d407780c918222adc5188c952caa1dd43cd80f984124f72064c6cb026603244fd8c090292087c0a982091b822fcc075c53b1fa5032636580c9145205142bd853b1b82285a064c18b0282112205ac0ef0186010c000805f06ea1b2c36680b517ca311c5058c53031604cc61f8dc12caa052427687730ef64a0c39c87d51a6a351c285845501320f0424a865c816b02d402f86cb06ea010c6268be3141203bc6e08c29033e2a3205ac043018602d40648c4518aa03bc34381511862180426690730c52315a064c6cb06ea010c06180b501d6000402f80ef02662f840c580f90282082c10f81531f62370406440f98d960dd402180c3016a03ac0998be1031631040778ba70d2a03e447f878b0f060ce454540f9818602d43658375026656ca075ca110266281a05ac537054a0dd407780eb016a4b143eb87d10e4e1fbcaa286872a0a1f5c3ea873b0efa20fc0a293d5066602944f840ef8186000402f83750d9603bc09980f916a22d4c4e58b551676082c0b240f98d960dd406180ef0266000402f80f903ed04ce099924a81f303e45318a6114b2297c47181658a6e4a1207dc1652a762dd207cc6cb01f62d145a0820f1b822cf429980f881f70c2410483a10f361ccc07d413389de36046718d2503d20fd421b95f481f7082407d8dc1026503ee5be80fb253d04ce104813316c22d7c29b81b283ef0dd44cf83750002275410989c90186275c18483a10f32480cacf41e98d3213bc0f441658a8214dc5af4147875a5792077c00100be0dd402186cd01de2d2c4ed8b8303162d6c5c4820f028e1fbc2c684bd099a13245b48b7107ae2dec27687d9013235720a3cb4b13b62e0c0c58b5b1712083c39987db02ca388409b8d8116f503be000804300be2e0c2b38b888187010c000805f01de051c5c48b830ace010c07781471696030c02f8b8303162d6c0008b89041e07dc3f28de483ef2d2c1be8b5a828f0004021837500be03bc06186cd03ee2fac626818b028e267462295af1c421f7493e87d306624b14122820d29d9051e02180ef03ee2fac061805f189a062c0008c530d3a080c3178c3b028e364a101c687273220da0fbc001008603bc06181f704063074147949517410a3e02f80ef0086080c60b80c300023074107828f03ee1a1c36382e10ef61df439c87f50d8206e46ce92410a8211e45fc83d718090b86277832f063247fa101c1f70002010c02f80ef0406030a166d65111190b263448ca8851f07dc000804300be03bc06186cd0406307460b8c0f041e0a3c3cd83a106122a1a147c4ed0fa24b14285853307824c6c5fc4203a7aa1dcc3ba93790f36585c0c589af195107de0a080c283d35a6429541b396c62d7c1079284834730a40cfc20b02824f54aa6813f8a82529a099c54101f1030e02f83750186010c51b80ef8d965452061c69d008600041ba86cb0186544c51e40c38d960dd402180ef0186559c440887f0405030e36583750002010c36380c3026628741ba82130a8203e44d9413386ea1b34365800100861b1c0618133027e284c08dc5411352046c509413f8d3a) (q (ReplayFast.packedGroup 6 0x1f76313949087fb1a7c132809d07fa0be41a947db8bfe2992393c0350e4d1f6631b81d68f9716dc11c47c78c52449a393c03300424af431b87268f8709ac17482ce8f6b2c2c893478f81a6039c272478b8c162a723c2c04f044a001c68685f2890b16a41f384848f031be40a742d189de0b423bfc14b0a2d1d164c5862d28191ca65a2837d16a91c9e00285fd0a0215ec2df47198d3e09441a493228e0710e400393808df31a84b1e46f3841259e2378c533268d1b5e33e86d68dc31614b2385c68daf550c2e0419f8b56067a368c007089d0f361e6854c8d7b58e40304485890a160234ac67f069614c2344c00105a919ae2899691268612ec2c0465d8cf6147cb14432382c60c8a329c4b70be519262b892788c8b21b46ed87888c7b0994b14421d833608720e4c6470c9207221fec69f0be658a41fe86408c5713e42d7461ba8d23602303c4ed254e4f52302c0b703a117de1c3920326f24a4c2b1962f03063f822fac8c31746230c1c38bdc8be3416c770816f219517b661284c9185517ae0698cee8bcb0354072821a88df17942f5847108de3e022f5d18d08ee3e122f2cf87233e11cc8c740dd81ba074a2f1cdd5266e11221c8c375072106360c682ce869f0ab4523401980320d3a170c01905c107a600c81e886470064191419d80320672097c019025d08e600c82388bc3006452140478032011a0ebc01903ad0b2e00c82ca8bbf00643da45dd80321b822ebc0191f2916be00c95748b4f0064429458d80322aa2008c0190021160600c953e8af7006467f456d803245ca053c019014d02fe00c80be8ad7006487945698032587a2b2c01922a1153e00c90fa8a9b0064ae2453380325782294c01926a9141e00c8d6e8a03006499544fd803237ca27ac01920f913a600c8d30895b006466140e9803203a201bc019006d121600c84f488f308241d043f3841205049f343c580320394b3e935087370e6c14582fd265d0e766d0866129490e4631c80b705a90cde34686fa84b3476c8e7854b2135071630c85c081c30c1452340dfa532163a06ed62303a9033e087915a813b0994ac040718226523a037c3a5078901b618d813710a901ae12c86031cc100a631a86bc804f556c7fd402582f205cc7d1401980320fcc19b861706cd0066038802901ba033c036806b0032088c9c780251d0e39749e8848504ea42aa012c5f512c2150c34c896680334e3400c839101ba033c012821b06ea38042ca8db0804b01c40358025073a01b41848e571cf5009600c8071066e0e44012802700de05ac04e80e11ff651641cf8366813b01c401493d880df01bc036968b2099009e00c8071073a0c240b9817b066e01b4818847906cd0066038839d01be033c036806b061a22f41808e57003239ec818817321750066038839d117a0c0406780df061a037403580270436006440781c501c20a7404e40e180e201bc0708173220e09d489440e180de01b481f82752085006606788bd01be0c34036806b0032009c57280e113760a74251c09d1ee605cc3e540e195ca0cdc45e80cf01be0c341c880e100da01ac00c802706ce258ca1b8635017a0a7431f8e0b01390fce013801907e601c4037806b019e037c18682511151121619b80251f5237e21f9c06f00d601c406f80cf062a0cdc1ce806d06120d9c23c895107e638f223cc39101ba033c111839f043511d631b921288d715c499c445fa72a17da038c45f005201c444a8617115501c622f88ab2bba01c4035844f07b2114406780e12cca139222fc3370d460d9a224c375016e18e416b439f86ea18dca1b411982320e7a19bc06d00d6077406f80dd00de01b422f8335072a0cdc83d9054866f037c06e845f066a0e54035839d00de11240b98ec7066e3a7a22fc06d00d60a6409b8201073a566c46a801311f51126036837f20a110c634b86b887e74f4c9d043b78c52193a1cec3b700e201b470093950ac64f2c1ce895c876f24e4038806d1c024e542b1839d12ae0ea630b9664873b0e74a07894e873b38e42fe91c6870b016ca8d43738c2e0f7435a86c91b7d0dbe30b94ff0c2e1ad433785c286c318bc98b434fab5a143c52143498b5a08c42e041ab83aa1b3424b41a9835206b40d58fd08353000c0d48f5e867b19348be4339895e3a9a153c2a71ecd001e0038584866302240478f4c86471a8429693950cee19fc11c42e189ea145a11cd52b2255080e16986c90b41067635f8681025f13fc27e8036800f013c11280d32422001c118812f0bba1794b3d412f833a080c097419dace2013c11280d304724842097c04f044a034c90880070462179cb3d4007809e089406992110b521114027822501a6484421c812f00d608c40029671033a1a7c17095c7000d0b8611280d30cea4e7c2f8422b94aa0c1454a412f825e013c0668224825f0f3c17082f7111208c4aed85e5064608ac027806b26560cc46f7812f00ea54fa198d32b2bb6179469c95c685c308c4035833105c209acafc80d901ce5a6c2db95c88663419c21c85b70c790c8e118875f066209a407383af06450cc61d7823105c209ac073832387b21192115c323045617347eb816d21d10c8e115816902e240a2170c439208108ae170967106460cc401580330252013c118806b02e208948d58e1901a6203c90883490c6e08aa198c04f044a08c403580cd2655) (ReplayFast.packedGroup 6 0x461a35cc6db0d7114c61da853092fb46f477084152375259e0bd90c69273147c1ab472b8d7e1b1403a969b12711c56afa840512ce14aa0edc2ab07dd07660ec81db0e2a4b4c395494d8c76155a319c09f0c6509d613a9148917f0eb492d48b98a963c0a423c8bf02ea05bc7d6442392fa2534217842308523baa270d5b909c2211c45c462ba4e218ac01b497f92fe261480b497d929a25f4212841d1e1125f6778842b23a9259e072870692c707cc9d94961899a131c553494d929a258420f84211e1d2586782842723dd257e63084c918e925764c48e64929f253c74f4957a26e05cc8224953a27a172c8ce494fa262105489a494da3b247442168eec804f253413c8026929b3fb40b59046928f131c1e1809f1f2524e624b8df09173138445c477f8efe24e4216841f1d9124e676a84212321208e4118ecf08223b2a411c419104524de1f184de867b0cf48fc49339556115c55d428d851a49ca497d19d227a172c8d84929abf20d5a3bfd1a71d9e109c8c746f19e16163a279c57b0de10b8622083e30efd02e6721844107c618d4279945300aa0b84b5e80b901aa041ca6b927692470b3465b485b9b02338c67e93b10ae232ec735885a923f112499793eb007208cc2c69597288d245eb0b8d3b27a924464e281491629243604a890981224a02482c09501220b52480c3d71976338a3edc6130fb50e76000839c91fb4d6468282d691ab0f8c6cc45f98c6a4fdcb4a406d8bf21f1c03685450a7a2ee40a88bcc80db17e42a1853d0a8a1f1c347803f0d0601b46218c6919361a9c414837f1e02158c6a682010b36135c6ca8c8080db1f1c347803f09de144c03682968f8f00fc30dc6291b6917e601f87c70c3629d45d688d515b217e414b48d5807e1f1c30d8a75175a1aac41887a3105e1c94413877511aa27b4104847911f60a5a46ac7c70c360a5c46a87a7179923563e3861b007e1aac414868328ae36545e147bb921a0a5a30dc7c7052e1eec01f868f0d4a20c43d188270eea1f1ca1f861b17a62aca30dc03f0d1e1a9441387750c351eee01f868f0d4a209c3ba87c715261eec57b94c3052d1eee3e38a93007e1a3c352882d0f76209c3ba8297287e4baca418c43026e09144a48e4307820f7461c88d5185d23ee0a088fb066517e635588310f4620b43ac8301283a091c14481750bf123ee13f818091f31a0c479c6290fed23c61058af291bf16a444548d98b764faa067c449019e0e4246ac077098e10ca464cf5b14bd230e04193592686554a45ece431afe22ae0a6814b0af5229e03b95d0914718a43754899899a0eda44ac40f1da9223e3df84e88c5b082431643c581c60f1205fc0e7017d067e2d4819e8d2b19cc34a45df805a177a164c6290591141e42785068aef0b442bb435f8c260d7a252c50f094902762d8809c911b044466a488980662dba427c5ab109d0cc604583308f630b5c3d882d4910f00cc74d48818db655f205fc0db017d21fe1748cd681fb18a407e415d8d1e05723e0c2fd0f8100260ef80088f171afcb6246e9811e1ba20b2c1652ba518b610989d482cb2bf40b2853f162117fe340895f0a1e594a200c033080218b21fec3050f110e7636e9662867b0cf48f8403f8bfe18341fe81d714e6075c1fe803f0c1a17f42ff878b02a221fc538839d14ad21fe01f815110fd216e0dd859a8fb70d7ca8194fa87fb00fc2ff860d07fa1e2e3148ac1280e1c5a1fec03f03ae0ff43c5887f1c2d0ff6306803f0fb605441fe47db90b61f6a43fc60d007e17f443d853d07f921eea7d83ff10e23434a2f487394960c145454871a9f60d7c17b93ba90c3082c2c74519a0a205cc76343df87be016428c477f8cf61dfc2bd478b8d3a0ffc2778c011b0118b627c958688bf1a741ff845e86bf1a74991403f8f1600fc35181d706be17f42d4964b0c5a001431b85bf2c6a161425d869d0032360201fc6830c16217c41b937910c2182c3068a47153e00fc53d48618c162182435c5a90f0915de2bb8d1e90cf041ca3f48658d161b52316c5a90c5a17f4a70860b2c9609140eb86830c1a29bc54f8953290518b6316860b0c1a2a5a316c53d0c590e765bc8245073a0f04a7e486183ae54e242fc6290c622c0a316c861048a075c305885f10ca0a5c316912690cb09140eb8e272a7121862fe94fd27fa189c1e0839c90bf2b547138ac690b71a3c18d81450a7a4bba2f9c5d70be515361ea854c90a701f4520484f87a65afa3e1c2ef0f851b463689380890318bc240484b80aa01640ea4845806e15eca9547db8c1a1f6a3eec4fb0df112161ea84848f0b0f8cb5f4719825e156a335ccfd28ce1922329c6290c5e32420ebc1d7000a17f4350815109de2e3c3c594b50a2216a41ea854f0b0252cc03a866b0686194a0ebc60d0d46075c1fe853d0c760d9c8d645bd828a14f4a2a43fd8bfe2ac20ebc5fd0d3e16a41fe87dd03ae16f43c2958283af1f741fe85a90d3e00142fe871903ae0ffc41cc4fb02c614b238cd31b00ba1c623eec6a306ce1f723f2c6bf1b611f763f294e10b5217f441c87dd0b7d20e61fe8585097616a434f85fd10720eb4a21895f27020d2c14c4839800a017429985fd0976160441c8265047120e632e88f0894b04a4ada43fd8d460d9c2fe94fd27fa1b142d48005107212941e7853307fa08e241cd4e10fba1f9629e8545152d))) (q (ReplayFast.packedGroup 6 0x280c0414a5781060434ad54a53a6de4f124a8c6c90d66171a0b5c16b108e22bc4a8828504f605a472a4a25841608246154a2380c601a47654a218d96581c4f4c1d303da59a2017c02f07c65a524f2c1d721e11176330845c937f00148d849a199be4cba369c6d321d51186337846092cb18ec410404787c20f3c023850092930f7445585be8f0f0dd431c80b70f0d06a60d4907f03523d3c7de41658cf619d42d5816491ff52dc01b824f0a0d23564df8a1682cb1a842998165006d011e0b18517008e09aa453c3e72895225e31b85ad049a1712381c567251a4b122b6d24d0ad91be610f86f90e0521c6348856324e9145e350851690031a44400482baa5e169a40acce309de4cf44158a428d731a6c35c47b98f7220523f2c60106c11a96352882d0dea2682278c4f10fc9208e1f185f88fcb1afca4f94c48fbb18c430187dc8fbf18c43eecfb72a591ed6342868716bd1e062d988aa8e3318a43188af68e0718ec6b942398b7e170402e82388df31a14343862d16a11b4631a87868d7b1a1435e46cf8c6218a452946bd8d0e4d6a355c3d307ca14ca329ca3f0292328a324c69b0d7a0d42077c00301de0ab47f8461b83162e0a28bc3272c750e160a683850a2d17ee7cf915f055245fa2b6c23f020914fe04a809105a511160868496879b0f342b643f1a7aa36cc47f43e98a8e48b21c9ccfd0fbe19221a9c0330fb9031e0638372866f1afc932807505d658aa18ac61310e10c4e30986d080cb079403242f5888a1c0a168c1a707e10b2e19282ca84cf14e450341fb8786229a07ac093012e157a055c6a300da00bc50f80ab0b52472407b83d50c6e27a4299820d2c96237c00088fd2bad02ae01785a9143e03dc31b820d00da00048ba869f0f62015c51283e9020a0b3c1d680ab062a03d413385fa82c30dd43f240b18aca1c62017ca23005e0dd431b806d0d46058407b89e904c619f433785ad06ce295c1a9816305e215ec05882d482c3288c017837500da05841f083cf13d214cc01f86a30c760d9c0fd91b0830f1a840b184fb2a9100be0b08151005e0cda0b2c16305e905860178a230d461b740b286a300da288c0178161007e1ed467189651b021a841f383d50296061a0b2c63706ea186436741618d4600bc01f8a230dba05841ba87e505a21aac41387d102c90b4629f8db482cb18dc88e86530d1a05941e0944a82cb120472296bb0c5e321a0b0cb0b223a1a8c0b2950729d900be01781510d4601b4511802f007e05844f4894907aa0f9c2778d810df2186a0b0c6a300da288c017803f0d42338c1688d81171e19ac1ea94b30296058430d802d019a036406d9375072601fc18984e3279a01d446a83410696208c9c288968c370f5435081878a6615ec4f241618d4600fc539402f944601b43518187143e0dd4951863702c20f3c1f08533005e07ee3508637086e098c1b38353040e4c0498e416181ee16b41b381fa805f592c2bd964b0cde18dc1b38a5704c61e04017816114e1098e13187c2830f00fc0c3861b2b15061e0368a23007e1a8c0c38637289618dc335837524da56d451080dc94e718641b391aa9447288c0a88a2307ea01b252bc36708c1288e52b803f144636d20fdc0010f861a84230802f03f60bc4538d301059d288e24089e30ca6281c346862f2d76288a4eece4d13ba3a4a455c67b1156145a19bc03f16160cda230c67b0cea1182535cb0b0fed295e01f8db50a7a1202524c6291c1d290e27783d50df228f61f383d509e5289634f917507d20eb4a1192b70bf51e06a11964b296e0bc401746cf8b8219d436743f59b022e3c27783f50f01288630c944b00ae58ca235d44b0c4e28521d8c16308d5051e1d88146943f2c2c50ac03f1b69282e3148a0a8a9b47242a64a13860a5a7a4a4c0f711562522505c62f1805281e0a492bb27e21a92502c61329f9280e08582d6876f0edc14b49fd898e53ac5b149f58c6e0b5a29fc6290c5e317c29f8c8c84c70bbc131818c93e31a84340852d068a01d24f2c61926861c442ff49d795a62a2a46ac3e707aa4d1c27985b301ae48ec4f240bd93ae037402a80bc8ab3337c2ac80388457235411549ef957e14dc55a4337866e44724f2c095019a036406d934f044a279211ec23d0af6036413549ed812a27920cec57b03392796002809113c90cde19b83ec93d3025404880cd01b24a3a4f2c00b11525982433c8670f1e0b4a4efc9eb01360b4a3c7c78f19bd26ce4d98aab013e29524eece4d1d4609cc75e48d5861223524ecc3d30bf1275e3a094f68dcb180c656413b82761b9246ac30315f102e609b88d501712756318862f1491273e1849420939b135c231499d81ba2674a8e49c78c62549a4e1d5210ca926b600389ad00fd26fe26684c7144117567a48fb9000502ee05d85d50b41177601b85dd024614aa0b5ce3d1f8e39ec0b59030830f2c2c88e403d807a061a4ddc0ef1fb526b69608352932f084c4cb49a1876e4abc403499d80ae02f24cbc2091385037e10980de92bb25740bd81711cb5257673f81732069211e423895d1c9d265677190cd02ea40524c9c993070e0dfc5ef4993972a0df45d24991a8ca26448da841123652646205841d237102f605e80dc931346ac863817120ad02f605e80d1255526160739450820b04141674983ab660df41bf8b9692bf47ec4af45198a32) (q (ReplayFast.packedGroup 6 0x16ec247813d25ad05860ec873e827b1afc17c93a881ef1bbc3c9813d00e900ce31b85bb0d7e039407b80332bfa535c2478793027b4ef441040f78c6e16ecb218675239a00e413d80f7027a19d433b86ef077e01d41f593bd1c0d04f62dd82c5027a039406880e32c86123c1da85a102c2066c66c82172d021d243a687130ef21db439f839928c5085e0688224833751d40b0c66d0cee0a5209ec1f103e607bc33b866d0a6201d207bc5bb0d8e18dc06ec2d3092e4fcc067c793104100e61ba80b7007237543028125019e1bb40b086d12c064be407180e50e560a8c4d040cf807237541ba8605024a033c1c894571bf1033e06786c3007237541ba8605024a024c05b80dd04f60f4c09e8d0f26c250446f440dd807237541ba8605024a112406e844905ce0dd401c8605019e1b0c2ac94bc819f1b0c01c8dd506ea181409280930ce219cc33791cd019e141c07b86ad07b216bc30c40dda87a4aaa067c0cf007237541ba8605024a024c05b827b07a604f468794112555033e01c8dd506ea18140928093016e0e44997827b287a04f49554039816e0dd401c803300420f4c09e8d0f0776037201cc039016e0dd431b80cf09a648ac45295fc819f02dc31b849300722b3406784b1031e247a067c219042e0dd431b8d2b2cc61654acb827b289100e69b78039016e0dd406786dd0dda058490a960d29b253d4b4d803301bb4ddc06e40cfa6de00e4067884f033500e601c811109cd066e4878a1726de535ca6c819a819f185c9e288d9019d285e13d80ce833702dc1ba819b09fe565c0e9888d03e6049c34c93eb18261a042db844893b3504495644e78072343c1ec84e692ff115c32d439b86ea1a1c31780a512d61b049bc820112fd010e021813727aa1dcc3ba93790f360e6c6604043816e0dd46ea81d30402010a4ddc6871b292646342947292ff1df41f8497d8c521a4c2b3927492f730845c6868712f64f5493e86eb0c5232c24bdc1372d4e3604650484b8d0e49cc333926e8f4b171436286808ea30c1c04147458c5218bc62f447392fa1d1453a40a3874e11cc3a987a5014504d633d867d0269128e1c784a30be103be07789ba8e8b10ac20c91b88beb15ecb5f45db82b21d140eb8e0e896f44448b282ad1f190bde425825084d30bdc010897b006600d413487510c7612dc9d685db00ea1d742b285f48ea300844bd88208beb1d44205876e84d300844bd803504d10bde010897b10424eb42fa871284d309a417b882092f74d6403f80d5021a4b0c39549498d46276405546bb8d2e1aea465c6312a591dc635f8cfd0ae22d6424185988e2b13bc34c870599c6144c1ea871518010c0618082b28dcf0c0c15945878c5200fc70742b3848e0acc37395ea86ef071c1bb441d8f461df43c88916881330c41be8bf886df58c45a6427b849e093401b425786ba1a6c1b34229a19a39fc13e90b08277577c09d828504fa449209dceb904f63a82050c22904e6028416e825a801327ac0048257021a461c0bb9001268604ec92f425780120894026900102ee461a09dc43f0812461c7bf9185230221648c14009801204ec02780070b0a089406980d504ae185434b8439277d095e0278225021a161430a957084ab17f4b32413b827617f400486970d6a1b249f1413b801217244f582550c2a2c249a1808315fa042c1a3825706de05dc56c8f8f0276444a1b7c0031ff204ec7ef4257a27e05dc7f44255801217244f58f91222a09548b5813b2282470457b8171068e417212ad2f3144904ee11480a104e65aba037c13b118500260048083044a0144027836e80130d7434d806f13d6080406680090d6a1b243659607035625249a14009840201bc1ae80d504aa1acc30b8008835707540e881252cd500260868409132227ac100934315fa07340d583470b42095c1ba80c50ee249e479f841d0426309454480091859107654d8aff185657bc5b1425793d64d0c0ea42558d36095435a843f12f6020212ac9eb0d96581c0e89343024a10e4671966a835f14b429784f724c101be037966500de1b6c10082150b410026004897e82771b34370406f86ba1a6c037804d121659b40a780d30062049c465406f86ba1bcc47189eb15fa0d1c5928215081200248099011000640342c38859083a403c21f8a16801305dc7c7913f00ce095c12a8041035e02240bb91bd236e11dc65f87090e0a00248df85230f5646dc4c891bb00de0e9409d4b258c0628968e0817720291bceb3c86f30416313a50bca25142d2c8e5918dc320252c8e0bb817b1c812c2604180812686034400e816715fb2bf40b4817120252bf67d3817720b52bde8e0817b02ee05c4771901527f2417217ac2f526352bce85c827b21612b9636586c9061e50f490082d495b318540419167021205dc85c4ad38c22592a02bc05d00ae1ec2566c091012e124a560cecd09c33b4c2a58e688847108c67284e08c8b0c243224aa98d0e18a432d87f7106e21249bc86d90a96585a553c60f2bc52a761c7807492271a1c48945438a8614f455746a7807e1a9a292c51d0a4a4932547c5210a36493253ed5ad1bf10aee72e8b0905762b3472942bb96120aec71b495d86120c0c57745f192ba17c253acedb08223b7a0c7c0e7031d128e2518ad0858356c4160817902da396a539c083042a0424b394a719826038c9194a0393d6) (ReplayFast.packedGroup 6 0x148c21a84392a020eb425a822100d20f641ee80bf00ca2cbc051803706ba19f40c3906306b6038cb4440bf8b6e29f2051c0650ad101a621b924b04421b2c36186c90a42146c29183ad2b5207e479f9549025e4934032c5ad165d018e06982ed2d61011624682711b49010625493e0807b08b40ce90af008a3a7c4ab81ef0446363c0ce90af007a44d40228e9f12ae44dc0bc8fe70e1e1a8403181ef02460ecc0e3922b00ca069c67a93b10b2644e42cb908900823dbc01d80ed288656d489780a32266120c23140658b2e164c67184ef091202fc3a54063833a42bc0228e9f12ae44dc0bc8fe7024607bc67a80692246067485780451d3e255c0f7803d226a045c26a822d01e613f489082db0b2644e42bf913702f23f9c0208f6f01da018c84493b100ca44cc44389cc81e700f489a819d215e045c2c9913909ae15fc0349123008a3a7c4ab913702f23f9c38780411ede03b4031912d2b7e570416f80f2822f067485780451d3e08b42f4895680d3067485780451d3e255c0f7803d226a08b403484d709aa480495f803d226a06748578593227215fc0228e9f12ae44dc0bc8fe70e1e01047b780ed00c644b4adf95c105c603ce0f2855d245a4224032913280d3067485780451d3e373c4ab4045807a44d40ce90af008a164c89c9137256a44bc1738447087a44ec898965d0f5e1ea4a0985cd1fce0f248774045833a42bc02294131fcd01460a9814f02521442022c19d215e44dc0b69677208901060ce90af13d6010201ec03d13d600f40ce90af00833a7c15f8fe712ae014ca16403d808200f410b4041808a44bc1168458807b067485781ef008a44bc116804102ce1c1c00e8fe7007a44dc0bc8e9f087201fa01ecf6f033a42bc0f78041007a059c01582c901e644c4034819d215e07bc3838fe71a0242240d68167022e00c4028912d19d60b14890405183de059c015898509e9010601e819d215e4afc10d913b000a3dbc022912f007a074c0ec81a71fce010428b819d215e07bc662832503420eb4008913700a205e474f41a1a27600141169131082634a489985650b1a01444b78e9f08ce254c17684b30341086e022912f03a63f9c1168d03057d07660ce90af03de08b410d41d38a2e0674857803d008a44bc7b7822d00b60764681829503a6025c8998bf51d3e03cc25e8dfd0e1244f49a6838d2262253ca5142959d3e00ec02d84bd075e0eb48999131129e5acc93141d9808a44bc02d8517007a3dbc0ce90af227600140eb81d3006a0ebc1d691332262498cada84710826497c1e683d118c1074e02d92bf002100f6022912f1ede08b489184591d3e00ec0e981a7226e10ac0bc8fe7052a00f40ec4295910e0eb48998d29226100f60ce90af03a608b4022912f08b23a7c89b81791fce255c38786a1038e048c21581a71ede00ec14a8437226234a489984a5012e44c46c785270bc200f42369476852b448c7b785bb0b7243bc9c282d7069d074e022912f045a116474f913712ae05e4b4b8fe6808b08b402284070842020c74f40459ede11dc1e084bd033a42bc02281d305e64afc14a42f3833a42bc1648e9f08ee0bcc1528cf10e161f3c420857f14e10bce116831105da44f214ad12d0126025404b9089224212441b5891c83a7011474f91231ede0a5423b87091032164415282a921de074c89e42959d3e0f049a687010eee4e1414a8fe700b20bcc663913112ae147c9bb42f39fce048c4ab40459ede11dc02282f30036013c02690ef1fce0e6418b91232ac216440658709002a3a0218bc477008a067485782c9062e1eac1e58505226d0c5e23b80f3033a42bc38487cd197e13440d381ad0afe0c5c8444399845a020c21f913710b244c217cc72103010b2624f913d0ad644e20cec22d033a3a7c164904502d2242c7f342f3845a0892164c2c91fce05dc89b42e7845a020a164c19d1d3e08b440442c5a56e44f215fce9f052b05e489b422d9a1a44f20f2c1e5226d085e4ab8e9e83cb05e467b8fe6807b448c877803d283216420ecc64d227500f674f9385007a43ba0e9c2f3224106760bd913683371e6c87c41618c7646c209ec1d3051634fa097c12f2baa00da07bc897296e185c8ba40dd849a093c0ce40cf8c6a1a6c35f8d170b521aaca85407b9352050452f406786fa2aa2019c1590f5a0b24a0640118a66233a006c675239a00e431b800d109e592c2df83d900220b1424593590e9a1db4326871080231b1c008807f113a034c1d182d280231afc9cb94d709662082006c6370022003412685bb057e4adc0678496801b004401c90d11a861b1c35f86790cea19b433b86370f4a0f641e988fd2d02003416b807b284a2082006d4230e8e019c04a86bf08da0034057848b057a01d43b4876d0e9a126c07f82dd10423d84256875d0ef20eac3a981e519f1004633a91cd0d8e1afc01c863700220b546ef845b001a341403d40118d8e18dc2dd80dd00221bbc03a93bd25ad004601980af00720b1431b85bb2c8619d48e682a5091e066c11286bf24ca4d2c22a96810e921d343b68795264a1d1c410849d045a12cc008871306d6078c4724033815e19d48e68033044a0582019c039058a18dc33a91cd006602bc15280f7027a1afc2dd848f24ca11540cd934b044a1d34b4087490e261db43a187950e8e0dac24e956e83371d7c0038820827b))))) (q (q (q (ReplayFast.packedGroup 6 0x168435e86030035019603280691e2a09fc88f4069850a0a0474c4065a2fe3b14141910a8053002444180ab0016001ca5b80012706592c31b83c107c20f7428085a30b5225ec3e18029013201940828889129a324c5618aab126636ac30f40658132324c14582bd11522b0c555811510161f2423e847f08aa24cc2648cfd157d00a631b94b70002592c2d487c30156168c64982d50516253455a868524e62b0a003c009000e220c055802900170254048800b006718dc344400b800a024404a923b0016234a014c029000e220c0558009006601a42e18a05270616b4aed8e4900c901a601989eb000e220c055800908860f8422c810b021201343f380690d921684115916121fe453c0ed8f7680d317049fe834902ca09b2026c00113e900ce4f58007110602ac004835f0066089422c85c327060544026830f2ac22ad452a8a69028a12dc3f480ee806725ec06980d5021a042c31f9561125e2aac21c946708dd006e585883d100641cc1f787df158624cc6ac40078066013c11280cd0af603742df81510d9a1b243ec80d31a7a17d4585800706be035431f810d0b9a026c4f58009017e16840d5801b0d1a0cf496a8542803701a400d91f480d30fbc2fd80690992028a05fc033009e0894066857b01ba16fc0a886c901a6001c1af80d50c7e04342e6809b001225ec2d080be81bb0024027822506ce10e4003835f060e24bc4bd80dd03ae46c2019c00706be013c0048033087202f4071822506ca0c1c49740e3809e10e405e80dd80da25ea05fc3ed067902f60158031064502a6a3090c081471b9455f40698c062aaa019c00700520d7c027800913d6089404d85cd01a6035469780010c6e0b4c145863f02a25884028803302b2402a019c03f00664022032c22b22c900a60048366803718ec01f897b0c0626cc4f78f9c8013497c34c8009003641dc0b1835c8037002492586c30d921a6492f966500520d240328007089e006c280852f068e48fa032c5c727c617041f0823c80530024b32869924961b240148065272a06bc22c85be80cb599434c837324961b24014966b06be59dc4f5960700ca013c04d8225060e043436988e30de6180c19e8177205901962e385c107c21164066857a8053002492586c30d921a641b99665089e11441ec801b28121704a9b8df9001211441af9665089e0f6434c924b0d921b0c00d92dd09ee0f843659409025e36942e082450f1e12f41b9960716161af409480bf11c625ac1be89d729162a0a00dc44f07c20f6422884ab09ca03340d785010af6147492685c080131a640348009027e354c68080692496002427b855b08aa1a6409f8d5303ea04ac0c1878b07fe0fe41fd966506e61b0c364925f068e0d041a28a670b4616b42bd85010c7611944a888ff015217845c38055061e03a411184532c0e0bec25e86f9051604a436786c10c4a1cec55e89b1281a52b2004c06924961b2c364869924be00241bc801b0a564c1492284fb0b8216fc09783e106ba4e8c1ad401b822e147c92586cb0d861b2434c925f068e058c1a086810b5a00a404a801b019a03644848225061a09444f640298b5a497c004924b0d920ffc932806907f2599434c83730d961b0c2bd850112a2091409a8b8704f637e402a86f908a60c3c24a84bd14d62c2c094879b0e3e02fc4718e948013497c1ae8065249600a406e80692cca1a641b9925f043e054c0519245068e02f421c800912a2026c07940bd964608a2051c3f924be492c36586c30d921a642e085bf0872028c28f82c080cb492c01480dd0d9201a4b32869906e6497c365838f068a0d0cb0681530a56491427d85bf025e10e4187816a8053492c364926500d21b2c361869906e60194071838f052604d40c98a7d2b8e00a409780bc81c70194034924b0d961b0c36486992cca045c11082cb026a16fcae3825d01c504d633d92450b5a169c0628740822f0d7492f40e380ca0374034924b0d961b2434c84390b6e045c09d852b061e13ec09740dd80d2492c36586c924be599406e8065026a16fc33d92450b5a03143a080e2826b0194122869906e612e492586c900d2599436583c107b216dc08b852b09d613ec097899d13aa04dc375927d0fa60ccc285935a825f24343ec411787f2492c36586c30d921a6492f851f01450196034924b0d92497cb3285c700ca2cbc1f0867b01c70d7411085a681bb0ffcb3280dd0d320dcc034966524be492c364838f068a087c0a992450b7e10e415d40dd8c76238c10f90ce817f268c52d82c7151501a6034851b0a460fe434c925f24961b2c36186c9014602fc02c804f08a6223415d40bfa4be1a6492586c90d861b2c1fc851b00d2028c1fd83732cca045c05f80511bf200e4444926112160aba05fd24b24be01a408b835d0d921a6436186cb07f2146c05185bf0cfa2a3c29183ff2cca038caa4964101ba04d410e8f3f043e02fc113843d057504a645787ad281a180c16c4117a4961b0c0348a8f04a103ce57990cc81c7035c0fc8135006d02fe33e8251017e0bbc178835a817f277c433845281470f842db86812a860d74486853280d3146c29183ff07f6492c36586c90d320dccb3285c700ca2cbc441843907c219f4034821f014649842be90631a5a2b9407182a30f6209ac1ad84a28147087c1de9147057501a621b924b0d861b2492f85210a36) (q (ReplayFast.packedGroup 6 0x29ec00985d90402060c6b69673008a50da0d6c5750c4223b20d0c1932cca29cc52e86871b020aec54b8201028a1c744b58627286d06761c786bf04d2589a0c2ca5d151226940c28a9b041e05040ce418583422a5c0c989a51512082436d84c51b0215dc54c8137040a158c0c28a7a834326940a18a89041229740cec01314f5064e550803f1542342c414868311462a7a006c6c30019061e318862f160a00e4630416182c217f4537868717460c240148bb882c329bc0b08bbb06c61a2c30692cf104e20a43ba818713762ec20c3c187007201c456a8bb3048e16f20c3c9e1028240241998153048a21ac017416b8d0e339c123928882c329bc0b5835d08622edc301816082d71a1c36d8ba3176a084c9ee879b0fee18a45dc413f83ae342a079c30901dd018e5aa829714c60c242c38b89001203cc5c2829716aa298c18485871712184434b85a9027e2db44738b6313fa137c307917923ea50f40c780630c81059632c94c8827f298c09f80f3170a183ca038b62827f0a5c3148b55027e1ca4243413fab762d52079c0f30c06298a079c0f31712342c412920302c903ce5aa813f109205ac079801a82d7031c5b18165109a1bd41b094b116d905965aa813fab3e000a09ec1d71b6904d64f194e8825f1a1c318883e8257060c2ec40e1908e0d144ca40c981c22a22060c84f11fd027e9ac80832c8e1112023c303048e0324a634003808e30740048002808f011c0a88002808f006c3d38b448007000c095801b17e6011c541809f15ce0c0c03b82890eaa1dd4a878b44813f2f94541804700062fcc184807705121d6c3ac881d0f3e11e44fd803917fe18bc5534047808e2fca001cbf30006011e3078a8280072d140018a830256006c3428bf3048e2b9c01c804717fd000e5a2812b00362fcc29d800313f609140978c1d027a04d2001c12b003627ec0a48bf30c6e18d40018ae717fe596406084df128d000e4fd812b00362fcc31b863515ce2ffc26f809f0786131c0019327203104f65f993e31832182454141358256006c4fd814917e604d409e813f15061b8403b8e4e827f09144fd812f183a04ac00d8149026a2a0c1238ae7027e1acc68d8159800236c209fca8317e601dc71f93591136013209ec6372c222b9a09ac12b02a504be095801b2bda00fc5038b4482572f945a2868717e652c45ff862f0fee204c5418309154d04a61b38928824b317c5f68afb0dce2d7208bc1bd111d045649589ca821b35fc055410b88da02aa082c3091125002630b800881e70ee414b400b86ce002a077c6c11b4e1e8c25e83a101db0804b3940e98fd60d52071c149132102fe16180be81bb0d041b140d9992e14ec63840bf943a14ec51740a38d22532204dc5ab0b890256350960881231a143438b3080e31e141f18441115501160e8874f020e0112034d3590355019602981250382053a030c375016e04f41c8401b96ea006c5888aaf0d0e30fc604806106120fcc90c8a290c5e010c63e406198120df461f40478c5e131c839403b8b0a280a014c629102d006e61f8c9b18122abc1808b74802b0c141818a5a802318a43188b208017006c1af800b000e002428b84bb007a0184014801103ae1c9c4bd85cb008e0194534803b1f06005401b80591b16000c0a28ab480cb004400d803d00120d7c0eb897b0b96001c4ad827d1d963b5c1fd922e808f006c28b800b00c20044393827b04660a8201dc01b0a2e002c030800706be0044393827b03ae002452a803d12f6172c01d8ecb1d5a3b5c1fd82a9245e3ada01dc01b007a0d7c19a840700ca18ec8ab40158d4208d449c924c802300a400d803d066a001c2038ed5002200547c5806522a900a600384bb0036002c03085170d4201542bd87d9257a0944299924d06ae147c22889a7089d005600880071daa006c1af800b00c200f419a8407046650ac0238f8b232200ec3bb941f24621bf437f916323424c543d482dd04be096c00a83c708da519c39e892e802301a400d800712b6018425d86a1001600a400f8035296e493400894bb0a3e0bac66c811308a100a6030801b0a2e0d7c0058029049e05943ec402980360d7c003895b297600a2034c01b007a001c76a827912b6002c03085170d42002444f835706a21f6419282cb04a23384366805905ee05442ed900880cb2b843bb4061937e036c06c801b06be190a014d22f2361006e0058007080e08c400d85c907fe1f6c19a8a230052024c04a8091012e00147c58ed522aa46848cd909501da59fc25087b3269a49544599057069a46240f18de08053006c2d4800b04621f6c00384bb2b8e0ffc28083150899006e0058231000e002491382ef20ce484406c84bb00c201941a58163108a015402c824f1b16006c0eb8a6914aa00a455a40658016419c003921101b208c402384610b7e18dca0d829880c3002c83380070976484406c8231008e01842df863728360a64350834b0d02147c22740618016419c003921101b208c4004816500b2006c0eb860312f500a60a280031fe60aa47fb401b9daa40240bc91aa8017220c05580090016054455a8685158621ec4bd85a500522954649828d150d002e43d800700161afc27b863b0aae019483482e90d420182005c007001618ec032400b910602ac004897b0052002c0039479297648bc2ab948f10fe01c408786c902a2) (ReplayFast.packedGroup 6 0x22c046810100060dc49e0819b11410406080879b2ab90406044808d0ece06b2062c8db23ca091c44840b7918e084c45d40938072024c06280b7011602344b68003003618bc1b886851965039e48a8d9711b50316045808d127a245431780c39a82236a05bc0b70116023c044808d08f61f149bc8101125a0dc44aa40b78116023c046893d12e2188c406879106e2246a03ac0c506ea07040478089011a1afc6a1807519e6076467d40759a864be435f80b701860bc4151807501ce37c2061cd4325a6023c0468d271b5220ec0618dae818b1b6c0478089011a03146a193c919e636a49e386ef0186167a062c76503f604aca1b81e9037e080c0e180c50576111cb3240c596b20312101c6f7040658dc4d38da50042081c5ac8796840f022c04785ce8407022c044808d1e860cc439e8f52837f50dc36d808b0112023472f81bf1e860cc46688f5283d350dc36d808b01120234b398599059a08640f441fb8eca1b6c09592fd0432135c16684d901160224046943703d3397c0df8f4303d23d4a095c12b11b60ad445894370406081c470412b838207ec0a2814d123214ec6b3812b124d07ee044808d040e24fc46081fb1241081e5ac86db1b02338c1bb81cb0386168490d833084071a140ffc089011a06b4318920c83f7365c3c6861d03590766a2381fa83831d94a1b418ba1a2350a0a6cd7b1b2d045e6dd878c8203023c044808d08f635d431140f191ea1a1c047808d1a8a266a054c2131b39009e013806280ff338c6c0803302a202ec27780a901e2166c387807e81e302a405d94b102a23604b3e8707130d02a600080bb2962338c0a8885b29662a746d883d50c6e2e3c6c0803309de158c9148595015257d429085a90ada56b44868036815301b4649810101525184078950d1bce378c2088ddc820301b468a838f28c211cc078cbf918c231c450e8c790316098203fc5e500fd02a600089852586081c27184fd1bd6080a03fc52f117e14aa019c4ef0a2600040a8803309de0e1403f809301760d94036838f28c2461c763851902f61c3c054407fa4b201fc08081d08127054405d84ef0d32360460080930d8619e41c7924b03b201d2049cce31b0202ec277869918020eb40a581590db608842f081e3022d00ce05d84ef012634046c0814d029607040dd80330d32338c2968b67075a056401b85e10d9207fa019cd810382052c0a6809302a202ec277829304921a742eb80f1246e12ec4458329046a08fc01940f181760a4c124806d071e03c4a308dcc81e3024c6c0814d0296175c34e81c1017613bc4458329046a03c2124cd8102a24d0c1498d81037602ec680863b04910a4e05d8362851b414c767817382e6468a145c363234d09fe30d8b4a81530e3c054402b805a00ac13f42838666278a0e9c1d3097507fe11f868881770a2c0a886752392003435f86c30c6e0a0c00084ef1b0214441ea94b300ea0a3414989f1068a0d0c201898f066e418c0ff853f261e02ec294854d05360934a6d428d80ea13bc146829389764b0403f428d80ea19d44f8834510650a2e31b8ce305060004277934728ba16dc48281c6850b09f40a7428399c60c9c33c80010c6e243451e4281864e0ae46c892aa84ff00dca6f814e8417018c316820b139504a60b1832700621a84094897284fb09f41ee815284fb058c19386a102a60f8c83b819f28ce4e5c2ff41e58d561f2a0c2c6c124de1df418e8333150e091c57540cd8f4e417a00ec3e1079e14cc1ff86130b52079431540078d420ffc0c28613280e00741e783e103ca001c92885012a0203342724279992600e4a5c42718d3a1002136c3a90c6a027a0d5c15313d6504c0d542698a821334430406b870e01aa12fc4f70f6d096e27d95a0844b591c112420d841a31cc29b8c66847b230c3b74233860618ca013d3d50005009601293d71d8100960128026845b01141819534845713bc6004229932e23c44dc4227a496031c3088714844b4d0c28a4223828a26420dec86d000502f605e81bd0bc9051e2df95c70d4208e40a38036843b091c972421b8d0e15bc97286c105fa09143c8960f059d085e1848586841b150429d801a80f701ec0a18145133d07b63fb8849285d045e0638ce3038e1c5202fc05f015502f60f68116803b007405e41fb8d7e27620fcc2f5041907d6300889883cb16c431e41e38b522b4a0edc1e12d0d07661da84af29b2210a0e9c04f1359071e1ee8a4281eb15040fd40d781ae0f12058c0f5016106b63188d48834318a453c418586262812095c4f70db613143b8857281931844a7e4045951201141be8a7a808b011454d8a5d01922a5c2778513026e2a24aa8831d14f5032652e80451536051429b812b153203242b18a8904264aec6e4412b94ba54143eb87a325222a22064ca5d1aa604ac53d40459512064c83781852cca2974539835d008a0dd453d81ad068a37dc0d081370026032472b41a1832659945398a5d1b020aec54b8201034106b60c2804506ea291c53d819320de0d74b328a7314ba06b4363906f2cca1a6409b81cb038e4f543b085f10ee61dd428e834126f21e6c3408cc10f1216d417e8f68808b064cb328a7314ba011438994370c4e29ec18e956b14f601140c9966514e629740d6cd8116462a5c0d0c145002501160c9906f06ba59940c28a7314ba0d140d08137035a))) (q (ReplayFast.packedGroup 6 0x18c0c38c73001e03c468b93e307c6091462d862f25ca000a007c023030e003c6398b6518ce31bc10695050fa21fbc0548c2c801f01ac07c80f127c600940078d2f01e203e49f182450d3606d42d486111a2e01140e0830f252a550c12e895a801f03c407c93e300d616a4122869b004a06d4ae38df908621b2c68b805d0c22008c126890d038208e40f285330cfe329c04684990d2a0a041a58963039e003a012c0f92a2a1b2c361806b008a03c49f185851a2e01742d486110d36571c6fc80b128ba33a4487825d01821974116830f004902c619286d7121a051a011c0f900d603c40ec8d1727c618442d4805d0046033c8ba8ca724da4aa4b1494bf016107663da818718e62d946338c2d008a076450c8145030e2d940b58b0100723174317894083b3061c117879b11e631da035c06b03b203e407893e3048a2f745a692e50c5230ba035c06b008a0c24a4641d9830e2edc61681ed030e2d940c38bb7185a0dfc633868500fa2c040c9862f18ba00e4022830903b107b6a588c5d0c5e064c5b24187840e07b410d8a1b185e061c5fb421b808a18a40f6868711e6204c3fe86030ba61944ac6827325ca2f720f6c1ed0089081e02281ed0436011430182070d0e563401c8744843703e42e482070c760114301825501e20dd412494370436137c2f6823323ea1accb314255808a03e40788375049250dc6eb80390e8a137c8d4958d0bd909264618820846730bc6148c2b299e309210dc039040f081c10d83050b9218ec02286030fbe0c3c6e3421b808a08b43018ac70d0e2c0c42f88f320d9081e5a68aed0d0e1f7402241ed969a0dbc9cd4125860a5912078c63701e2189c31a8045061e08b409284df169a2cf45ae89fd1b7a0412092c22d01e2189c07c8b4d167a0df412a848681e303c461786cd0d921b146d88aed008a08b41598bdc81e31b3436286c91b6218d434386270d821e8c022822d020a4f7410081ed01e204920f6c6cd0d921b146d88ade81e31a1c31386cd107a187412380f1056e244c04c813703aa27ca0c3d59f083a214207cc187142a061c0f682070e8a01b409f88310f4630bc01c8a1b01f201120f6c03f0d06217c3fb81ec840f00fc341862911e607b637d88270d1e04fc0354187830e2da20c9c68703d9061e1038a1d030e30c40c983750c6e2fe4204821a83272c140c98207143a061c9728bf88327091c0c9421d8c3201c2103cc310d0e2fe420e959918c22fe4618841d10a2567c4bd84090b5201143228a85048a1e6c6bf87752caa31aa04ac379012907ee318862915d1078e12287f703af278c4368a0a837b2584022408f9ee2023c1538f76835b054c03d900a811b16a40468ca70b7d05860de806280af16aca5b863704f600dc02b85c680d70584596402f805e1e04086404b80d6062c62281d70d16012c37d41a18d663c3a0c5c04b16a206840c58c4117c24b9412281e283432bbc5458b5103ea2f820c5ca8b0c060684622818b0bde1724621863b0c5207ec10381ad0012309a103c06b03ff1a6c03941fb95162d442f78617184e06b403b8a7310420e7c0a9892b1ca1062e5778be11516180c46581fb102503fe07f849f031506863e38c4280d706846208ba717c201ac54541a1834201b462241a183fe309c101801b099a2a2c3078ba70d26310c4c181a08407184434b888083ff01b40048c4483f71dd4af58b5083eb18c410e41e9a4de19a44b441d9976e28645b28c6718e648d461641d387aa026a0e0c5852c8e17120dfca61042e0a5a00ec01d263506de960872a836b19e40e98d7c835b4c3400d419b833637d203ac0750e19066e03a86e2831701d4684401780ea005a0acc075265904960928044829b2e3c142412ba32222548cd4117a3c209aa080c6870c1e133407440f1848e08ca074c3032d19039e07481f4818b54c4a8f8af081871334aaa40b7815653d4170810c812705148a2408f9ee21f0415590fe811b1a749c0408b8426006a030c13700c1022634286c080eb01d404486a70d1601d2044c82701124b846a84089904e4f0414b8d97125901d603a808d0112050446d408980ea022c04481b7011a236c39c808f011a04bc45d408d811e0234458808d00ea023c0458089041205040d887390f424f74442408d80ea02240468305035a18743cf847880eb01d4431807510de1a1c04781ff10b9023e061809301e2022c04780e7018a252c4c08101003602dc39a87310f064a0c2a8855311de158c33086690d3202ec295890702b6361205bc0c3018a039c05b894a82032604045808f011234d43f1873b1a8e018a073c0c300ea21e4062c0f10db601d40c58158818701d4061887d00ea024c43b808f1009024e03a808f011a024c061887d022e039a061c08b011e02340618d370e6e1cc440193790c460dc449640c38116023448a89550c52030a049c0930189039e03a808b011a21a41b8886e8127023c0468623101a1e4403a808b01ce0dc4434808f011a188c40687910e76022c044837111ae082404940c581e201d4262898c816f022c04482090369024e0a081b080eb01d449a807512b223d4343809311a2022c0468d97029a47949e09379026e09143cd85e3014a25d2049c0750116023447a893523ca091c456407580ea024c04580c5020222dc45880b72d6d031604988bb122a022c04680c48203) (q (ReplayFast.packedGroup 6 0x3246248b53128a01ac065881f19c61b0c0e340cb808a01ac067800f0c12004c0c5810115e200e461a87e50f7203d2064c06b008a032c0c580cf001e2a3430785a90c222d4c34d801300ee051403487111c9e56b46fc95b5019101a60e090ad00d1032e022806b019e003c546860f0c222d4c34d801310d601cc26f8cdb188e01dc0808f0915e202361ba88c2808b01ac0658045011a018c0988a60811b01140468a6100d603cc0af8b7e81e718a418486030ca220743d180450f122d0a06cc3d507ce14ca046c297008b023402240c58c02003a061c541001d01160358013018a030c36d804508ea00e41d4819c808b01ac06186db018a2b5c06c8b0f008a50fa06cc06b0db6089a034c6cd00d10316343806b0d36023406c840d001e03cc062830f149a01dc30780f9161e14ecac98ec104da2c1a07cc06b0d36103446286db2a2a08943a681c719c503ce009803301b201ac009839f0d3610341ba88c3007203cc505837d2cca1c4c308934081e7004c01c806b01b21a6c206800f01e62ab455283c3044503ce06c806b0d361b6c34386b50bfa03ca06cc08d0187030c067800f002600e406c8c850d0e2adc184860f2b2503660098033002600e40678c59001e1a1c10985411aae2efc3f7809318f5030e03580c30197002400740c396320314061408d811a032c00780cf801201aa065c631060a032c30786870d821e8ca7c8ab68197032c1be800302022a02065c631060a121a046c687011a02a62fe89c6811b5994035c06b002601b401f813f104e20b441887750eb21e8c0548039015609140468c4b052e2ae418493dd066603060ba8288811b18a4054806b002600e4055824500da04fc4129203105a1bd44138775066a00fc3458a4927de1b5432780c110da023416f81eb12860e2c0cb80fe818301ac0df8b52815302a4060806b00da04fc413877510da23e460a40c1815203140358587292e2c6a054c06b16a60a5c56583050b0d0236035813f104e1dd40098039015609140468a6110da2a02046c06b002600e40df806b0156091409f88270eea0cb443686632b1e2ff2035c06b191218bc60b8abb149e0414626406b982e004c01c8b1d195602345c14051898e003a022c37f0ee61dd4901879b2c36353a009c045001e004c02880130d06032c054806b015609143d38333027231ea035c045002601ac00780c1144e1fcca03853d08aa28cc4038a348183032c05480c100d6004c022800f04121e9ca558bc707b218d409f836d104e026439981b881970304009868b13a62dcc104853d01b1030600987c7189502c630b81fe80270114007806b07522e0c6268a37028208240098c16808b030405880cb189a08240228141019e09140998332819f02c406580c1008a050406780f9191218bc9338c1681f3101c41140cb818201140a080cf0d16151408d820928aa160ca10928702ba593cb268245104e20bc18f832102161ccc3ba872511f605fc06581e701f206c2096c3590e59046e345860b28aa09140558d9f07c618d462486a5189501160678cbd008903664e78a60808b02c45c1868b0a8a2d4c943882f0e4a030410480450301033e06080b105a2033c5a98b8304121a2c2a29287104e20bc665944d0e661c9421d817f03c2047407c40cf8182033c1e080d90d1615146b0964f104e1f442868c0681b3033c1e080c105a202c42038c4d01b2325c10492b3012604b4286831b06421c843eb817f0e7610ec0f080f9973e0662067c0c105a202c420380cf189a036464b820901261c8436f40f18c5207a2067c54501820b4434580b128aa0914203846a818302c44e98a370a8a030405493ff144d03060588a370d16151494388270eea274c6c08ce3171e04dc14292eb13cd02c6035906f0182033c50480b1080e0d744d583f50612054c0548a270a763fecae5902a819f057c03540c180d6033c36d80f10182380a078cd81019f054c058814100d61b6c0678aad0a76346c1fb86310c5e293455280ef80021522067c1530162050403586db080e01dc067853b0096046c60340cf94ae392a058c06b20de0d74530807716a6274c10493dd0f3a1c8c0588d810183053467140b196e60b4429d818080d703bc0358be316a60c7450480b1189a1a2c47440b180d603bc5f18a0916a62a3400481a280d703bc05889d3168626bc1be8799240601ac4328b8280d702c44e98b4301de26bc3d087f513a6002403540b181de033c06080ef019e27e40588a27128218a451a40b186fa02ec05889c08187150406140cf81e218a40678c1481e31a1c10780230fee1e6c1178a8081df018c0018c471462033e1be83f2818328244d58309291a279a058c9d30d0e01f450440a982820514513408d8dce2aea035c269001d01466c583dd00be0f7c028404580ee2982012c01b028a018a011c37d12d5003e0128187185a03e434c80f9001e01cc2fe8023030e1a1c0228309011a03ba012c00f02be03e2011c0f9030e2d940af800f804601ac007818716ca009427783db11ba1214671402580d6003c05d822d061e08943a64023830e008c6168023001e03e403580f127c618442d48d171276017443596350dc2137c2f6876d09de1602011c0250046011418480a9290e1e6ca7c40a9830e02363148c76804b008c34380450612555c00780f90c2221ac3a2402381f2) (ReplayFast.packedGroup 6 0x45ec41b92b926f2584a077c1a1007203bc4f1917b0fee1e6c05c8d87033903be01c8900801b003436e80ee814701fc03140a1807e06740d08087824a0df432c8663048101b6036803e803b0074106406d8ace18a4a67806d036245ec0cb84ed007202e46ff819c80db533c0d883d7001e133405d819912fa17f443594e4807b028401e405f991a084c61c4055863a0c6c09a403f807e017c31b805500fe0e7201fc05f00aa01fc02f8055031605d40f6803f0346021c05d818080ab051c0f581470316015410b81a3030a0cd40a38627030e062c0b0806d24fa1f4c3ff8297040e5ae4a35832f06665a841e086670cc6091402485c7031217f410688010ba24e6c05182dd074a066a0c2c147030a061a0a3c1870d0a00fc360818b03460a5c20e8146807f0a5c0c5814706fa00fa10bc37d028d06160c0818b06fe015403681a324fa1eea036c18b0f3a2a140364007800e0612107c00704fd0836003897a840f001c32941ff800e257a0fdc00728c107e600395e883db001c90441eb800e52e20f3c00729950796003885683c7001c4bb41d9800e23da0ebc007119907060038bea837f001c64141b9800e2f120dbc007161906c60038b70835b001c61d41a3800e28fa0d0c00716b506760038b4a8333001c59c4197800e2dea0c5c00718ad061e0038ca28303001c5ed4175800e32ba0b0c0071331057e0038bae82bb001c58b414d800e2be20a3c007184504fe0038c04827b001c5754135800e2e82099c007181d04c600389308237001c56d410d800e284207ec007140103260038a868183001c55540bf800e2b3a05ec00714a902e600389da816f001c53440ab800e2a5204fc00714ed026e0038ab480c31bac41b927d26f2018202fc007052e2c9c02f8c2280db001c561405f83ea2b0a02ac00704f100fe0038c230d0e09e403e896b01fa1b04593820126f21df41ba83f0805f18d41e9809a804f565c009400b86060c2457a40078016001c01385a9021a091403680bb0d3e04fc4129203104e1dd427881612d3a004a013c06d000e009c01782450d4600fc1eb821c807f04fc413877510521a0c0eb86ea804f01b409f88270eea001c01f805f048a36d404f80b90505001e0368055001604fc4138775007e04d405b80ab0a8a14d400781610006009c003832b2caa140c51c937f147502de09f882700aa04d43ba868311e63034a0693d4815704fc4138055026a4ffc3e3940c80ab015409f88270eea1a0c01c81e30155027e055824503ad025606a81b680d7108c007405580d604f2020c4572416199430f400b8082002c01f8d0b104e1dd40988db503f6278caf58147284e18a44884041807e1a2c37d800b007e342c41887a3104e4f043ba89e30c52046c0208055028e245c0254055941652c46064041807e342c41887a3001618a408d89e300da18dc41387750d16099c0a49655001e0a0c42a8a0b280e091418c800104c61a8c036809513c9002e0988055013e002c00780ab048a00fc05b82970082569429c8033181902de05582451a1620b437a821706c22d3cad28bde808302ac122803f052e56945f48d0b10621e8c41687590d160c249ee80c128a9002e04f806d00aa02ac35180b709ba18dc1ba890d0d4219ac00595290b7601042da9533107209ea05bc09f00da015405586a3016e18dc1ba890d049e0934099800b0b7616d4094827b2a6613e441540b78c6e184c34f81f92a01027e50f8055807e342c41686f50262027c0078055060618c4147865680ab069c01c8055296204c4009803f1a16209c05b82170c52521c56240b78d160a5c3548b14813f069c01c80550c6a1fcc1ec836d09ae49944f5844a80ab01b402a84d70c6a0f641b68571276202f42cd40558d4601544a485f907ca027c2d9925d0a9d027e31a85c127fa19ec33796410762141a02ac6350d46027c02a83671a5e091431a86bf007e342c41686f5104e1dd427b86a119fa4934128858d0166032425e85b514ce0c6419683b680ab13dc35180b7017e18d469782450d7e00fc68588270eea04c43508cfd249a16341288055092e12f41c991ff06320cb45a489b4816f053403686a109e2017a017c0b70156367c43a802e829b02ec036414790da091402f41398c522aca098c06d027202eca588130827304e4036813f104e1a0c4798ab282731e9c036813f104e278c4644133807219aa098c9d5027904ae2af8012823726c44ff830b141d042e2ad801282033f8400940ff8786003a07ec687106d03e6262801281eb39b42a58ee881cf09dc225800e81b34e140d640cf92461682030c86d27aa091403040cd8a1227dc0a289c881971a84af286808193003c2df877f025616ac2d48ce480e74a541288619046a16ba035c0cd13c5011634d86b6802701140358c4900e6311c0098ba9019e003c54680e7189501ae067800f008a01cc623854100d6545435d86c927c61614546860f00ee0682039c06b1c0a004e02280c91892033c5a9800f00d6004c623854100e6062c2668093102603f46254073819e003c0228013188e1504064894519c6591c3b781c6802701ac07a869b00e6032c02280c9019e25140098ce309de2054a58878101b20f54afa933313e103d603586db008a2a34067800f00ee03240c5853b14ae03ce31d8f108197011403580cb20de311a065c045151a)))) (q (q (ReplayFast.packedGroup 6 0xfe0dd821e804f001430a845e804708a418188e2803b01448b840178d0e066c074400da3be47b41118f06800b006400240078b1211744814005800e0034002810d03421a1404286c10efa59540e0400d810a0014003800d0d0a001405c400d8d0a00fc360879111e6212400686850d821df40a48333107a200c39d801d06fa0e04098819501c65ae4b50884b0cce012430f83a70dd2005c397876306d2198c6a391171249007634292b90cc60652006c03f01fa0df4b0b80670cb61b640c1845500d9001e0258085026607e404d830902ca0412002c03f0086001c0068005032e04cc0df815d03f20e6a002d17b0086001c0068085000a06c409f81e3036e0394033961706fa060c00e85fd0182121a00ec637016e02eca0b8146800b029490193790ff6008c002837d0cbe4ae44bf86d908aa198c2b1824d2c15001600280890efa067409e801d048a543a011cdb70dea41cc32888eb0982132c02882ff06120324052920306fa008cacf897f0db2077c106856300ea184c2d4802703ae07943ec4043810a012c0e08a0d0341007631b83750bfa592c9fe85a300ae2e049668126800f001c0d080dd0381001e02180550d0e021400686c10f463a54100876b060a15bc1be82a503f204fc00e83c101fe032400382470fba04dc15b820d0132035c98d401d810a0c142b7837d020204bc3ea8687010a1b043be946b026e0c142b7837d04221e8c74a82010fee204c3b582b70132075436686c7019209443ee801c80ab06740cb83fd0f460214044400da2f60154042807d00c2003203ec03f22f60154042807d010e04140a64087807e1b9c050407d8156021c05e40558266070401c813d00fa501c02a8185019101f60e08685138e032c10640558d0a271a021c08500fa015405f81fb008604a4095811b1c2a027a095c05503f6064c094c687029a090401f404383f601f434380850086057c34992b8808707ec05f807d02520e6c02181b8825302140c940bf80fa02140e08193026901f60ce800d034206648bd837b00fa02fa093c563004d040612380c881cb06b49e0879b01821e2206ec1f50155035e36681d48197180c06440b78c6e19ec05b87d91b05031e1248ac1044a4664847854b232502ee0a3950900250216314803e80db158c0954041a14647cc2a591e8806705e48d140199b0252c467180190066054403685bb008202ec04281dc81770a2c9a183631d9e061c8d140418032054403681ff06ca0e3c0fd8041040e461a019c01902a200cc036838f06ca07ec9a185188067048c03684ef247e00cc366800103a602ec1f188bd1a021c1c66992cb01ca20d424a40bb80661b1c00c80c70176237c06e803300da048c06380bb0d3a1b2c0a880190196070c3838cd30456035c08083e9049d032e01986c7018e02ec036923f02461a742bd9682818f00cc36681510032229a05dc01900da00cc366923f024605442bd81c48067338c1f183e700da1c3c0918d010e0e053c0688033267d01ce0f9818080573bfc2a58f0680330064063869900da13bc38240198d3201b4a8a86110b5209c436486c30d961b6c6c093570b7e1704015801880db338c0368073018e18441a994b10d4213bc1f383d50b6657dc9cb84f3005a4dd406586b9103e3604365802a80e701b435080bb09de599435a8d810d921b0c36586d72c6a338cb48802b23fe071a036cb8f1b021a8405d84ef00da052c093827d00e616a469787a480e704a40364071a1c2436c2a5907e80db054405d84ef029e05d422088bd00e209141b3806d00e505d605d81e7026e338c1ea817503b213ca0bac07f02ea4e5a0ecc1d924ce084212ac5330d0109460c280510cad03060d683090181093e26f81ff049309248cf424d830604aa11acf13117239da10bc23521aa438c10b8e84846b093411282351d110936741821b21b109268d2854b212107b63ae82350ed902161b1808483bb0f7449b4085a56a12ec020800503da3b4410b919709520eb44de925b1b0213bc04281dd0a46048c2ce85e10d924ff20f6d2b509760104002818703da3b2c25483ad137a496c6c08b8f09de02140ee85230bba39ac1ed810b1d9a3404270408589de2e3c6c085930b2e347c1ed85dc8083021495a8ed52356259c0bc85930b2e402468f91af0a1e010473581bb2342042c2a59094810b469c0428ed5031246aa042d1a7010a04248d5859b131208bc291919a8173003405f80b913c61b043d182091d2908f6051810a801f10cc00742358826003a119c4c3001d08be208800e845b133c0074227881e003a112c415001d088e20c800e843b1084007421b885a003a10bc41b001d083e212800e840f10a400741ed882e003a03bc077001d07ae20f800e836b109c00741a38a76003a0cdc4cd001d062e205800e831310ac0074187885e003a0c2c60f001d06062a3857c82eb151c23441618a8e4aaa009c55d0025051e2b0801281df155400940b789fe004a051c4f7002501fe35f801280db19b40da405b8d8e08f2020c05b050900360ce89e3001a45ec05b400d806601fc031800d033a02e405d81510332003c2fb87ed04d10036009800d00da028a006c19722f600340d88013033a278c6db883f10061f8402040b78342041405b404193c600fc4bf804106d6483a006c9e3007202e400681a101de0674107837d00fe) (q (ReplayFast.packedGroup 6 0x354683803501aa00cc20280b7006a0354019925b080a00c4016801f00ca17cc3648348806704240888103008602f406e80190d92039c2ef9175069200cc249404380860354088810901ce00642dc801f005a00c42bd91750206025401a80bd035e014c2998681008a028a029c031097d010e05b80d501a6044408480e70032190c2dc85bb003e00b4018857b22ea040c04a810f01a200d40678219092608141cb8035005a007c0778043017e0952021c26f06ba0362006c00d00863be41178f0c8087062411291e2808300bc515403381ce0ebc02e80970b7616dc0208019017a030412d8da301ba159413d924d061e028c1cb95b526de085cb0388e30416010c0a288ae8013002406480048013040406480330142095c00480dd00ae00cc9a180e7003217f412b80ab2886054ca9180db096a063c2ee805900a602cc0268b0b01fa12e48394057814200cc12b80c901ba00249a1876d0032015a080c0cf01420024002803326861db400c82572686040407380cf288657d42cc4101819e037402bc5b300ad03f603b803d1e09032601980c901ae002405093430eda006401381a31e0a47bc0da91d12b6a048c0cf95ac81f31b2c0d540f7842614dc0254005aa2a001207ac0f7000903b635d800481d329cc00240e5873e0012071c2b10009037e40f800481bb1ad400240d78d660012067c6db0009032e358800481931abc00240bf8d36001205ec699000902ee34b80048163185c0024065a496001202ac23b022d002600280090032408c0d18027800a0154013801b00960194318809f14965a7c00480770191027e01c848080cb00bc3148a2c80ab0014013801b00aa00cc12b86db2a2a1ad42cc8ab10bfa21c202ac03306ba012c00280b101da027a01fc02f1351009e062800f00961a1c1098d5712f21fe43d193dd0271003e00780c5007e009c02591bd06fa2d02013c03f001e14dc8de8005001e14dc01390230286002429b805506fa084c86f90ad1e0a01dc52c405594b6272c03b8f0513d6161444d808d1f2e446c8bb82ad158900fe01992d9004e003c2bf803f0096084cb0680be807f15fcb068537017e02f4835402780660d740078065019604dc013803f0096297c10980770de100fe019800f00ca0de406581370e0600fc05180130ac6162402a8902804f00cc032835d06860cd400783790196054c0d39435026e009c83580cf0e0600fc05d90a0819f048402540cba86a0de4061853700960d7452f83432736009c5bb4065801e0194062c0a10185019609b800f00ca159c381858900961fe410987a32be22d0205dc1e1023a04b40ed4065817600fc0a98335034e04dc00791bd21420194100858f0fe21c8c0bf811d03b61cb4998857880cb4284a91815321be084c032837503962b144078b3b1f2e446c1b582ad22ba39c414e4065a1be054caa381ab024622d4782403f82a600cc007857f0386019401f81ab2c423c1488d90df02de084c8358a5b068e09d205fd03721be05b40b88fd0817b05a4811400f80c6032c062800f000a297c0d180bd133e02fc3b6839f061e290418291768197031400780770612032405c81a31e0a226c8bb40c9800a02fc3b68ebf073e0c3a062c005016202ea060d665000902fe00286db14ad02f60d3814302a6408a007c00501761a6c20680050096296c0d18077001e03fc5a7826d1e09003e52d818500ee012c0d1800f0f7a206c1db40bb86ba00ca05cc02f13a102de30880048157101400c9442808b0e5c2494033800a00cc00c906f234600f60d180c3003500ce0228ecf006602ac8614033800a01147678033066a02dc0f7801920de497c0b1936f23ee29c48d1861509d245840bc8f87200a548c6fc826b007a443205bc28d008b011486191a302e205dc829900502460064b3540459ba602dc0458005215a504c4f5821f23ee59a4b3b8a2103e2011430a8648816f504c1c4900520a605b48d14033815600cc86140ab82f6468a019c17320a61c3c0199004814b066cace40a18012001204fc309030a047a048d1e723f2088c78a401d830a18bc00e407980ee392a017c00500f20024048833500960c240c280a50c22028405580b700a208b411980b927ba1e6c3ce879f0eea1c8c3ab86f5013e01dc143828904a60b94122802f16d60e0cb5c814102b205f2017c005097a1b6c30886350b4200bc3df9233019e5b04760822f13b902e6104804a816f012c10480050012012c184818527ba1e7c37a86548157012c184801b0336030c19d40a5800a599400d8043043e066c85e80eb21c502860028009030a012c18484870c524e6c64f409f800a00240c2804b0612054c041935911361614686804d1ffe232c4c5409180f2012c184948d000a00240258091013e006c1018bcb13064e6a04fc18503360b645e640798096297c03d807914fd026e0cd80de813303e4002408ba0de0012044c5d50522089c71240879df23bcc2a58e6e810b03140c28a6480fb054c03b81851c9d01060f687108057010403e8085010e06d40158e72810f472c2a59098810b086c0f580f480fb01f410d81eb1ddd01f678381b523a5010611a8259043a010203ad3dd157901b60a2809305f10186921800480af56b4ada40558fde198483040498092015476d820f237501560c582271dc101268db8ed9044646ca021c08b0095) (ReplayFast.packedGroup 6 0x632012c14503461c5c0f440138032028400380b7007200fc03d8153034633b2008c145034607a2006c019001a001c2fe801100a612e40148ab2802300340088a5b148a051431889128023001c00680111482051402a40118d0a02a2006c00d001f006425c8007016e299434889e3016217f449290730ac612f40cd803100c5003600380b1001a003c00c803f00f6068c199877b0faa00da007c007016e02c4072863b104216146c4400d8032001c058800d0072137c0de8027028a0022006c019000e02c403d88e302a6087c01e8fd2800f030400c800d0022001c0a2804b004a084c343800f061201ec01c8aa3018a2efa007c019001a00440038145009600941098687298218a400c809f2819003600c8011000e0514025802504261a1c82f8058800f00640608063002204dc01980070402084c07b80a10336003c26f81fd1baa00aa003c0a10032001c52f8033018202f401e80770025001e0608063000e14dc0228049001a43a40508184809318ec8fc80a101090116aca8a5a806700640038011009e02e2015c30f0069004e00c80dd006600ac042800d1d0d001e00c80110182018c00380b900f6050c29b8115061201240354007808a001c00980a100d9004e00c84b910a6296a003c01906ea00440608063026e021c003804d166e240c00780a30ac6004c08584a703aa47dc053404d8182018c024c0a10335001e04380070d2219641ba80c100c6158c2b3807f014608f4024800d14e247dcb06805d00ce04ec532404980320dd400880c1008a018c09b8dd503aa27ac2538069001e1934323804c800f006400880c100c604dc0378201042637540258049169e001c05080fe80df018c2c58b350fd901b605f808f061e01dc0c2806f006a010c761401181420042019c019017a03740158f0e802302f40088073011e01b452d807701820064031819b00121bc426f80eb14a600cc105406d817a023c03e808b00ee0614036808901824d0c5388e88811702f4047801101162962047c019007a033c06e408b86fa0044060809b00c501f600882130182018a039c0a101820064187801100c600f40cd800914a607f401a8213008642f46af81c9298100d65628a5b060600d2008c0c10032022c008804b00e614dc0f4862701e218bc5498c39014200e4370807c81170064008804b00e614dc38c81e880e700440458019009601cc0f4408b8c523142044c30900da01d69a1803480db0c240c2807911363ff202fc20900d900d603b8ec08023006406080730032030401a801b01261e6c0f480f100ea0824008862f147600e402f403580321a1c1098045010e2efc04494f927ba00d4439803f00722a8a044c2130f3a1e8439187f502fe36742c5815b0146158c4c7408780320304039c0a1007900d64a08093006901c60cd8051186d01ae10981191aad00be01789f6804302840d14005800a0082034c0e10041019eb44802080c3035c010400d816e003202ec9eb282627a202cc04b00a6530202bc14515890036010800d06b9014e509804a801b008405d80dd019e087c11086c30d920034029833f04ca179c11c40538176037406791f726de00340298641017602d40fb962b06b5014e01080bb01ba1b0c1a0851f28b9003601080bb01ba033c9b791f7001a0d1c9df404f819a050c1be8114809b4864024c4c9169d01161ae802080870c141848a40806f4b1404c40358fde53e43258d56806718e46bb402b93d603e451040238032012a005c00b14a20c1454840038e364a5495e8d2f009e000c01b402181c603b404580190c7600f48d6400d817a14b429780730145001601980652c8e032c2fe858500660014018934326b242b404080210106226c06880d5009a1014a0485270b8a01a405186270c6a097c1cb800d00560024038802500460292019c6c901ae1b82018c0cf0b3100b6025802f14564e6c01f40038006007c040402b83362352006c1a5052208bc0d44003806a035400192c12bfa01140358405006603440698031003e006405e80c10bbe08dc9268641014605840158157001a0614048400d91c601ec7ec4003808a010c06a800305de014c00f8035005a14cc05f80310af64b04afe868100320124202803301a206bc05183470a3a05841cb80df02aa031c36486cb0226041ca6a82cf011e2b744e289b51372019c4db400380a6007c01a802d008614cc05f8031008a15ec06a92c12bfa1a040698019009210141ad82430a3a028c02b8cdf01ce00341e08567004a000a02bc0d3053e013405780f480a7007c01a802d008614cc05f8031008a15ec06a92c12bfa1a0406986430032101401980d1048a08c42dd827b06b6039c187852502aa041c0518161072e02240e6805300f6267c02ac6cf1225012600f8035005a010c29980bf01aa011401892c12bfa012402a823f249a536a024c0cf00923f3a029c077010e3c440d1818b12ba014a024c51d0066007c018801902aa0aea001c00300c6181c00d40438092011406a8031006a034420280bd0085012600c80cf0066168406880d3072a035401a8045080a044c26d80f522ea0124536898315a2264c07f830300a5011605b804480a73aec8b6822322dd011606a80d3008a190404e404586ba0182021c167035d00ae33f80dd0d961b0c0e781d1020e02b42ff80e70a360ce401580a28067))) (q (ReplayFast.packedGroup 4 0x640d1804a804b006400780a10026012c2e4811502a601dc0d18e4b0ea240aa009c0190026000c05080070b9200f4074802512ca0392012c0190142068c2e4802d06fa00ba009c00f014201dc2e483090025008626f80fc803f008403b805e802b01d47fd40038002003400f85c90142000c0d18014800702842e48003004201dc079401f801e001400f85fd00c9007e00c801f0096000434389c715c5007e00c824b0095001603080068003003c0508001000e02dc1848005002b01dc009c0132b96226c7884013a2fa1d4476040118612066c4e18d56800b0064002830f0002010c00380b7016203ec0d1807715922ddc3ee80e91999001600380190162000407d80e9034602e407283090e9a06444104001814200640008ac50c62296c1818007016e2d5c187804b1ba2204490193650ac6068c01a82150009000652d8007016e2d5c00080190c6e001c05885c9009618ec01d807703463c42001c003000e02c49a14003800e02c400c8053001e001c9ac80030102020c00f81a301a60c240088fe3028a005402b401184e6004414e8f6a8023015c7f680b704d5003e007800d8032001c00680b70022012c5258ab10d22049453f4011801a1b3c00380b10021003600c800d048a02840098025007e2a8c1ba8051004e17ac31b80f50546) (q (ReplayFast.packedGroup 3 0x11c18e800e8023001c05b8003004a00040068687007200740134009800200340a281a3000a0c3c00a4005834600040a28005000e0034074876f00f203940104005800e02dc000800d0d0e000c0028c4f0032051400f816b003a28e458f8039191500160618007016e17f4000800d0006066c0088023028a01dc00486f1002e294c0d984df0de6001457a40118002003406180070bfa004200cc019003500160028786804f006463f402580320102010c01902a5004e00c8b12801f006460540038032003c001802500720284009808d004e016c07280710041009601280190002004c0258149014217240a98ced004f) (ReplayFast.packedGroup 1 0x142001c05b80030002008c002800b00110006000800d00ee001c05b85fd00060c2400480110026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38993 : (runProg 6 (evenMask 217) (s38993,get4 s38993 0) p38993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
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
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h55 h56 h63 h64 h76 h84 h90 h93 h96 h107 h108 h110 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38993 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R Z7128 u28 28),(R u1 Z3 1)⟩,⟨Z758,(R Z4977 u93 93),Z758,Z758⟩,⟨(R u107 Z1805 107),(R Z5537 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2672 56),(R Z6640 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4116,(R Z7303 u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨Z983,(R (R Z5107 u84 84) u93 93),Z983,Z983⟩,⟨Z1951,(R Z5713 u117 117),Z1951,Z1951⟩,⟨(R (R u121 Z2964 121) u122 122),Z6785,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z4328,Z7513,(R u71 Z361 71)⟩,⟨Z1193,Z5253,Z1193,Z1193⟩,⟨Z2136,Z6092,Z2136,Z2136⟩,⟨Z3353,(R Z6870 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4623,(R Z7733 u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u63 Z1562 63),(R (R Z5393 u90 90) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2459,Z6376,Z2459,Z2459⟩,⟨Z3574,(R Z6993 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3835,(R Z7159 u108 108),(R u65 Z23 65)⟩,⟨(R Z808 u96 96),Z5005,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1831,(R Z5579 u93 93),Z1831,Z1831⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6712 u55 55),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨Z268,(R Z4163 u84 84),(R Z7388 u108 108),Z268⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5136 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5781,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6809,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4383 u93 93),(R Z7568 u28 28),(R u1 Z405 1)⟩,⟨(R u57 Z1245 57),(R Z5294 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2232 107),Z6176,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3433,Z6889,Z3433,Z3433⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4907 u84 84) u93 93),(R Z7757 u28 28),(R Z649 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5429 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6452,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3618,Z7038,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R Z7211 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R (R Z5057 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1856,(R Z5612 u96 96),Z1856,Z1856⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6739,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z298,Z4215,(R Z7444 u28 28),Z298⟩,⟨Z1110,(R (R Z5183 u84 84) u117 117),Z1110,Z1110⟩,⟨(R u56 Z2033 56),Z5964,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6835 u108 108),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4432 u96 96),Z7603,(R u12 Z452 12)⟩,⟨Z1370,(R (R Z5330 u90 90) u93 93),Z1370,Z1370⟩,⟨(R u12 Z2260 12),Z6244,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3472,Z6917,Z3472,Z3472⟩⟩,⟨⟨Z683,Z4929,(R Z7792 u108 108),Z683⟩,⟨Z1712,Z5457,Z1712,Z1712⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6520 u108 108),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3663,(R Z7067 u55 55),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,(R Z4058 u90 90),(R Z7268 u108 108),Z88⟩,⟨Z943,(R (R Z5080 u84 84) u90 90),Z943,Z943⟩,⟨Z1902,Z5661,Z1902,Z1902⟩,⟨(R u57 Z2940 57),Z6759,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4275 u90 90),Z7480,(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R Z5224 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,Z6020,Z2078,Z2078⟩,⟨Z3318,(R Z6852 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z531,Z4474,(R Z7692 u28 28),Z531⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5355 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2346 u110 110),Z6308,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3522,(R Z6942 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),Z4954,Z7825,(R u7 Z716 7)⟩,⟨(R u114 Z1754 114),(R (R Z5511 u93 93) u96 96),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2649,Z6580,Z2649,Z2649⟩,⟨Z3739,Z7090,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R Z7135 u28 28),(R u1 Z7 1)⟩,⟨(R u12 Z770 12),(R Z4983 u96 96),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1819,(R Z5544 u93 93),Z1819,Z1819⟩,⟨Z2676,Z6656,Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4127 u84 84) u90 90),(R Z7322 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z996 u28 28),(R (R Z5115 u84 84) u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1962,Z5730,Z1962,Z1962⟩,⟨Z3018,Z6791,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),Z4352,Z7520,(R u71 Z365 71)⟩,⟨(R u56 Z1200 56),Z5263,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2159 u46 46),Z6112,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3375,Z6876,Z3375,Z3375⟩⟩,⟨⟨Z606,Z4654,(R Z7739 u28 28),Z606⟩,⟨(R u63 Z1568 63),(R Z5401 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6400 u55 55),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3591,(R (R Z6997 u28 28) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R Z7168 u108 108),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z5014,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1835,(R Z5590 u96 96),Z1835,Z1835⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6717,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z286,(R (R Z4176 u84 84) u117 117),(R Z7397 u55 55),Z286⟩,⟨Z1079,(R (R Z5144 u84 84) u117 117),Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z5821,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6817 u55 55),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4392 u93 93),(R Z7584 u108 108),(R u65 Z422 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5313 u90 90) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6192,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3441,Z6893,Z3441,Z3441⟩⟩,⟨⟨Z653,(R Z4911 u84 84),(R (R Z7762 u28 28) u55 55),Z653⟩,⟨(R u1 Z1669 1),(R Z5435 u96 96),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6472,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3633,Z7046,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,Z7227,(R u1 Z45 1)⟩,⟨Z885,(R Z5062 u84 84),Z885,Z885⟩,⟨(R Z1865 u108 108),(R Z5627 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2891 56),Z6743,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4239 u117 117),(R (R Z7452 u28 28) u55 55),(R u7 Z316 7)⟩,⟨Z1119,(R Z5198 u90 90),Z1119,Z1119⟩,⟨(R u56 Z2044 56),Z5980,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3201 126),(R Z6840 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z459,(R Z4442 u96 96),(R Z7623 u108 108),Z459⟩,⟨Z1376,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1376,Z1376⟩,⟨Z2306,Z6260,Z2306,Z2306⟩,⟨Z3498,Z6924,Z3498,Z3498⟩⟩,⟨⟨Z692,(R (R Z4938 u90 90) u93 93),Z7801,Z692⟩,⟨(R Z1736 u50 50),Z5466,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2613,(R Z6532 u55 55),Z2613,Z2613⟩,⟨Z3677,(R Z7072 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4067 u93 93),Z7276,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5086 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1922 u117 117),(R Z5668 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6769 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4294 u90 90),(R Z7484 u108 108),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u120 120),Z6036,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3323,Z6857,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z547 12),Z4508,Z7702,(R u12 Z547 12)⟩,⟨Z1458,(R Z5361 u90 90),Z1458,Z1458⟩,⟨Z2405,Z6328,Z2405,Z2405⟩,⟨Z3531,Z6950,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),Z4959,Z7835,(R u7 Z723 7)⟩,⟨Z1760,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1760,Z1760⟩,⟨Z2656,(R Z6588 u108 108),Z2656,Z2656⟩,⟨Z3756,Z7098,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,Z7140,(R u1 Z15 1)⟩,⟨(R u12 Z775 12),(R Z4989 u96 96),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1823,(R Z5559 u93 93),Z1823,Z1823⟩,⟨(R u114 Z2694 114),(R Z6672 u55 55),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4139 u84 84) u96 96),(R Z7357 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,(R (R Z5122 u84 84) u96 96),Z1038,Z1038⟩,⟨(R Z1972 u110 110),(R Z5743 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6796 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4369 u93 93) u96 96),(R (R Z7530 u28 28) u55 55),(R u71 Z369 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5270,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6128,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3385,(R (R Z6880 u55 55) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z618,Z4666,(R Z7746 u28 28),Z618⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5418 u93 93) u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2488,Z6416,Z2488,Z2488⟩,⟨Z3596,Z7007,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,Z7191,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z5029,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1843,(R Z5596 u96 96),Z1843,Z1843⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6727 u108 108),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z290,(R Z4191 u90 90),Z7414,Z290⟩,⟨Z1095,(R Z5152 u84 84),Z1095,Z1095⟩,⟨(R u71 Z2018 71),(R Z5864 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3106,Z6822,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z430 65),(R Z4413 u93 93),(R Z7590 u28 28),(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),(R Z5317 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2241 107),Z6212,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3451,(R Z6897 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4917 u84 84) u117 117),(R (R Z7768 u28 28) u55 55),(R Z673 u30 30)⟩,⟨(R u65 Z1694 65),Z5443,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6488,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7053,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R Z7248 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5068 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1869 u108 108),(R (R Z5634 u96 96) u117 117),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),(R Z6747 u55 55),(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4247,Z7461,(R u71 Z320 71)⟩,⟨Z1125,(R Z5208 u93 93),Z1125,Z1125⟩,⟨Z2052,(R Z5992 u28 28),Z2052,Z2052⟩,⟨(R u63 Z3230 63),(R (R Z6844 u28 28) u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4452 u96 96),(R Z7639 u108 108),(R Z488 u76 76)⟩,⟨Z1388,(R (R Z5342 u90 90) u96 96),Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),Z6276,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,(R Z6928 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z702 u110 110),(R Z4942 u90 90),(R Z7808 u108 108),(R Z702 u110 110)⟩,⟨Z1743,Z5481,Z1743,Z1743⟩,⟨(R Z2634 u55 55),(R Z6548 u28 28),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3708,Z7077,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4072 u96 96),(R (R Z7289 u55 55) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z5092 u84 84),Z969,Z969⟩,⟨Z1928,Z5685,Z1928,Z1928⟩,⟨(R u121 Z2956 121),Z6773,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4300 u90 90) u117 117),Z7494,(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5239 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6052,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3331,Z6861,Z3331,Z3331⟩⟩,⟨⟨(R u12 Z553 12),(R Z4539 u117 117),Z7713,(R u12 Z553 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5371 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),Z6344,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3547,(R Z6972 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4966 u93 93) u96 96),(R (R Z7845 u55 55) u108 108),(R u71 Z739 71)⟩,⟨Z1788,(R Z5524 u93 93),Z1788,Z1788⟩,⟨Z2660,Z6604,Z2660,Z2660⟩,⟨Z3760,Z7107,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,Z7147,(R u65 Z19 65)⟩,⟨Z799,Z4997,Z799,Z799⟩,⟨Z1827,(R Z5567 u93 93),Z1827,Z1827⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6696 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R Z4148 u84 84),Z7372,Z247⟩,⟨Z1049,(R Z5130 u84 84),Z1049,Z1049⟩,⟨Z1977,Z5769,Z1977,Z1977⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6805 u55 55),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4375 u93 93),(R Z7548 u108 108),(R u1 Z389 1)⟩,⟨Z1235,Z5285,Z1235,Z1235⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6152,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3422,Z6885,Z3422,Z3422⟩⟩,⟨⟨Z625,(R Z4713 u117 117),(R Z7751 u28 28),Z625⟩,⟨Z1614,(R Z5423 u93 93),Z1614,Z1614⟩,⟨(R (R Z2501 u108 108) u110 110),Z6432,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3614,(R Z7031 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7198 u108 108),Z35⟩,⟨(R u65 Z849 65),Z5037,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R (R Z5604 u96 96) u117 117),Z1848,Z1848⟩,⟨(R u126 Z2818 126),Z6734,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z294,(R Z4202 u96 96),Z7435,Z294⟩,⟨Z1103,(R (R Z5168 u84 84) u117 117),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z5934,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6830,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z441 12),(R Z4422 u96 96),(R Z7594 u28 28),(R u12 Z441 12)⟩,⟨(R Z1363 u28 28),(R Z5325 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,Z6228,Z2256,Z2256⟩,⟨Z3456,Z6903,Z3456,Z3456⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4924 u96 96),Z7777,(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5450 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2598 114),Z6508,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3654,Z7060,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R (R Z7256 u28 28) u55 55),(R u65 Z69 65)⟩,⟨Z926,(R (R (R Z5074 u84 84) u90 90) u93 93),Z926,Z926⟩,⟨Z1885,Z5655,Z1885,Z1885⟩,⟨(R u57 Z2933 57),(R Z6754 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4260 u90 90) u93 93),Z7472,(R u71 Z325 71)⟩,⟨Z1129,(R Z5218 u117 117),Z1129,Z1129⟩,⟨Z2069,Z6004,Z2069,Z2069⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z6848,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4463 u96 96),(R Z7659 u55 55),(R (R Z492 u76 76) u90 90)⟩,⟨Z1392,(R (R (R Z5348 u90 90) u96 96) u117 117),Z1392,Z1392⟩,⟨Z2339,(R Z6292 u55 55),Z2339,Z2339⟩,⟨Z3512,Z6937,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4948 u90 90) u117 117),(R Z7813 u108 108),(R u7 Z707 7)⟩,⟨(R u114 Z1750 114),Z5492,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2644,(R (R Z6568 u28 28) u55 55),Z2644,Z2644⟩,⟨Z3733,(R Z7081 u55 55),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z164,Z4095,Z7299,Z164⟩,⟨Z976,(R (R (R Z5102 u84 84) u93 93) u96 96),Z976,Z976⟩,⟨Z1940,(R Z5703 u117 117),Z1940,Z1940⟩,⟨(R u121 Z2960 121),Z6780,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4313 u93 93),(R Z7502 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5245 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6076,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3339,Z6866,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z561 12),Z4562,Z7725,(R u12 Z561 12)⟩,⟨Z1553,(R (R Z5378 u90 90) u117 117),Z1553,Z1553⟩,⟨(R u107 Z2438 107),Z6356,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3568,Z6983,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z746 71),(R Z4971 u93 93),(R (R Z7851 u55 55) u108 108),(R u71 Z746 71)⟩,⟨(R u107 Z1793 107),(R Z5530 u93 93),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2664,Z6620,Z2664,Z2664⟩,⟨Z3764,Z7119,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R Z7131 u28 28),(R u1 Z4 1)⟩,⟨(R u12 Z759 12),(R Z4979 u96 96),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u107 Z1808 107),(R (R Z5538 u93 93) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2673 56),Z6644,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4122 u84 84),Z7304,(R (R Z192 u76 76) u84 84)⟩,⟨Z986,(R (R Z5108 u84 84) u93 93),Z986,Z986⟩,⟨Z1953,Z5715,Z1953,Z1953⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6786,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4340,Z7515,(R u71 Z362 71)⟩,⟨(R u56 Z1195 56),(R Z5254 u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2140,(R Z6100 u55 55),Z2140,Z2140⟩,⟨Z3359,Z6872,Z3359,Z3359⟩⟩,⟨⟨Z599,Z4624,(R Z7734 u28 28),Z599⟩,⟨(R u63 Z1563 63),(R Z5395 u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2461,Z6380,Z2461,Z2461⟩,⟨Z3575,(R Z6994 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,(R Z7163 u108 108),(R u65 Z24 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z5008 u117 117),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1832,(R (R Z5582 u93 93) u117 117),Z1832,Z1832⟩,⟨(R (R Z2743 u55 55) u61 61),Z6713,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨Z269,(R Z4172 u84 84),Z7390,Z269⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5138 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5784 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z6811,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),(R Z4384 u93 93),(R Z7578 u28 28),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5296,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2233 107),Z6180,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3434,Z6890,Z3434,Z3434⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4908 u84 84) u96 96),(R (R Z7759 u28 28) u108 108),(R Z650 u93 93)⟩,⟨Z1659,(R Z5431 u96 96),Z1659,Z1659⟩,⟨Z2507,Z6460,Z2507,Z2507⟩,⟨Z3619,Z7042,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,Z7216,(R u1 Z41 1)⟩,⟨Z859,(R (R Z5059 u84 84) u93 93),Z859,Z859⟩,⟨Z1857,(R (R Z5613 u96 96) u117 117),Z1857,Z1857⟩,⟨(R (R Z2876 u120 120) u127 127),Z6740,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z311 7),Z4216,(R Z7448 u28 28),(R u7 Z311 7)⟩,⟨Z1113,(R (R Z5188 u84 84) u117 117),Z1113,Z1113⟩,⟨(R u56 Z2036 56),Z5968,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3195 126),Z6837,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4437 u96 96),(R Z7608 u108 108),(R u12 Z453 12)⟩,⟨Z1372,(R (R Z5332 u90 90) u93 93),Z1372,Z1372⟩,⟨(R u12 Z2261 12),Z6248,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3488,Z6920,Z3488,Z3488⟩⟩,⟨⟨Z684,Z4930,Z7798,Z684⟩,⟨Z1723,(R Z5460 u117 117),Z1723,Z1723⟩,⟨(R (R u114 Z2610 114) u122 122),Z6524,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3670,Z7069,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4059 u90 90),Z7273,(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,(R (R Z5081 u84 84) u90 90),Z954,Z954⟩,⟨Z1919,Z5664,Z1919,Z1919⟩,⟨(R u57 Z2941 57),(R Z6760 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4276 u90 90),Z7481,(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z5225 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),Z6024,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3319,Z6854,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z535 107),Z4486,(R Z7695 u28 28),(R u107 Z535 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5356 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R Z6312 u28 28),Z2401,Z2401⟩,⟨Z3524,Z6943,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z4955,(R Z7827 u108 108),(R u7 Z719 7)⟩,⟨(R u114 Z1755 114),(R (R Z5513 u93 93) u96 96),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2651,Z6581,Z2651,Z2651⟩,⟨Z3741,(R Z7091 u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R (R Z7136 u28 28) u55 55),(R u1 Z12 1)⟩,⟨(R u12 Z771 12),(R Z4984 u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1820,(R Z5546 u93 93),Z1820,Z1820⟩,⟨(R u56 Z2683 56),(R Z6660 u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4128 u84 84) u90 90),(R Z7339 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5117 u84 84) u96 96),Z1023,Z1023⟩,⟨Z1963,Z5733,Z1963,Z1963⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6793,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4356 u117 117),(R Z7521 u55 55),(R u71 Z366 71)⟩,⟨Z1203,(R Z5264 u117 117),Z1203,Z1203⟩,⟨(R Z2161 u46 46),Z6116,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3380,(R Z6877 u55 55),Z3380,Z3380⟩⟩,⟨⟨Z609,Z4656,(R (R Z7740 u28 28) u55 55),Z609⟩,⟨Z1574,(R (R Z5408 u90 90) u117 117),Z1574,Z1574⟩,⟨(R (R Z2477 u46 46) u64 64),Z6404,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3593,(R Z6999 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R (R Z7169 u55 55) u108 108),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,(R Z5591 u96 96),Z1836,Z1836⟩,⟨(R u62 Z2780 62),Z6719,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z287,(R Z4182 u84 84),(R Z7407 u108 108),Z287⟩,⟨Z1082,(R Z5146 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R Z5833 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6818,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4393 u93 93),Z7586,(R u65 Z424 65)⟩,⟨Z1296,(R (R Z5314 u90 90) u96 96),Z1296,Z1296⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6196 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3443,Z6894,Z3443,Z3443⟩⟩,⟨⟨Z654,(R Z4913 u84 84),(R (R Z7764 u28 28) u108 108),Z654⟩,⟨(R u1 Z1672 1),(R Z5436 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6476,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3635,(R Z7049 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,Z7241,(R u65 Z62 65)⟩,⟨(R Z887 u50 50),(R Z5063 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1866 u108 108),(R (R Z5628 u96 96) u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2894 56),(R Z6744 u108 108),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4240 u117 117),(R Z7457 u108 108),(R u7 Z317 7)⟩,⟨Z1121,(R Z5200 u90 90),Z1121,Z1121⟩,⟨(R u56 Z2046 56),Z5984,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3203 126),(R Z6841 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z473,(R Z4443 u96 96),(R Z7627 u108 108),Z473⟩,⟨Z1381,(R (R Z5338 u90 90) u93 93),Z1381,Z1381⟩,⟨Z2310,Z6264,Z2310,Z2310⟩,⟨Z3500,Z6925,Z3500,Z3500⟩⟩,⟨⟨Z695,(R (R Z4939 u90 90) u96 96),Z7803,Z695⟩,⟨(R Z1738 u50 50),Z5468,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2623,(R Z6533 u28 28),Z2623,Z2623⟩,⟨Z3689,Z7073,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4068 u93 93),(R Z7283 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5088 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1923 u117 117),Z5670,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6770,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z334,(R (R Z4297 u90 90) u117 117),(R Z7488 u55 55),Z334⟩,⟨(R u71 Z1163 71),(R Z5233 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z6040,Z2083,Z2083⟩,⟨Z3325,Z6858,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z548 12),Z4524,Z7703,(R u12 Z548 12)⟩,⟨Z1461,(R Z5363 u90 90),Z1461,Z1461⟩,⟨(R u63 Z2415 63),Z6332,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3534,(R Z6955 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),Z4961,(R (R Z7839 u55 55) u108 108),(R u7 Z725 7)⟩,⟨Z1765,(R (R Z5519 u93 93) u96 96),Z1765,Z1765⟩,⟨Z2657,Z6592,Z2657,Z2657⟩,⟨Z3757,Z7102,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R Z7141 u108 108),(R u1 Z16 1)⟩,⟨(R u12 Z777 12),Z4992,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1824,(R Z5561 u93 93),Z1824,Z1824⟩,⟨(R u114 Z2695 114),(R Z6673 u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4140 u84 84) u96 96),(R (R Z7358 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1041,(R (R (R Z5123 u84 84) u96 96) u117 117),Z1041,Z1041⟩,⟨(R Z1974 u110 110),(R Z5748 u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6799,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4370 u93 93) u96 96),(R Z7535 u108 108),(R u71 Z370 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5272,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6132 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3386,Z6881,Z3386,Z3386⟩⟩,⟨⟨Z620,Z4668,(R Z7748 u28 28),Z620⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5419 u93 93),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2489,Z6420,Z2489,Z2489⟩,⟨Z3610,Z7011,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7192 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z5031,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1844,(R Z5598 u96 96),Z1844,Z1844⟩,⟨(R u62 Z2792 62),Z6731,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z291,(R Z4197 u93 93),(R Z7419 u108 108),Z291⟩,⟨(R Z1098 u30 30),(R (R Z5153 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),Z5874,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3115,(R Z6825 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z431 65),(R Z4414 u93 93),(R Z7591 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5319 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2253,Z6216,Z2253,Z2253⟩,⟨Z3452,Z6898,Z3452,Z3452⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4919 u84 84),Z7769,(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z5444,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2589 114),(R Z6492 u55 55),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3647,Z7056,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3903 u84 84),(R Z7252 u28 28),(R u65 Z66 65)⟩,⟨Z917,(R (R Z5069 u84 84) u117 117),Z917,Z917⟩,⟨(R Z1870 u108 108),(R Z5636 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),Z6749,(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4248,(R Z7464 u108 108),(R u71 Z321 71)⟩,⟨Z1126,(R Z5209 u96 96),Z1126,Z1126⟩,⟨Z2058,Z5996,Z2058,Z2058⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z6845 u28 28),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4454 u96 96) u117 117),Z7641,(R (R Z489 u76 76) u90 90)⟩,⟨Z1389,(R (R Z5344 u90 90) u96 96),Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6280 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,(R Z6931 u55 55),Z3506,Z3506⟩⟩,⟨⟨(R Z703 u110 110),(R Z4944 u90 90),Z7809,(R Z703 u110 110)⟩,⟨(R u114 Z1744 114),Z5483,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2635 u55 55),(R Z6552 u28 28),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3710,(R Z7078 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,Z4082,Z7295,Z141⟩,⟨Z971,(R Z5097 u84 84),Z971,Z971⟩,⟨Z1931,Z5688,Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z6774,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4306 u90 90),Z7499,(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z5240 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6056,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,Z6863,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z555 12),(R Z4540 u117 117),(R Z7714 u108 108),(R u12 Z555 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5374 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2429,(R Z6345 u55 55),Z2429,Z2429⟩,⟨Z3563,(R Z6978 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z740 71),(R Z4967 u93 93),Z7846,(R u71 Z740 71)⟩,⟨(R Z1789 u43 43),(R Z5525 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2661,Z6608,Z2661,Z2661⟩,⟨Z3761,(R Z7108 u28 28),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R Z7148 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4998 u117 117),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1828,(R (R Z5568 u93 93) u117 117),Z1828,Z1828⟩,⟨Z2729,(R (R Z6697 u55 55) u108 108),Z2729,Z2729⟩⟩,⟨⟨Z259,(R Z4152 u84 84),Z7375,Z259⟩,⟨Z1050,(R Z5131 u84 84),Z1050,Z1050⟩,⟨(R u7 Z1981 7),(R Z5770 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),Z6806,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4379 u93 93),(R Z7557 u108 108),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z5288 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2226 107),(R Z6156 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3425,Z6886,Z3425,Z3425⟩⟩,⟨⟨Z632,(R Z4715 u117 117),(R Z7752 u28 28),Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5424 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6436 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3615,(R Z7032 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z7200,(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z5038 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1850,(R Z5606 u96 96),Z1850,Z1850⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6735,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z295,(R Z4203 u96 96),(R Z7440 u108 108),Z295⟩,⟨Z1104,(R Z5170 u84 84),Z1104,Z1104⟩,⟨Z2024,(R Z5950 u55 55),Z2024,Z2024⟩,⟨(R (R Z3121 u108 108) u122 122),Z6831,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4424 u96 96),(R Z7595 u28 28),(R u12 Z444 12)⟩,⟨(R Z1364 u28 28),(R (R (R Z5327 u90 90) u93 93) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2257 12),(R Z6232 u55 55),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3458,Z6905,Z3458,Z3458⟩⟩,⟨⟨Z679,Z4925,(R Z7778 u108 108),Z679⟩,⟨(R u65 Z1703 65),Z5452,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2602 114),Z6512,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3656,Z7061,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4052 u84 84),(R Z7261 u108 108),(R u65 Z70 65)⟩,⟨Z938,(R (R (R Z5075 u84 84) u90 90) u96 96),Z938,Z938⟩,⟨Z1888,Z5656,Z1888,Z1888⟩,⟨(R u57 Z2935 57),Z6755,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4263 u90 90) u96 96),Z7474,(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),Z5220,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z6008,Z2071,Z2071⟩,⟨(R u126 Z3302 126),Z6849,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,(R Z4464 u96 96),(R Z7663 u108 108),Z493⟩,⟨Z1393,(R (R Z5350 u90 90) u96 96),Z1393,Z1393⟩,⟨(R Z2342 u110 110),Z6300,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3515,Z6938,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z710 7),(R Z4950 u90 90),Z7815,(R u7 Z710 7)⟩,⟨Z1751,(R Z5504 u117 117),Z1751,Z1751⟩,⟨Z2645,Z6572,Z2645,Z2645⟩,⟨Z3735,Z7083,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4096,Z7300,(R (R Z188 u76 76) u84 84)⟩,⟨Z977,(R (R Z5103 u84 84) u93 93),Z977,Z977⟩,⟨(R Z1948 u46 46),Z5709,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2961 121),Z6782,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4314 u93 93),(R Z7508 u108 108),(R u7 Z342 7)⟩,⟨Z1177,Z5247,Z1177,Z1177⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6080,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3341,Z6867,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z564 12),(R Z4576 u117 117),(R Z7727 u108 108),(R u12 Z564 12)⟩,⟨Z1554,(R Z5380 u90 90),Z1554,Z1554⟩,⟨(R u107 Z2440 107),Z6360,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3569,(R Z6988 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z748 71),(R Z4972 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1796 107),(R Z5532 u93 93),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2665,(R Z6628 u55 55),Z2665,Z2665⟩,⟨Z3784,(R Z7124 u108 108),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R Z7132 u28 28),(R u1 Z5 1)⟩,⟨(R u12 Z764 12),(R Z4980 u96 96),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1814,(R Z5540 u93 93),Z1814,Z1814⟩,⟨Z2674,Z6648,Z2674,Z2674⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4123 u84 84),Z7309,(R (R Z193 u76 76) u84 84)⟩,⟨Z989,(R (R (R Z5111 u84 84) u93 93) u117 117),Z989,Z989⟩,⟨Z1954,Z5725,Z1954,Z1954⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6788,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4342,Z7516,(R u71 Z363 71)⟩,⟨(R u56 Z1197 56),Z5256,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2151,Z6104,Z2151,Z2151⟩,⟨Z3372,(R Z6874 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z602,(R Z4636 u117 117),(R Z7736 u28 28),Z602⟩,⟨Z1564,(R Z5398 u90 90),Z1564,Z1564⟩,⟨Z2463,Z6384,Z2463,Z2463⟩,⟨Z3579,(R Z6995 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R Z7166 u55 55),(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z5010,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1833,(R Z5587 u96 96),Z1833,Z1833⟩,⟨(R Z2744 u61 61),Z6715,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z270,(R (R Z4174 u84 84) u117 117),(R Z7392 u108 108),Z270⟩,⟨Z1076,(R Z5140 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3092 u64 64),(R Z6814 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4390 u93 93),Z7579,(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5305,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2234 107),Z6184,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3437,(R Z6891 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z651 u93 93),(R Z4909 u84 84),(R Z7760 u28 28),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5432 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6464,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R Z7043 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R Z7217 u28 28),(R u1 Z42 1)⟩,⟨Z864,(R (R Z5060 u84 84) u96 96),Z864,Z864⟩,⟨Z1860,(R Z5615 u96 96),Z1860,Z1860⟩,⟨(R (R Z2877 u117 117) u127 127),Z6741,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4224,(R (R Z7449 u28 28) u108 108),(R u7 Z314 7)⟩,⟨Z1114,(R (R Z5195 u90 90) u96 96),Z1114,Z1114⟩,⟨Z2041,Z5972,Z2041,Z2041⟩,⟨(R u126 Z3197 126),(R Z6838 u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4440 u96 96),Z7613,(R u12 Z456 12)⟩,⟨Z1373,(R (R Z5333 u90 90) u93 93),Z1373,Z1373⟩,⟨(R u12 Z2262 12),Z6252,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3489,(R Z6922 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z689,(R Z4933 u117 117),(R Z7799 u108 108),Z689⟩,⟨Z1734,Z5462,Z1734,Z1734⟩,⟨(R (R u114 Z2611 114) u122 122),Z6528,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3671,Z7070,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4060 u90 90),(R Z7274 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R (R Z5083 u84 84) u90 90),Z958,Z958⟩,⟨(R Z1920 u117 117),Z5665,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),Z6762,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4286 u90 90),(R Z7482 u55 55),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5227 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),(R Z6028 u55 55),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3321,(R Z6855 u55 55),Z3321,Z3321⟩⟩,⟨⟨(R u107 Z538 107),Z4488,(R (R Z7696 u28 28) u55 55),(R u107 Z538 107)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5358 u90 90),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2403,Z6316,Z2403,Z2403⟩,⟨Z3527,Z6948,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),Z4956,(R Z7828 u108 108),(R u7 Z720 7)⟩,⟨(R u114 Z1757 114),(R (R Z5514 u93 93) u96 96),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2652,Z6584,Z2652,Z2652⟩,⟨Z3754,Z7096,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,Z7137,(R u1 Z13 1)⟩,⟨Z773,(R Z4986 u96 96),Z773,Z773⟩,⟨Z1821,(R (R Z5547 u93 93) u117 117),Z1821,Z1821⟩,⟨(R u56 Z2684 56),Z6664,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4136 u84 84) u93 93),(R Z7349 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R Z5119 u84 84) u96 96),Z1032,Z1032⟩,⟨Z1966,(R Z5734 u117 117),Z1966,Z1966⟩,⟨(R u57 Z3020 57),Z6794,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4362,(R Z7526 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5266,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2162 u46 46),Z6120,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3382,(R Z6878 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z612,(R Z4659 u117 117),(R Z7742 u28 28),Z612⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5410 u90 90),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6408,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3594,(R (R Z7000 u28 28) u55 55),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R Z7172 u55 55),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z5017 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,(R Z5593 u96 96),Z1837,Z1837⟩,⟨(R u62 Z2781 62),Z6720,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z288,(R Z4183 u84 84),Z7412,Z288⟩,⟨Z1088,(R Z5149 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z5845,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3102,(R Z6819 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4407 u93 93) u117 117),(R Z7588 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5315 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6200,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3445,Z6895,Z3445,Z3445⟩⟩,⟨⟨Z657,(R Z4914 u84 84),(R (R (R Z7765 u28 28) u55 55) u108 108),Z657⟩,⟨(R u65 Z1689 65),(R (R Z5439 u96 96) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6480 u108 108),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3642,Z7051,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R Z7244 u108 108),(R u65 Z63 65)⟩,⟨(R u114 Z897 114),(R Z5065 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1867,(R Z5630 u96 96),Z1867,Z1867⟩,⟨(R u56 Z2897 56),Z6745,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4245,Z7459,(R u71 Z318 71)⟩,⟨Z1123,(R (R Z5204 u90 90) u117 117),Z1123,Z1123⟩,⟨(R u56 Z2047 56),Z5985,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3208 126),(R Z6842 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z484,(R Z4444 u96 96),(R Z7632 u55 55),Z484⟩,⟨Z1384,(R (R Z5340 u90 90) u96 96),Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),Z6268,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,Z6926,Z3501,Z3501⟩⟩,⟨⟨(R Z700 u110 110),(R Z4940 u90 90),(R Z7804 u108 108),(R Z700 u110 110)⟩,⟨Z1740,(R Z5469 u117 117),Z1740,Z1740⟩,⟨Z2629,(R Z6536 u28 28),Z2629,Z2629⟩,⟨Z3691,Z7074,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4069 u96 96),(R Z7287 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5089 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z5680,Z1924,Z1924⟩,⟨(R u121 Z2954 121),Z6771,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4298 u90 90) u117 117),Z7490,(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5235 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z6044,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,(R Z6859 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z550 12),Z4527,Z7705,(R u12 Z550 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5366 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 Z2417 63),(R Z6336 u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3545,Z6957,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z733 71),(R Z4962 u117 117),(R Z7843 u108 108),(R u71 Z733 71)⟩,⟨Z1771,(R Z5521 u93 93),Z1771,Z1771⟩,⟨Z2658,Z6596,Z2658,Z2658⟩,⟨Z3758,(R Z7103 u108 108),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,Z7143,(R u1 Z17 1)⟩,⟨Z782,Z4994,Z782,Z782⟩,⟨Z1825,(R (R Z5562 u93 93) u117 117),Z1825,Z1825⟩,⟨Z2700,Z6680,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4142 u84 84),(R Z7360 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,(R (R Z5125 u84 84) u96 96),Z1044,Z1044⟩,⟨(R Z1975 u110 110),Z5761,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3033 57),(R Z6802 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z386,(R (R Z4371 u93 93) u96 96),Z7537,Z386⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5273 u117 117),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6136,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3388,(R Z6883 u55 55),Z3388,Z3388⟩⟩,⟨⟨Z621,Z4702,(R Z7749 u28 28),Z621⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5420 u93 93),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2490,Z6424,Z2490,Z2490⟩,⟨Z3611,(R Z7012 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,Z7193,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z5032 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R Z5600 u96 96),Z1845,Z1845⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6732,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z292,(R Z4198 u93 93),Z7421,Z292⟩,⟨(R Z1100 u30 30),(R Z5155 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2021 71),Z5910,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6828 u55 55),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z436,(R Z4415 u93 93),(R Z7592 u28 28),Z436⟩,⟨Z1341,(R Z5320 u90 90),Z1341,Z1341⟩,⟨Z2254,(R Z6220 u108 108),Z2254,Z2254⟩,⟨Z3454,Z6899,Z3454,Z3454⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4921 u90 90),Z7771,(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5447,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2590 114),Z6500,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3649,(R Z7058 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3923 u96 96),(R (R Z7253 u28 28) u108 108),(R u65 Z67 65)⟩,⟨Z921,(R Z5071 u84 84),Z921,Z921⟩,⟨Z1871,(R Z5645 u96 96),Z1871,Z1871⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),Z6751,(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4254 u90 90),Z7469,(R u71 Z322 71)⟩,⟨Z1127,Z5210,Z1127,Z1127⟩,⟨Z2061,Z6000,Z2061,Z2061⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6846 u28 28),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4455 u96 96) u117 117),(R Z7650 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1390,(R (R Z5345 u90 90) u96 96),Z1390,Z1390⟩,⟨Z2332,Z6284,Z2332,Z2332⟩,⟨Z3509,Z6934,Z3509,Z3509⟩⟩,⟨⟨(R Z704 u110 110),(R Z4945 u90 90),Z7810,(R Z704 u110 110)⟩,⟨(R u114 Z1746 114),Z5486,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2640,(R Z6560 u28 28),Z2640,Z2640⟩,⟨Z3713,Z7079,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4084,(R Z7297 u28 28),(R u12 Z158 12)⟩,⟨Z973,(R (R Z5098 u84 84) u117 117),Z973,Z973⟩,⟨Z1934,Z5691,Z1934,Z1934⟩,⟨(R u121 Z2958 121),(R Z6775 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4307 u90 90),(R Z7500 u55 55),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R Z5242 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6060,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3335,Z6864,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z557 12),Z4547,Z7715,(R u12 Z557 12)⟩,⟨(R u126 Z1546 126),(R Z5375 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2432 107),(R Z6348 u55 55),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3564,Z6980,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),(R Z4968 u93 93),(R Z7848 u55 55),(R u71 Z742 71)⟩,⟨(R Z1790 u43 43),(R Z5527 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2662,Z6612,Z2662,Z2662⟩,⟨Z3762,(R Z7114 u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R Z7154 u108 108),(R u65 Z21 65)⟩,⟨(R Z806 u76 76),Z5000,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1829,(R Z5570 u93 93),Z1829,Z1829⟩,⟨Z2738,(R (R Z6700 u55 55) u108 108),Z2738,Z2738⟩⟩,⟨⟨Z265,(R Z4160 u84 84),(R Z7379 u108 108),Z265⟩,⟨(R Z1072 u117 117),(R Z5133 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1984 7),Z5772,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6807,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4380 u93 93),(R Z7561 u108 108),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5290,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2228 107),(R Z6168 u55 55),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3427,Z6887,Z3427,Z3427⟩⟩,⟨⟨(R Z646 u93 93),(R Z4716 u117 117),(R (R Z7753 u28 28) u55 55),(R Z646 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5426 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6440,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3616,(R (R Z7033 u55 55) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,Z7203,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z5040,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,(R Z5609 u96 96),Z1851,Z1851⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6737,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,Z4206,Z7442,Z296⟩,⟨Z1105,(R (R Z5174 u84 84) u117 117),Z1105,Z1105⟩,⟨Z2030,Z5956,Z2030,Z2030⟩,⟨(R (R Z3123 u108 108) u122 122),Z6832,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z446,(R Z4427 u96 96),(R (R Z7596 u28 28) u55 55),Z446⟩,⟨(R Z1365 u28 28),(R (R Z5328 u90 90) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2258 12),Z6236,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3469,Z6906,Z3469,Z3469⟩⟩,⟨⟨Z680,Z4926,(R Z7787 u108 108),Z680⟩,⟨(R u65 Z1704 65),Z5454,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2605 114),Z6513,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3658,Z7063,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,Z7263,(R u65 Z71 65)⟩,⟨Z940,(R (R Z5076 u84 84) u90 90),Z940,Z940⟩,⟨Z1893,Z5658,Z1893,Z1893⟩,⟨(R u57 Z2937 57),Z6756,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4268 u90 90),(R Z7475 u108 108),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R Z5222 u93 93) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2074,Z6012,Z2074,Z2074⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z6850,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z499 12),Z4470,(R Z7678 u108 108),(R u12 Z499 12)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5352 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R Z2344 u110 110),Z6304,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3519,Z6939,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R Z4952 u93 93),(R Z7823 u108 108),(R u7 Z713 7)⟩,⟨(R u114 Z1752 114),(R (R Z5509 u93 93) u96 96),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2646,Z6573,Z2646,Z2646⟩,⟨Z3737,Z7084,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4107 u117 117),Z7301,(R Z189 u76 76)⟩,⟨Z980,(R (R Z5104 u84 84) u93 93),Z980,Z980⟩,⟨(R Z1949 u46 46),Z5710,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2962 121),(R Z6783 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4316 u93 93),Z7510,(R u7 Z343 7)⟩,⟨Z1182,Z5248,Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6084,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z6868 u55 55),Z3351,Z3351⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4582,(R (R Z7729 u55 55) u108 108),(R (R u12 Z567 12) u28 28)⟩,⟨(R u63 Z1557 63),(R Z5390 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2451 u127 127),(R Z6364 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3570,Z6990,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z749 71),(R Z4974 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,(R Z5534 u93 93),Z1797,Z1797⟩,⟨Z2666,Z6632,Z2666,Z2666⟩,⟨Z3786,Z7126,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R (R Z7133 u28 28) u108 108),(R u1 Z6 1)⟩,⟨(R u12 Z769 12),(R Z4981 u96 96),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1818,(R Z5543 u93 93),Z1818,Z1818⟩,⟨Z2675,(R Z6652 u55 55),Z2675,Z2675⟩⟩,⟨⟨Z194,(R Z4124 u84 84),(R Z7316 u108 108),Z194⟩,⟨(R Z995 u28 28),(R (R Z5113 u84 84) u93 93),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1957,(R Z5728 u117 117),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6789 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4343,(R Z7518 u108 108),(R u71 Z364 71)⟩,⟨Z1199,Z5260,Z1199,Z1199⟩,⟨(R Z2157 u46 46),Z6108,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3373,Z6875,Z3373,Z3373⟩⟩,⟨⟨Z605,Z4644,(R (R Z7737 u28 28) u108 108),Z605⟩,⟨(R u63 Z1566 63),(R (R Z5399 u90 90) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2472,Z6392,Z2472,Z2472⟩,⟨Z3589,(R Z6996 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R Z7167 u108 108),(R u65 Z26 65)⟩,⟨Z811,Z5013,Z811,Z811⟩,⟨Z1834,(R Z5588 u96 96),Z1834,Z1834⟩,⟨Z2772,Z6716,Z2772,Z2772⟩⟩,⟨⟨Z271,(R (R Z4175 u84 84) u117 117),(R (R Z7394 u55 55) u108 108),Z271⟩,⟨Z1077,(R Z5141 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z5819 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6816,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4391 u93 93),Z7581,(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5308 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6188,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3439,Z6892,Z3439,Z3439⟩⟩,⟨⟨Z652,(R Z4910 u84 84),(R Z7761 u28 28),Z652⟩,⟨(R u1 Z1666 1),(R Z5433 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),Z6468,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3632,Z7044,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7223 u108 108),(R u1 Z43 1)⟩,⟨Z875,(R Z5061 u84 84),Z875,Z875⟩,⟨Z1863,(R Z5625 u96 96),Z1863,Z1863⟩,⟨(R u56 Z2890 56),Z6742,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R Z7451 u28 28),(R u7 Z315 7)⟩,⟨Z1116,(R Z5196 u90 90),Z1116,Z1116⟩,⟨(R u56 Z2042 56),Z5976,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3199 126),(R Z6839 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z458,(R Z4441 u96 96),(R Z7614 u108 108),Z458⟩,⟨Z1375,(R (R Z5335 u90 90) u93 93),Z1375,Z1375⟩,⟨Z2295,(R Z6256 u28 28),Z2295,Z2295⟩,⟨Z3491,Z6923,Z3491,Z3491⟩⟩,⟨⟨Z690,(R Z4937 u90 90),Z7800,Z690⟩,⟨(R Z1735 u50 50),Z5465,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6529 u55 55),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3675,Z7071,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4065 u93 93),Z7275,(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R (R (R Z5084 u84 84) u90 90) u117 117),Z961,Z961⟩,⟨(R Z1921 u117 117),Z5667,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2946 57),Z6764,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4288 u90 90),(R Z7483 u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z5228 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u120 120),Z6032,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3322,Z6856,Z3322,Z3322⟩⟩,⟨⟨(R Z540 u76 76),Z4506,(R Z7701 u108 108),(R Z540 u76 76)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R Z5359 u90 90) u117 117),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u63 Z2404 63),Z6324,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3528,(R Z6949 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),Z4958,(R Z7832 u55 55),(R u7 Z722 7)⟩,⟨(R u114 Z1758 114),(R (R Z5516 u93 93) u96 96),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2655,(R Z6585 u108 108),Z2655,Z2655⟩,⟨Z3755,(R Z7097 u28 28),Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,Z7138,(R u1 Z14 1)⟩,⟨Z774,(R (R Z4987 u96 96) u117 117),Z774,Z774⟩,⟨Z1822,(R Z5549 u93 93),Z1822,Z1822⟩,⟨(R u56 Z2685 56),Z6668,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4138 u84 84) u96 96),(R Z7355 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1034,(R (R Z5120 u84 84) u96 96),Z1034,Z1034⟩,⟨(R Z1971 u110 110),Z5736,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3022 57),Z6795,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4364,(R Z7529 u28 28),(R u71 Z368 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5269,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2171,Z6124,Z2171,Z2171⟩,⟨Z3384,(R Z6879 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z615,(R Z4660 u117 117),(R Z7743 u28 28),Z615⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5413 u90 90) u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6412 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3595,(R Z7005 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R Z7184 u108 108),(R u65 Z30 65)⟩,⟨(R u1 Z830 1),Z5019,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1838,(R (R Z5594 u96 96) u117 117),Z1838,Z1838⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6722,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z289,(R Z4184 u84 84),(R Z7413 u28 28),Z289⟩,⟨Z1092,(R Z5150 u84 84),Z1092,Z1092⟩,⟨(R u71 Z2016 71),(R Z5848 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3104,Z6820,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4408 u93 93) u117 117),(R Z7589 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5316 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6208,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3446,Z6896,Z3446,Z3446⟩⟩,⟨⟨Z663,(R Z4916 u84 84),(R Z7766 u28 28),Z663⟩,⟨(R u65 Z1692 65),(R Z5441 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6484,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7052 u55 55),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R Z7247 u55 55),(R u65 Z64 65)⟩,⟨(R u114 Z909 114),(R Z5066 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1868 u108 108),(R Z5633 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),Z6746,(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R Z7460 u55 55),(R u71 Z319 71)⟩,⟨Z1124,(R Z5206 u90 90),Z1124,Z1124⟩,⟨(R u56 Z2049 56),Z5988,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6843 u28 28),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4450 u96 96),(R Z7633 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1387,(R (R Z5341 u90 90) u96 96),Z1387,Z1387⟩,⟨(R (R Z2318 u46 46) u61 61),Z6272,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,Z6927,Z3503,Z3503⟩⟩,⟨⟨(R Z701 u110 110),(R Z4941 u90 90),Z7806,(R Z701 u110 110)⟩,⟨(R u114 Z1741 114),Z5471,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2633,(R Z6544 u28 28),Z2633,Z2633⟩,⟨Z3696,Z7075,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4071 u96 96),(R Z7288 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u84 84),(R Z5090 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1925,Z5682,Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z6772,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4299 u90 90) u117 117),(R Z7491 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5237 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6048,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3328,Z6860,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z551 12),Z4536,(R Z7708 u108 108),(R u12 Z551 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5369 u90 90) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2423 u43 43),Z6340,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3546,(R Z6961 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z736 71),Z4964,(R Z7844 u108 108),(R u71 Z736 71)⟩,⟨(R Z1787 u43 43),(R Z5522 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2659,(R Z6600 u55 55),Z2659,Z2659⟩,⟨Z3759,Z7105,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,Z7146,(R u1 Z18 1)⟩,⟨Z788,Z4995,Z788,Z788⟩,⟨Z1826,(R Z5564 u93 93),Z1826,Z1826⟩,⟨(R u114 Z2706 114),(R Z6688 u55 55),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4144 u84 84),(R Z7366 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z5128 u84 84),Z1046,Z1046⟩,⟨(R Z1976 u110 110),Z5766,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3046 121),Z6804,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R (R Z4372 u93 93) u96 96),Z7547,Z387⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5275,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6144,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3390,Z6884,Z3390,Z3390⟩⟩,⟨⟨Z623,Z4704,(R (R Z7750 u28 28) u108 108),Z623⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5421 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2500,Z6428,Z2500,Z2500⟩,⟨Z3613,(R Z7027 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,Z7197,(R u65 Z34 65)⟩,⟨(R u65 Z847 65),Z5034,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1847,(R Z5601 u96 96),Z1847,Z1847⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6733,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z293,(R Z4199 u93 93),(R Z7430 u108 108),Z293⟩,⟨(R Z1102 u30 30),(R Z5165 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),Z5926,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3119 u122 122),(R Z6829 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z440,(R Z4416 u93 93),(R (R Z7593 u28 28) u108 108),Z440⟩,⟨Z1358,(R (R Z5323 u90 90) u117 117),Z1358,Z1358⟩,⟨(R u12 Z2255 12),Z6224,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3455,(R Z6900 u55 55),Z3455,Z3455⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4923 u93 93),(R Z7772 u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5449,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2596 114),Z6504,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3651,Z7059,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3966,(R Z7255 u28 28),(R u65 Z68 65)⟩,⟨Z924,(R (R Z5073 u84 84) u90 90),Z924,Z924⟩,⟨Z1879,(R (R Z5648 u96 96) u117 117),Z1879,Z1879⟩,⟨(R (R u56 Z2904 56) u64 64),Z6753,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4259 u90 90) u93 93),(R Z7470 u108 108),(R u71 Z324 71)⟩,⟨Z1128,Z5214,Z1128,Z1128⟩,⟨Z2067,Z6001,Z2067,Z2067⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6847 u28 28) u55 55),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4462 u96 96),(R (R Z7651 u28 28) u55 55),(R Z491 u90 90)⟩,⟨Z1391,(R (R Z5347 u90 90) u96 96),Z1391,Z1391⟩,⟨Z2336,Z6288,Z2336,Z2336⟩,⟨Z3510,(R Z6936 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z705,(R Z4947 u90 90),(R Z7812 u108 108),Z705⟩,⟨Z1749,(R Z5490 u117 117),Z1749,Z1749⟩,⟨Z2642,(R (R Z6565 u28 28) u55 55),Z2642,Z2642⟩,⟨Z3715,Z7080,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4091,Z7298,(R u12 Z161 12)⟩,⟨Z974,(R Z5100 u84 84),Z974,Z974⟩,⟨Z1937,(R Z5698 u117 117),Z1937,Z1937⟩,⟨(R u121 Z2959 121),Z6777,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4308 u90 90),Z7501,(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R (R Z5243 u96 96) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6068,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3337,(R Z6865 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z559 12),Z4548,(R Z7723 u108 108),(R u12 Z559 12)⟩,⟨(R (R (R Z1547 u90 90) u93 93) u96 96),(R Z5377 u90 90),(R (R (R Z1547 u90 90) u93 93) u96 96),(R (R (R Z1547 u90 90) u93 93) u96 96)⟩,⟨(R u107 Z2434 107),Z6352,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3566,(R Z6982 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z745 71),(R Z4969 u93 93),(R Z7849 u108 108),(R u71 Z745 71)⟩,⟨(R Z1791 u43 43),(R (R Z5528 u93 93) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2663,(R Z6616 u108 108),Z2663,Z2663⟩,⟨Z3763,(R Z7118 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,Z7158,(R u65 Z22 65)⟩,⟨(R (R Z807 u76 76) u96 96),Z5002,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1830,(R (R Z5577 u93 93) u117 117),Z1830,Z1830⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z6708 u55 55),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨Z267,(R Z4162 u84 84),(R Z7384 u108 108),Z267⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5134 u84 84) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R Z5779 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),(R Z6808 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4382 u93 93),(R Z7566 u55 55),(R u1 Z404 1)⟩,⟨(R u57 Z1244 57),Z5293,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2230 107),Z6172,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3428,Z6888,Z3428,Z3428⟩⟩,⟨⟨Z647,(R (R Z4905 u84 84) u90 90),(R Z7754 u28 28),Z647⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5427 u93 93) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2504 u110 110),(R Z6448 u55 55),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3617,(R Z7036 u55 55),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,Z7204,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z5052 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1854,(R Z5610 u96 96),Z1854,Z1854⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6738 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z297,Z4208,(R Z7443 u55 55),Z297⟩,⟨Z1108,(R Z5176 u84 84),Z1108,Z1108⟩,⟨Z2031,Z5960,Z2031,Z2031⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6834,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z447,(R Z4431 u96 96),(R Z7601 u108 108),Z447⟩,⟨Z1369,(R (R Z5329 u90 90) u93 93),Z1369,Z1369⟩,⟨Z2259,Z6240,Z2259,Z2259⟩,⟨Z3471,(R Z6913 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z681,Z4927,(R Z7791 u108 108),Z681⟩,⟨Z1706,Z5456,Z1706,Z1706⟩,⟨(R (R u114 Z2607 114) u122 122),Z6516,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3661,(R Z7064 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z87,Z4056,Z7265,Z87⟩,⟨Z942,(R (R Z5078 u84 84) u90 90),Z942,Z942⟩,⟨Z1899,(R Z5659 u117 117),Z1899,Z1899⟩,⟨(R u57 Z2939 57),Z6757,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4274 u90 90),(R Z7479 u108 108),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5223 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u120 120),(R Z6016 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3317,Z6851,Z3317,Z3317⟩⟩,⟨⟨(R Z519 u43 43),Z4472,(R Z7687 u55 55),(R Z519 u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5353 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2345 u110 110),Z6305,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3521,Z6941,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R Z4953 u96 96),Z7824,(R u7 Z714 7)⟩,⟨Z1753,(R (R Z5510 u93 93) u96 96),Z1753,Z1753⟩,⟨Z2647,Z6576,Z2647,Z2647⟩,⟨Z3738,Z7086,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4114,Z7302,(R Z190 u84 84)⟩,⟨Z982,(R (R Z5105 u84 84) u93 93),Z982,Z982⟩,⟨(R Z1950 u46 46),Z5712,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2963 121),Z6784,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4322,(R Z7512 u28 28),(R u7 Z344 7)⟩,⟨(R u56 Z1191 56),Z5251,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2128 121),(R Z6088 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z6869,Z3352,Z3352⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4584,(R Z7732 u55 55),(R (R u12 Z569 12) u28 28)⟩,⟨(R u63 Z1560 63),(R Z5392 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2454,Z6368,Z2454,Z2454⟩,⟨Z3572,(R Z6992 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4975 u93 93) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1799 107),(R Z5535 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2671 56),Z6636,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3787,(R Z7127 u55 55),Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38993 ok38993)
