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
private def s24220 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959412) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 1035927976698888244) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 7305766411889671651336) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195139) (lf 1071964474594328614) (lf 3195139) (lf 3195139))) (node (node (lf 106507) (lf 119853881704459) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 9150503894947532996662) (lf 11879702699) (lf 11879702699)) (node (lf 14295802005) (lf 8560054939110678544396) (lf 14295802005) (lf 14295802005)) (node (lf 3391797) (lf 130855843070032) (lf 3391797) (lf 3391797))) (node (node (lf 1812111379) (lf 8486403079600620503068) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 8043735289215570313288) (lf 16644571321) (lf 16644571321)) (node (lf 123709957996704) (lf 101165002588180) (lf 123709957996704) (lf 123709957996704)) (lf 3473761)) (node (node (lf 88521223397525) (lf 1035937872303685672) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630151028807) (lf 7305577260705321746440) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315497005) (lf 828753601639006240) (lf 7315497005) (lf 7315497005)) (lf 954848891969896476))) (node (node (node (lf 1335431) (lf 109960491499578) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 1116998268757737524) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448523) (lf 8560226073697495678984) (lf 14027448523) (lf 14027448523)) (node (lf 3195149) (lf 1044936280431722544) (lf 3195149) (lf 3195149))) (node (node (lf 112711552868493) (lf 864776894657396764) (lf 112711552868493) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 1008911876090232890) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510288981) (lf 7010438369321756573716) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 5704687637) (lf 1008892085552283676) (lf 5704687637) (lf 5704687637)) (node (lf 864796144030826654) (lf 9150539935839179931724) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15570862244) (lf 1071978767037743124) (lf 15570862244) (lf 15570862244)) (lf 3375473)) (node (node (lf 10805829787) (lf 1035951066443415592) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 7674521149379438624776) (lf 48933703852103) (lf 48933703852103)) (node (lf 958547) (lf 8191291205416773091360) (lf 958547) (lf 958547)) (lf 100064886702120))) (node (node (node (lf 2483200005) (lf 981890277923356679) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1035944469373550644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223433) (lf 7305577262904345001996) (lf 6510223433) (lf 6510223433)) (node (lf 3490073) (lf 936859785516154954) (lf 3490073) (lf 3490073))) (node (node (lf 1302667) (lf 864776894657495068) (lf 1302667) (lf 1302667)) (node (lf 1387172460461703204) (lf 1008926169741606970) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245001371) (lf 7010483405318030360596) (lf 122610245001371) (lf 122610245001371)) (lf 3408201)) (node (node (lf 5972877333) (lf 116553870114856) (lf 5972877333) (lf 5972877333)) (node (lf 106115624272032) (lf 9150593983432754987092) (lf 106115624272032) (lf 106115624272032)) (node (lf 135805726941383) (lf 7674638250666331865110) (lf 135805726941383) (lf 135805726941383)) (lf 3506553)) (node (node (lf 87046201075363972919820304) (lf 8486322023603420708908) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99135754527527676485877828) (lf 828752500516749320) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 958549) (lf 7010555471708161441828) (lf 958549) (lf 958549)) (lf 94567328546860))) (node (node (node (lf 319495) (lf 954875280517398604) (lf 319495) (lf 319495)) (node (lf 11068532859376786292748) (lf 1008906378532044854) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1745107) (lf 693631314334793740) (lf 1745107) (lf 1745107)) (node (lf 3211559) (lf 936856480538820676) (lf 3211559) (lf 3211559))) (node (node (lf 5435957257) (lf 819740901202378780) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 8265096213702441074752) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321435) (lf 828753600833699860) (lf 15101321435) (lf 15101321435)) (lf 3424597)) (node (node (lf 85232590957989897410068490) (lf 105557411708968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 5682227753418909384712) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032745) (lf 828750302701420570) (lf 8121032745) (lf 8121032745)) (lf 3506559)) (node (node (lf 11476967587) (lf 8265060173910305767468) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249747592) (lf 7305676339897124077576) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13872496543863466164312) (lf 792724799788285990) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 3892740107)))) (node (node (node (node (lf 286731) (lf 954863182198259719) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 116553870164020) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 7305793433487435923464) (lf 114912724082885) (lf 114912724082885)) (node (lf 3318163) (lf 936839987864404006) (lf 3318163) (lf 3318163))) (node (node (lf 1155211) (lf 123154362876000) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 954863183674900534) (lf 11745452199) (lf 11745452199)) (node (lf 14161600663) (lf 909828289194442764) (lf 14161600663) (lf 14161600663)) (lf 3522869)) (node (node (lf 12013707411) (lf 8486421093999130017820) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629402) (lf 9150539933640156676168) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859779) (lf 7453367392674450538516) (lf 1859779) (lf 1859779)) (lf 3359079)) (node (node (lf 10805813389) (lf 981896874993221672) (lf 10805813389) (lf 10805813389)) (node (lf 12027736546106405347334) (lf 8191020976244990836744) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040706222) (lf 7231916398394055458848) (lf 16040706222) (lf 16040706222)) (lf 1008892087498440732))) (node (node (node (lf 1597579) (lf 116557561364538) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 1008916274136809524) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 130851011231752) (lf 13893198023) (lf 13893198023)) (node (lf 3162383) (lf 8560226095687728234544) (lf 3162383) (lf 3162383))) (node (node (lf 7526974222789667537028) (lf 981870486713860124) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 1008916274136809530) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769417) (lf 6051225691885624573972) (lf 66526963769417) (lf 66526963769417)) (lf 3473729)) (node (node (lf 116558702747794) (lf 94561892663336) (lf 116558702747794) (lf 116558702747794)) (node (lf 864796144030826654) (lf 9150566957436944203852) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400238713586335782) (lf 828750302432985110) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3482023)) (node (node (lf 10671579287) (lf 136347495776296) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 7010456377123196321800) (lf 48933166964745) (lf 48933166964745)) (node (lf 811091) (lf 6494001601647080685604) (lf 811091) (lf 811091)) (lf 112159514787880))) (node (node (node (lf 10000343173) (lf 1035933476740448320) (lf 10000343173) (lf 10000343173)) (node (lf 95669055742090) (lf 1035947767908483124) (lf 95669055742090) (lf 95669055742090)) (node (lf 123709085573321) (lf 8191020978444014092300) (lf 123709085573321) (lf 123709085573321)) (node (lf 3277083) (lf 127555697705048) (lf 3277083) (lf 3277083))) (node (node (lf 1433735) (lf 981870486713958428) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 123152416636986) (lf 1499191) (lf 1499191)) (node (lf 1794253) (lf 720657310145576980) (lf 1794253) (lf 1794253)) (lf 3342667)) (node (node (lf 2214764553) (lf 7113965608) (lf 2214764553) (lf 2214764553)) (node (lf 4765294659) (lf 1008926170412744794) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 101165136805910) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375485)) (node (node (lf 123708011454621) (lf 954857684640153644) (lf 123708011454621) (lf 123708011454621)) (node (lf 110514274869385) (lf 738665111585325064) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147495) (lf 8560081973902582349860) (lf 8121147495) (lf 8121147495)) (lf 954857688062918700))) (node (node (node (lf 1368199) (lf 112159515033676) (lf 1368199) (lf 1368199)) (node (lf 96768634470564) (lf 7527172402059630149686) (lf 96768634470564) (lf 96768634470564)) (node (lf 1794259) (lf 828750301761896460) (lf 1794259) (lf 1794259)) (node (lf 3326247) (lf 1071967775276744774) (lf 3326247) (lf 3326247))) (node (node (lf 9731940489) (lf 1008892084880883740) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 8265123235300205346880) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690018385) (lf 7453232284685629177876) (lf 53332690018385) (lf 53332690018385)) (lf 3359067)) (node (node (lf 981870491076804746) (lf 119852807700520) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11953868503918762827780) (lf 6493884492663606050824) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15638257865) (lf 7674566195271317061658) (lf 15638257865) (lf 15638257865)) (lf 136348770959367)) (node (node (lf 12013854883) (lf 954857686116761644) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 7305703361494888349704) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905775456441) (lf 882806693175001126) (lf 136905775456441) (lf 136905775456441)) (lf 109960491499572)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906378532012043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 136347495383092) (lf 127005875364007) (lf 127005875364007)) (node (lf 936861435992506508) (lf 7453376393276635529224) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3514795) (lf 1071984265803923494) (lf 3514795) (lf 3514795))) (node (node (lf 1155085) (lf 1117015862219309152) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 8486511180285328752694) (lf 16040452263) (lf 16040452263)) (node (lf 135254830104774) (lf 1071984264059093004) (lf 135254830104774) (lf 135254830104774)) (lf 3522871)) (node (node (lf 14161207443) (lf 8265096193911231774748) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 1008916274808094792) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638225093) (lf 891794095985967124) (lf 15638225093) (lf 15638225093)) (lf 3539303)) (node (node (lf 4228128799) (lf 981901273039798312) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 6051207670890045292552) (lf 15503777987) (lf 15503777987)) (node (lf 7047094321) (lf 8560081971703559094304) (lf 7047094321) (lf 7047094321)) (lf 85769020735499))) (node (node (node (lf 7158066364012550996100) (lf 7114014731) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940892388331929636) (lf 954875276826345524) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714439) (lf 5903624713299868942348) (lf 16040714439) (lf 16040714439)) (node (lf 3293455) (lf 104465953390654) (lf 3293455) (lf 3293455))) (node (node (lf 647199) (lf 1116978477548240924) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 981896874993221690) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 7231817312605183361044) (lf 1794139) (lf 1794139)) (lf 3195205)) (node (node (lf 1237015) (lf 1008900880973791272) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 1035940071595622476) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726957799) (lf 6272631657866327261206) (lf 135805726957799) (lf 135805726957799)) (lf 3391859)) (node (node (lf 14966579351) (lf 954857684640104492) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 6493974564656153624584) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 7674593222366639472676) (lf 2023651) (lf 2023651)) (lf 123154362794024))) (node (node (node (lf 11074117765) (lf 918844284206678088) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 123152416636980) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322191048) (lf 6272568601973985820684) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3440925) (lf 882809986475393086) (lf 3440925) (lf 3440925))) (node (node (lf 1695919) (lf 1116978477548339228) (lf 1695919) (lf 1695919)) (node (lf 11437260579116744491030) (lf 7527172407557188288576) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843357) (lf 6272631656766815633428) (lf 1843357) (lf 1843357)) (lf 3457357)) (node (node (lf 1261025489326342152) (lf 900819985864507432) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 13624713411) (lf 1117019159479009382) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 891795195497594902) (lf 1908841) (lf 1908841)) (lf 3473789)) (node (node (lf 1008911880453079196) (lf 8265006130714777223212) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128107132035269) (lf 7231871349203642138632) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798647) (lf 891802892078989348) (lf 7986798647) (lf 7986798647)) (lf 1035922481355735084))) (node (node (node (lf 4899282953) (lf 1008922873824018516) (lf 4899282953) (lf 4899282953)) (node (lf 96768634421388) (lf 8486403093894271664182) (lf 96768634421388) (lf 96768634421388)) (node (lf 48933972369429) (lf 720652912099065868) (lf 48933972369429) (lf 48933972369429)) (node (lf 3522857) (lf 1071971073811677254) (lf 3522857) (lf 3522857))) (node (node (lf 10805715081) (lf 8043645193033766928412) (lf 10805715081) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 8486511185782886891584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457315920) (lf 1071947980711706644) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490139)) (node (node (lf 18143888236557) (lf 954868679756480552) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758963909) (lf 5903624711100845686792) (lf 13758963909) (lf 13758963909)) (node (lf 1630362445917470794) (lf 828753601236353050) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 85771235524636)) (node (node (lf 8338730055520019054755) (lf 9150593961442522431532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 855785093397463048) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905708339384) (lf 101166210547750) (lf 136905708339384) (lf 136905708339384)) (lf 116557561364532)))) (node (node (node (node (lf 1335429) (lf 1116992772206690358) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 981890277923356724) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 8560181037701221892104) (lf 6376005711) (lf 6376005711)) (node (lf 3211529) (lf 909828291207708714) (lf 3211529) (lf 3211529))) (node (node (lf 81000833945388945089052676) (lf 136348770959466) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288703017) (lf 900825483422728250) (lf 3288703017) (lf 3288703017)) (node (lf 135254830006422) (lf 6124994653782087483412) (lf 135254830006422) (lf 135254830006422)) (lf 3473723)) (node (node (lf 1220629) (lf 8265123215508996046876) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 8043735291414593568844) (lf 4362592287) (lf 4362592287)) (node (lf 15571108036) (lf 1071971070456234004) (lf 15571108036) (lf 15571108036)) (lf 3457387)) (node (node (lf 6375596059) (lf 1117009263874179112) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 828744803935240200) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317119488048) (lf 101165807894560) (lf 202317119488048) (lf 202317119488048)) (lf 94560953106443))) (node (node (node (lf 4630585349) (lf 136348770959418) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 112157300195380) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465225) (lf 6493920523659648335884) (lf 5436465225) (lf 5436465225)) (node (lf 3277079) (lf 936856486981271620) (lf 3277079) (lf 3277079))) (node (node (lf 1187975) (lf 8043555121041219354652) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 981901273039798330) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224209946) (lf 6051252713483388846100) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227975)) (node (node (lf 12282224791) (lf 3892740136) (lf 12282224791) (lf 12282224791)) (node (lf 106115691389089) (lf 981901274113589332) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608413863) (lf 747680007421476886) (lf 128108608413863) (lf 128108608413863)) (lf 3408249)) (node (node (lf 4362346525) (lf 7084369473998944649260) (lf 4362346525) (lf 4362346525)) (node (lf 57730333810761) (lf 1071944681371467784) (lf 57730333810761) (lf 57730333810761)) (node (lf 1859763) (lf 7674611236765148987428) (lf 1859763) (lf 1859763)) (lf 136348502523944))) (node (node (node (lf 13221798021) (lf 1035937874518523976) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 136347495776308) (lf 59926403964941) (lf 59926403964941)) (node (lf 1008921229322158224) (lf 828747003226963980) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3277089) (lf 7674737355146901635140) (lf 3277089) (lf 3277089))) (node (node (lf 2214731789) (lf 7822239228152575868956) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 8486403099391829803072) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008926177527169180) (lf 738671708655091732) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3244369)) (node (node (lf 32437673631771) (lf 1008906378532012072) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161600707) (lf 130855440654410) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 130851950755862) (lf 66527500755017) (lf 66527500755017)) (lf 3383707)) (node (node (lf 2885984291) (lf 900814490588217388) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249747652) (lf 8560036922513145774088) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2023655) (lf 1071984265669705764) (lf 2023655) (lf 2023655)) (lf 1116987274916986924))) (node (node (node (lf 900799099506311300) (lf 1117009264881107028) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 8043699250522946633782) (lf 4228259887) (lf 4228259887)) (node (lf 12544308434414017740820) (lf 828753600296828940) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3309867) (lf 1044946171204403274) (lf 3309867) (lf 3309867))) (node (node (lf 14027071633) (lf 7527172387765978988572) (lf 14027071633) (lf 14027071633)) (node (lf 12886417590) (lf 8265060189303468556360) (lf 12886417590) (lf 12886417590)) (node (lf 15101321425) (lf 792714904183635988) (lf 15101321425) (lf 15101321425)) (lf 3342687)) (node (node (lf 1279039888305635348) (lf 918844280247222312) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13758931077) (lf 6493920521460625080328) (lf 13758931077) (lf 13758931077)) (node (lf 7315742797) (lf 6493992592248802672672) (lf 7315742797) (lf 7315742797)) (lf 85771235573788)) (node (node (lf 10773096719422698307588) (lf 918834384642424884) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1679437) (lf 936849886690279432) (lf 1679437) (lf 1679437)) (node (lf 25636552766) (lf 855775194571587622) (lf 25636552766) (lf 25636552766)) (lf 126453166161972))))) (node (node (node (node (node (lf 286725) (lf 100064618299446) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 100062672109620) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124497688531386436) (lf 7453340364479616499720) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 3252619) (lf 7674737338654227218470) (lf 3252619) (lf 3252619))) (node (node (lf 221195) (lf 1117012562409111559) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 8043735279319965663286) (lf 11879702695) (lf 11879702695)) (node (lf 117112082825364) (lf 792710506137124876) (lf 117112082825364) (lf 117112082825364)) (node (lf 3424565) (lf 1071984268622495824) (lf 3424565) (lf 3424565))) (node (node (lf 1812127763) (lf 900805694495195164) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115755) (lf 8265096218100487585864) (lf 34638576115755) (lf 34638576115755)) (node (lf 1859683) (lf 130854232948756) (lf 1859683) (lf 1859683)) (lf 3490145)) (node (node (lf 10805813403) (lf 109958276907048) (lf 10805813403) (lf 10805813403)) (node (lf 12027628456416746422278) (lf 7453151213295266594824) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040902862) (lf 747685504979615776) (lf 16040902862) (lf 16040902862)) (lf 954848888546885643))) (node (node (node (lf 1597575) (lf 112155286781963) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 918844280247222324) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 1071971069650927624) (lf 14027448519) (lf 14027448519)) (node (lf 3244301) (lf 7305793455477668479024) (lf 3244301) (lf 3244301))) (node (node (lf 95118293049477) (lf 900805692213231644) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 1116998268757737530) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865737) (lf 7305586274501646270484) (lf 66526426865737) (lf 66526426865737)) (lf 3375425)) (node (node (lf 46732801187861) (lf 9150593952646429409308) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565935550638) (lf 8265123241897275113548) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892455) (lf 1071984264595963924) (lf 1892455) (lf 1892455)) (lf 3408241)) (node (node (lf 10805829783) (lf 123152416636968) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874311) (lf 675614716802023432) (lf 57729796874311) (lf 57729796874311)) (node (lf 974947) (lf 130852621844512) (lf 974947) (lf 974947)) (lf 9328607272))) (node (node (node (lf 4630683653) (lf 981890277923356683) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 116555346772020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436416017) (lf 7453151215494289850380) (lf 5436416017) (lf 5436416017)) (node (lf 3162395) (lf 114361558040656) (lf 3162395) (lf 3162395))) (node (node (lf 1433739) (lf 900805692213329948) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703188) (lf 119853881704506) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999919527894007962) (lf 7231844334202947633172) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457353)) (node (node (lf 2214780937) (lf 119852807651368) (lf 2214780937) (lf 2214780937)) (node (lf 106115624206496) (lf 1035944469642133588) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143297191) (lf 792716003695263766) (lf 131407143297191) (lf 131407143297191)) (lf 3539321)) (node (node (lf 106113677910173) (lf 9150404810258172526636) (lf 106113677910173) (lf 106113677910173)) (node (lf 99135754527527676485861384) (lf 7010501413119470108680) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 958517) (lf 7305703376888051138596) (lf 958517) (lf 958517)) (lf 819749699509993516))) (node (node (node (lf 581639) (lf 1008918473160097803) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 7527136373262611120182) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 6051252709085342334988) (lf 14698586323) (lf 14698586323)) (node (lf 3227943) (lf 8560226106682844512324) (lf 3227943) (lf 3227943))) (node (node (lf 3288604689) (lf 918820090991296540) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 8486457142587358347328) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321423) (lf 7010510426915794632724) (lf 15101321423) (lf 15101321423)) (lf 3473749)) (node (node (lf 711654513434574986) (lf 109955995090984) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926090784102505085681668) (lf 5903588682303826657288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047028777) (lf 7010483408616565243930) (lf 7047028777) (lf 7047028777)) (lf 3539327)) (node (node (lf 12013838499) (lf 918828889097732140) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476249731208) (lf 828759097586614280) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1693419988264583272) (lf 8560081975002093977638) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 9328607284)))) (node (node (node (node (lf 548875) (lf 954863185889493046) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 119852807700532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027432133) (lf 7674728314962298044424) (lf 14027432133) (lf 14027432133)) (node (lf 3350935) (lf 1071971071664193574) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 123152416636939) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 8486484158687564480566) (lf 12819226795) (lf 12819226795)) (node (lf 16577716423) (lf 936849886958714892) (lf 16577716423) (lf 16577716423)) (lf 3359031)) (node (node (lf 14161191059) (lf 918820093004709916) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814563866) (lf 8486484168583169130568) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859747) (lf 7674728321559367811092) (lf 1859747) (lf 1859747)) (lf 3408231)) (node (node (lf 720662262378037388) (lf 1008918473160097832) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 8559955857719852957704) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407076245678) (lf 7305703374689027883040) (lf 131407076245678) (lf 131407076245678)) (lf 1008892084880637963))) (node (node (node (lf 1335443) (lf 119856096297018) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 1035937872303685684) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972619) (lf 1071984263790657544) (lf 14966972619) (lf 14966972619)) (node (lf 3211535) (lf 1044931877553242160) (lf 3211535) (lf 3211535))) (node (node (lf 7527046280383705464964) (lf 1008892084880736284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 1035937872303685690) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510288969) (lf 6125012668180596998164) (lf 6510288969) (lf 6510288969)) (lf 3506497)) (node (node (lf 116558232961156) (lf 900814488306286632) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015575691422) (lf 8486511192379956658252) (lf 105015575691422) (lf 105015575691422)) (node (lf 108203214755541699262988326) (lf 7674566193072293806102) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506545)) (node (node (lf 12819095707) (lf 864785690750517292) (lf 12819095707) (lf 12819095707)) (node (lf 57729259986953) (lf 7305604282303086018568) (lf 57729259986953) (lf 57729259986953)) (node (lf 811059) (lf 828753601907441700) (lf 811059) (lf 811059)) (lf 116557292929064))) (node (node (node (lf 11074084997) (lf 105560230330379) (lf 11074084997) (lf 11074084997)) (node (lf 94569476931722) (lf 119853881704500) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085556937) (lf 8559955859918876213260) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293467) (lf 15973417048) (lf 3293467) (lf 3293467))) (node (node (lf 1695879) (lf 1008892084880834588) (lf 1695879) (lf 1695879)) (node (lf 34638307680279) (lf 1117015860944044090) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794205) (lf 8560009907512451268628) (lf 1794205) (lf 1794205)) (lf 3375437)) (node (node (lf 5972959253) (lf 136347495333928) (lf 5972959253) (lf 5972959253)) (node (lf 5033730115) (lf 9150593986731289870426) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 1044936278686892054) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391869)) (node (node (lf 123708011454609) (lf 1008900880973905964) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035271) (lf 8560027915313891016712) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121147447) (lf 101166076330020) (lf 8121147447) (lf 8121147447)) (lf 954857688331354156))) (node (node (node (lf 1630343) (lf 1117004866834595916) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 7822320307239519846454) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728707) (lf 7010483400919983849484) (lf 1728707) (lf 1728707)) (node (lf 3408169) (lf 936857580050448454) (lf 3408169) (lf 3408169))) (node (node (lf 10805715085) (lf 1116978477548388380) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 8486484164185122619456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690018337) (lf 7674593213570546450452) (lf 53332690018337) (lf 53332690018337)) (lf 3391835)) (node (node (lf 981871590588432522) (lf 123151745237032) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13490495683) (lf 7010393326728413020168) (lf 13490495683) (lf 13490495683)) (node (lf 136904835915977) (lf 720660608680460314) (lf 136904835915977) (lf 136904835915977)) (lf 85771235426332)) (node (node (lf 15235080355) (lf 9150539918246993887276) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 7674638242969750470664) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712122600) (lf 891813892429758502) (lf 16712122600) (lf 16712122600)) (lf 112159246352436)))) (node (node (node (node (lf 1106053) (lf 1008906381418037302) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 900825483422728244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 7674737322161552801800) (lf 1695823) (lf 1695823)) (node (lf 3547567) (lf 7453277332776530870314) (lf 3547567) (lf 3547567))) (node (node (lf 42333143932933) (lf 1117019160485757030) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040583343) (lf 1008906379203444790) (lf 16040583343) (lf 16040583343)) (node (lf 122059885166742) (lf 5682272796012252938260) (lf 122059885166742) (lf 122059885166742)) (lf 3359035)) (node (node (lf 12013756563) (lf 8486457122796149047324) (lf 12013756563) (lf 12013756563)) (node (lf 4362592315) (lf 9150593976835685220424) (lf 4362592315) (lf 4362592315)) (node (lf 15638225061) (lf 7674755343157132083220) (lf 15638225061) (lf 15638225061)) (lf 3359083)) (node (node (lf 6375612447) (lf 1008922871206674472) (lf 6375612447) (lf 6375612447)) (node (lf 15503843527) (lf 6124994647185017716744) (lf 15503843527) (lf 15503843527)) (node (lf 202317388120144) (lf 882806692772347936) (lf 202317388120144) (lf 202317388120144)) (lf 85771235967004))) (node (node (node (lf 1089541) (lf 9329000506) (lf 1089541) (lf 1089541)) (node (lf 10920940892388331929608) (lf 981896874993221684) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 16040845519) (lf 6051198665889813790732) (lf 16040845519) (lf 16040845519)) (node (lf 3326223) (lf 130854635896894) (lf 3326223) (lf 3326223))) (node (node (lf 647215) (lf 774704901304713244) (lf 647215) (lf 647215)) (node (lf 3557187619) (lf 1008918473160097850) (lf 3557187619) (lf 3557187619)) (node (lf 52232909840411) (lf 7305604288900155785236) (lf 52232909840411) (lf 52232909840411)) (lf 3227973)) (node (node (lf 3691241495) (lf 1035922479140667432) (lf 3691241495) (lf 3691241495)) (node (lf 175926223028256) (lf 9150621000632472748108) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777095) (lf 6493992586751244533782) (lf 131407277777095) (lf 131407277777095)) (lf 3473779)) (node (node (lf 14966841503) (lf 1008900880973856812) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745221) (lf 828750301493461000) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023635) (lf 747687704002871332) (lf 2023635) (lf 2023635)) (lf 123154631229480))) (node (node (node (lf 13221601413) (lf 954873081225707592) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1117015860944044084) (lf 26941055131661) (lf 26941055131661)) (node (lf 8265082710607389065360) (lf 6493929530858903093260) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3473693) (lf 891817185730150462) (lf 3473693) (lf 3473693))) (node (node (lf 7600842271574581133446) (lf 819740897981153308) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 7822320312737077985344) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1745101) (lf 6493992585651732906004) (lf 1745101) (lf 1745101)) (lf 3490125)) (node (node (lf 1261056276323024916) (lf 918834384642424872) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 14161584323) (lf 765696606900404250) (lf 14161584323) (lf 14161584323)) (node (lf 8121032807) (lf 936831191771381782) (lf 8121032807) (lf 8121032807)) (lf 3506557)) (node (node (lf 1008911880453079184) (lf 8486367059599694495788) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912455598217) (lf 7305658325498614562824) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712130791) (lf 936838888352776228) (lf 16712130791) (lf 16712130791)) (lf 94567060553772))) (node (node (node (lf 79791760605864921497911300) (lf 1008922874092453972) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 900819988146356278) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 7674584201973245181964) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195179) (lf 999907975236354118) (lf 3195179) (lf 3195179))) (node (node (lf 11879456905) (lf 8486367050803601473564) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 9150593972437638709312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457315872) (lf 6494019607249497178132) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539291)) (node (node (lf 15944730714125) (lf 981890277923356712) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295834821) (lf 6051198663690790535176) (lf 14295834821) (lf 14295834821)) (node (lf 1630362445917470762) (lf 828755800259641370) (lf 1630362445917470762) (lf 1630362445917470762)) (lf 819740903416971292)) (node (node (lf 1351717) (lf 1116987273641803820) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 882806691161735176) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712007864) (lf 999900283486847014) (lf 16712007864) (lf 16712007864)) (lf 119856096297012)))) (node (node (node (node (lf 1597573) (lf 1116992772475125814) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1008911876090232884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 1071965572092706824) (lf 5302214727) (lf 5302214727)) (node (lf 3227913) (lf 1044928579018358826) (lf 3227913) (lf 3227913))) (node (node (lf 81000834017446539126980612) (lf 85765396955164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477613) (lf 918839882200645690) (lf 4362477613) (lf 4362477613)) (node (lf 1108007568218308758) (lf 6272568606372032331796) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3522875)) (node (node (lf 29139004465171) (lf 981870487788011548) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228341815) (lf 8265096220299510841420) (lf 4228341815) (lf 4228341815)) (node (lf 15571108004) (lf 999880487445659668) (lf 15571108004) (lf 15571108004)) (lf 3506539)) (node (node (lf 4228112407) (lf 1008926169741606952) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 7010438362724686807048) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657384043480219696) (lf 130854233047072) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 94567328481320))) (node (node (node (lf 1409392645) (lf 900825487650652224) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 1117004865827602484) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750395977) (lf 828743704692031500) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293463) (lf 130855038550084) (lf 3293463) (lf 3293463))) (node (node (lf 1302673) (lf 8264916049926136627228) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 1008922871206674490) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 6125039689778361270292) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260743)) (node (node (lf 819742003734659206) (lf 105557411659816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691323553) (lf 9150566961834990714964) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 6494019608349008805910) (lf 131407143526599) (lf 131407143526599)) (lf 3424633)) (node (node (lf 6509830173) (lf 7379517379178834346028) (lf 6509830173) (lf 6509830173)) (node (lf 48933703852041) (lf 6125057697579801018376) (lf 48933703852041) (lf 48933703852041)) (node (lf 1728691) (lf 765702102512386084) (lf 1728691) (lf 1728691)) (lf 136348770959400))) (node (node (node (lf 1105927) (lf 1117002667811340360) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 900819985864540214) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229187940496) (lf 7010456379322219577356) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195173) (lf 891820484265033796) (lf 3195173) (lf 3195173))) (node (node (lf 3288473613) (lf 8043600157037493141532) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 900825485704495168) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 8191093040436098662420) (lf 1826911) (lf 1826911)) (lf 3342673)) (node (node (lf 50031738724379) (lf 1035927976698888232) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 114357061746768) (lf 15235342531) (lf 15235342531)) (node (lf 66527500754985) (lf 1071984264730181654) (lf 66527500754985) (lf 66527500754985)) (lf 3408255)) (node (node (lf 2886000675) (lf 9150485875051465343020) (lf 2886000675) (lf 2886000675)) (node (lf 936859236700815496) (lf 1071947979906400264) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781943) (lf 828755801064947750) (lf 16577781943) (lf 16577781943)) (lf 100064618266676))) (node (node (node (lf 109960357789828) (lf 1117009265149542484) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 8265060179407863906358) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486509076) (lf 828755799320117260) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3457325) (lf 1071984268219842634) (lf 3457325) (lf 3457325))) (node (node (lf 14027202705) (lf 7822320292945868685340) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 8486421118188385828936) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321377) (lf 855785094202769428) (lf 15101321377) (lf 15101321377)) (lf 3375457)) (node (node (lf 1279039888305635340) (lf 954873077803057192) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14295801989) (lf 828743704423596040) (lf 14295801989) (lf 14295801989)) (node (lf 7315742765) (lf 828752502127362080) (lf 7315742765) (lf 7315742765)) (lf 864776894657298443)) (node (node (lf 11611185315) (lf 954863182198259764) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 101164197281800) (lf 44535388921925) (lf 44535388921925)) (node (lf 210014640521278) (lf 7305793449980110340134) (lf 210014640521278) (lf 210014640521278)) (lf 9329000500))))) (node (node (node (node (node (lf 548869) (lf 100064886734902) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1116992771199516724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386380) (lf 855758701897170952) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 3260675) (lf 891803991590617126) (lf 3260675) (lf 3260675))) (node (node (lf 352267) (lf 1117012563684425818) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 8265096208204882935862) (lf 12819243183) (lf 12819243183)) (node (lf 14967005383) (lf 8560081960708442816524) (lf 14967005383) (lf 14967005383)) (node (lf 3473717) (lf 130857453813848) (lf 3473717) (lf 3473717))) (node (node (lf 10134659219) (lf 9150485866255372320796) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 8486457146985404858440) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 855765298966937620) (lf 7181492323) (lf 7181492323)) (lf 3514795)) (node (node (lf 88521223348365) (lf 1117002666804314152) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 7674512142180183867400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040902830) (lf 8560036935707285307424) (lf 16040902830) (lf 16040902830)) (lf 954848892238331932))) (node (node (node (lf 1204363) (lf 112159514787898) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 954873077803057204) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966989007) (lf 999873890375893000) (lf 14966989007) (lf 14966989007)) (node (lf 3293453) (lf 882802289893998640) (lf 3293453) (lf 3293453))) (node (node (lf 112711552966797) (lf 918820090991149084) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 918844280247222330) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973385289) (lf 675621313871790100) (lf 5973385289) (lf 5973385289)) (lf 3408193)) (node (node (lf 85771907383428) (lf 9150620974244193681436) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935550622) (lf 8486484170782192386124) (lf 105565935550622) (lf 105565935550622)) (node (lf 57731273252903) (lf 828747003898052630) (lf 57731273252903) (lf 57731273252903)) (lf 3441009)) (node (node (lf 12819112095) (lf 1117015860944044072) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 1071939183813246984) (lf 44535120453641) (lf 44535120453641)) (node (lf 974931) (lf 1071984265401270304) (lf 974931) (lf 974931)) (lf 109960223064104))) (node (node (node (lf 4630814725) (lf 1008911876090232843) (lf 4630814725) (lf 4630814725)) (node (lf 96218878664867) (lf 1117009263874179124) (lf 96218878664867) (lf 96218878664867)) (node (lf 6510223377) (lf 7674512144379207122956) (lf 6510223377) (lf 6510223377)) (node (lf 3195163) (lf 1044949475108126800) (lf 3195163) (lf 3195163))) (node (node (lf 1695883) (lf 918820090991247388) (lf 1695883) (lf 1695883)) (node (lf 11363716796102272647188) (lf 1117012562409111610) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843419) (lf 7305631310497920057364) (lf 1843419) (lf 1843419)) (lf 3490121)) (node (node (lf 5972959255) (lf 123151745187880) (lf 5972959255) (lf 5972959255)) (node (lf 869299194036617376) (lf 9150621005030519259220) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266394310) (lf 855785094336987158) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3187075)) (node (node (lf 123708011454623) (lf 864785690750566444) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912455614661) (lf 7305649318299359805448) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023543) (lf 7674638258362913259556) (lf 2023543) (lf 2023543)) (lf 94567328596012))) (node (node (node (lf 1122439) (lf 1008918476045942860) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 7822284278442500816950) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 6125039685380314759180) (lf 14295916739) (lf 14295916739)) (node (lf 3260711) (lf 999906875724726340) (lf 3260711) (lf 3260711))) (node (node (lf 5436088337) (lf 954848888547131420) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 954868681233039424) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008928926708908190) (lf 7231871355800711905300) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490133)) (node (node (lf 8043492070650799079562) (lf 112155286781992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953832472922519257092) (lf 6051162634893771505672) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500509225) (lf 7231844337501482516506) (lf 66527500509225) (lf 66527500509225)) (lf 9060024331)) (node (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 7010555456314998652936) (lf 1663051) (lf 1663051)) (node (lf 1693419988264583256) (lf 1071953479477887014) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 105557411659787)))) (node (node (node (node (lf 286739) (lf 981884783653765174) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 123151745237044) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724033677) (lf 882780299661443080) (lf 114912724033677) (lf 114912724033677)) (node (lf 3449251) (lf 1044926379995103270) (lf 3449251) (lf 3449251))) (node (node (lf 1400971) (lf 123154631311456) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 981884781439172662) (lf 16040452267) (lf 16040452267)) (node (lf 14966907031) (lf 936825694213242892) (lf 14966907031) (lf 14966907031)) (lf 3424567)) (node (node (lf 10403111059) (lf 9150503880653881835548) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 9150566955237920948296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 882786896731209748) (lf 15504007363) (lf 15504007363)) (lf 3424615)) (node (node (lf 1302559) (lf 112157300195368) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 1071938084301602824) (lf 13893181639) (lf 13893181639)) (node (lf 131407076245678) (lf 7674638256163890004000) (lf 131407076245678) (lf 131407076245678)) (lf 1008892087766876188))) (node (node (node (lf 1597587) (lf 123154631229498) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 109958276907060) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714443) (lf 5534689831825006821388) (lf 16040714443) (lf 16040714443)) (node (lf 3244303) (lf 130853695586352) (lf 3244303) (lf 3244303))) (node (node (lf 7527046286980976582794) (lf 1035913683047612444) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995944592) (lf 109958276907066) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120967257) (lf 828747003763834900) (lf 8120967257) (lf 8120967257)) (lf 3522881)) (node (node (lf 954848892909928580) (lf 918828887084204072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 1008918473831350348) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 720658409657204758) (lf 131407277777123) (lf 131407277777123)) (lf 3539313)) (node (node (lf 14966579355) (lf 900814488306352172) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 6051252706886319079432) (lf 48933703852101) (lf 48933703852101)) (node (lf 679987) (lf 7010510435711887654948) (lf 679987) (lf 679987)) (lf 116557561364520))) (node (node (node (lf 13221568645) (lf 1116998269764829248) (lf 13221568645) (lf 13221568645)) (node (lf 95668988559498) (lf 1117012562409111604) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085556881) (lf 1071938084570038284) (lf 123709085556881) (lf 123709085556881)) (node (lf 3375389) (lf 130857454469224) (lf 3375389) (lf 3375389))) (node (node (lf 1433759) (lf 1035913683047710748) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 1117019159478976570) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843413) (lf 1071944682176774164) (lf 1843413) (lf 1843413)) (lf 3391821)) (node (node (lf 5972860937) (lf 100059450884136) (lf 5972860937) (lf 5972860937)) (node (lf 5033746499) (lf 1117012562409242714) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266164902) (lf 855766398478565398) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479)) (node (node (lf 864779649745649808) (lf 1116987273641410604) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 114912455614601) (lf 6494001586253917896712) (lf 114912455614601) (lf 114912455614601)) (node (lf 974951) (lf 1044936279626416164) (lf 974951) (lf 974951)) (lf 981879286095626284))) (node (node (node (lf 1122313) (lf 1117004867103031372) (lf 1122313) (lf 1122313)) (node (lf 96768634470540) (lf 8043681236124437119030) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728659) (lf 7231844329804901122060) (lf 1728659) (lf 1728659)) (node (lf 3424553) (lf 8191291226307494019142) (lf 3424553) (lf 3424553))) (node (node (lf 11879456909) (lf 7379562406379015110684) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 981890278997311552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 747678907909849108) (lf 53332689952801) (lf 53332689952801)) (lf 3440987)) (node (node (lf 1286173) (lf 136347495383080) (lf 1286173) (lf 1286173)) (node (lf 13758931139) (lf 5534689829625983565832) (lf 13758931139) (lf 13758931139)) (node (lf 16712016073) (lf 6272631660065350516762) (lf 16712016073) (lf 16712016073)) (lf 774704907143184412)) (node (node (lf 12013887651) (lf 9150566939844758159404) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 792708307113869320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905708339384) (lf 909828290939273254) (lf 136905708339384) (lf 136905708339384)) (lf 112159514787892)))) (node (node (node (node (lf 1138821) (lf 1035927979182309430) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 918839882200645684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 891787498916200456) (lf 5436465227) (lf 5436465227)) (node (lf 3383707) (lf 792726998811541546) (lf 3383707) (lf 3383707))) (node (node (lf 42334217805837) (lf 1117019160754192486) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 1035927976967716918) (lf 1450033) (lf 1450033)) (node (lf 135254830104726) (lf 5903633724897170210836) (lf 135254830104726) (lf 135254830104726)) (lf 3391803)) (node (node (lf 14161240211) (lf 954848890023739420) (lf 14161240211) (lf 14161240211)) (node (lf 4362592311) (lf 1035937872572366920) (lf 4362592311) (lf 4362592311)) (node (lf 15235326117) (lf 1071967771921301524) (lf 15235326117) (lf 15235326117)) (lf 3391851)) (node (node (lf 2080595991) (lf 1035944469373550632) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 6272568599774962565128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317388120112) (lf 909828290536620064) (lf 202317388120112) (lf 202317388120112)) (lf 1116978478555529244))) (node (node (node (lf 872488965) (lf 136347495383047) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331913224) (lf 1008918473160097844) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8781650092566125297862) (lf 6124985642184786214924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3211543) (lf 891820490707484740) (lf 3211543) (lf 3211543))) (node (node (lf 81605370723245044590002182) (lf 7084324429206577840156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 112157300195386) (lf 3557187603) (lf 3557187603)) (node (lf 1558297154224275530) (lf 693635712381304852) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162439)) (node (node (lf 10256632915856606773254) (lf 94565113888808) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926222913568) (lf 1117004865827848268) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 6494001593950499291158) (lf 131407277777063) (lf 131407277777063)) (lf 3252619)) (node (node (lf 1318945) (lf 94565113954348) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 720650713075810312) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 8560036937906308562980) (lf 2023603) (lf 2023603)) (lf 126453166161960))) (node (node (node (lf 11074183301) (lf 1008916276754251848) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 126450951569460) (lf 24741897609229) (lf 24741897609229)) (node (lf 941365585509941392) (lf 6051225687487578062860) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3490077) (lf 936853182003937342) (lf 3490077) (lf 3490077))) (node (node (lf 1187857) (lf 7379517370382741323804) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 8043681241621995257920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1745053) (lf 7010501419716539875348) (lf 1745053) (lf 1745053)) (lf 3178833)) (node (node (lf 1261056276323008520) (lf 954863182198259752) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 15235326147) (lf 1044931878425788464) (lf 15235326147) (lf 15235326147)) (node (lf 7047274569) (lf 999881586957287446) (lf 7047274569) (lf 7047274569)) (lf 3539325)) (node (node (lf 1008911880453062800) (lf 7527172396562072010796) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128106595131529) (lf 7674593206973476683784) (lf 128106595131529) (lf 128106595131529)) (node (lf 2040055) (lf 1044925280483475492) (lf 2040055) (lf 2040055)) (lf 94567328989228))) (node (node (node (lf 79174032212100) (lf 116555346771979) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 9150485880549023481910) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623812) (lf 738667310608580620) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3244331) (lf 1044943972181147718) (lf 3244331) (lf 3244331))) (node (node (lf 14026940553) (lf 864776897476165660) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 7822338331533634011208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457250336) (lf 828755799856988180) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277151)) (node (node (lf 18143888187405) (lf 1008911876090232872) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490495621) (lf 6124985639985762959368) (lf 13490495621) (lf 13490495621)) (node (lf 1630362445917274154) (lf 1044919782925336602) (lf 1630362445917274154) (lf 1630362445917274154)) (lf 85770967138332)) (node (node (lf 29140078370853) (lf 100059450884148) (lf 29140078370853) (lf 29140078370853)) (node (lf 981896882577490058) (lf 891813890416492552) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 25502318700) (lf 1044936279760633894) (lf 25502318700) (lf 25502318700)) (lf 123154362794036)))) (node (node (node (node (lf 1138823) (lf 105557411708939) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 1035933474257109044) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 936823495189987336) (lf 6375989323) (lf 6375989323)) (node (lf 3326217) (lf 909828291610361904) (lf 3326217) (lf 3326217))) (node (node (lf 81000834017453136398098442) (lf 819740897712603164) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288702993) (lf 954868679756480570) (lf 3288702993) (lf 3288702993)) (node (lf 53332287332425) (lf 6493929535256949604372) (lf 53332287332425) (lf 53332287332425)) (lf 3277119)) (node (node (lf 3557007381) (lf 9150566931048665137180) (lf 3557007381) (lf 3557007381)) (node (lf 4228341807) (lf 8486457149184428113996) (lf 4228341807) (lf 4228341807)) (node (lf 127558517031076) (lf 1044916484390453268) (lf 127558517031076) (lf 127558517031076)) (lf 3539307)) (node (node (lf 6375596055) (lf 119853881704488) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 7231799291609604079624) (lf 57729259987013) (lf 57729259987013)) (node (lf 974965) (lf 7674755349754201849888) (lf 974965) (lf 974965)) (lf 9060122664))) (node (node (node (lf 2483134469) (lf 900825487919087680) (lf 2483134469) (lf 2483134469)) (node (lf 58827831861283) (lf 981901273039798324) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436448841) (lf 7010429357724455305228) (lf 5436448841) (lf 5436448841)) (node (lf 3408153) (lf 936857586492899398) (lf 3408153) (lf 3408153))) (node (node (lf 1433745) (lf 8486276978811053899804) (lf 1433745) (lf 1433745)) (node (lf 100067571941522) (lf 116555346772026) (lf 100067571941522) (lf 100067571941522)) (node (lf 14967070923) (lf 6493974571253223391252) (lf 14967070923) (lf 14967070923)) (lf 3293511)) (node (node (lf 2214780949) (lf 109955995041832) (lf 2214780949) (lf 2214780949)) (node (lf 106115288670369) (lf 8486511196778003169364) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 7231916392896497319958) (lf 131407143526567) (lf 131407143526567)) (lf 3449251)) (node (node (lf 53330676293661) (lf 7822239236948668891180) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874249) (lf 6272631650169745866760) (lf 57729796874249) (lf 57729796874249)) (node (lf 135255098540210) (lf 8560054952304818077732) (lf 135255098540210) (lf 135255098540210)) (lf 94567060111404))) (node (node (node (lf 73735) (lf 1117002668079775816) (lf 73735) (lf 73735)) (node (lf 59926403915789) (lf 918834384642457654) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 7231817308207136849932) (lf 1728595) (lf 1728595)) (node (lf 3227941) (lf 8191246189211708604484) (lf 3227941) (lf 3227941))) (node (node (lf 5435957261) (lf 8264961085922410414108) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 8265060184905422045248) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338139) (lf 1071946881200062484) (lf 6510338139) (lf 6510338139)) (lf 3375445)) (node (node (lf 85231410240267290920763402) (lf 100062672109608) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 1044949470611832912) (lf 15235375299) (lf 15235375299)) (node (lf 57731273269289) (lf 6051252716781923729434) (lf 57731273269289) (lf 57731273269289)) (lf 3441023)) (node (node (lf 3422904355) (lf 7822338316140471222316) (lf 3422904355) (lf 3422904355)) (node (lf 8560226109437932765320) (lf 6494019600652427411464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2023607) (lf 828759099599880230) (lf 2023607) (lf 2023607)) (lf 100064886702132))) (node (node (node (lf 109960827576454) (lf 1008926169741606923) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243499) (lf 8486421108292781178934) (lf 4228243499) (lf 4228243499)) (node (lf 14295916741) (lf 7453250294686092181516) (lf 14295916741) (lf 14295916741)) (node (lf 3244337) (lf 999913472794493008) (lf 3244337) (lf 3244337))) (node (node (lf 7674638256168252833928) (lf 8043681221830785957916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16644513974) (lf 918844282260521032) (lf 16644513974) (lf 16644513974)) (node (lf 123710025113761) (lf 909828289731313684) (lf 123710025113761) (lf 123710025113761)) (lf 3408225)) (node (node (lf 1279038238836817932) (lf 981894675969933352) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7822338331541218279556) (lf 7010429355525432049672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 893005) (lf 738678305724858400) (lf 893005) (lf 893005)) (lf 900805696441352220)) (node (node (lf 11611185285) (lf 981884780365135924) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 1044936277747367944) (lf 44535388921869) (lf 44535388921869)) (node (lf 25636356158) (lf 7674728331454972461094) (lf 25636356158) (lf 25636356158)) (lf 136348502523956))))) (node (node (node (node (node (lf 155659) (lf 900819990092513334) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 109955995090996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531337228) (lf 1071961174046130184) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 3293443) (lf 1071967773129261094) (lf 3293443) (lf 3293443))) (node (node (lf 614411) (lf 1035951068658057312) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 8486457137089800208438) (lf 16040468655) (lf 16040468655)) (node (lf 14967005335) (lf 882806691430170636) (lf 14967005335) (lf 14967005335)) (lf 3506485)) (node (node (lf 10403094675) (lf 8265060165114212745244) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 954873079279550536) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1892579) (lf 1071961174851436564) (lf 1892579) (lf 1892579)) (lf 3539297)) (node (node (lf 10805813397) (lf 954875276826345512) (lf 10805813397) (lf 10805813397)) (node (lf 12027736542807803314182) (lf 666607517547266056) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407076245678) (lf 1071947981517013024) (lf 131407076245678) (lf 131407076245678)) (lf 981870486713761803))) (node (node (node (lf 1335435) (lf 116557292929082) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 981894675969933364) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040730831) (lf 1044909887320686600) (lf 16040730831) (lf 16040730831)) (node (lf 3326221) (lf 936845485422542896) (lf 3326221) (lf 3326221))) (node (node (lf 6346382602072256233604) (lf 954848888546983964) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 954873077803057210) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120901717) (lf 1071939184618553364) (lf 8120901717) (lf 8120901717)) (lf 3440961)) (node (node (lf 954848892909928580) (lf 1116978477548781596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935485086) (lf 981896876067078220) (lf 105565935485086) (lf 105565935485086)) (node (lf 13208400238713586335814) (lf 6493974572352735019030) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3457393)) (node (node (lf 14966595743) (lf 126450951569448) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745223) (lf 5903651732698609958920) (lf 57730333745223) (lf 57730333745223)) (node (lf 974899) (lf 6272640672762163413028) (lf 974899) (lf 974899)) (lf 109960491499560))) (node (node (node (lf 9463472261) (lf 1035933476472012864) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 1008926169741606964) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553310987325458780586000) (lf 666609716570521612) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244315) (lf 130855843856464) (lf 3244315) (lf 3244315))) (node (node (lf 1302663) (lf 954848888547082268) (lf 1302663) (lf 1302663)) (node (lf 1387172460461588500) (lf 1035951066443415610) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794261) (lf 7674566191972782178324) (lf 1794261) (lf 1794261)) (lf 3195211)) (node (node (lf 5972877321) (lf 126450682724392) (lf 5972877321) (lf 5972877321)) (node (lf 106115221553312) (lf 1117009263874359380) (lf 106115221553312) (lf 106115221553312)) (node (lf 9076870068535266394278) (lf 909828289865531414) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3219847)) (node (node (lf 106113677893777) (lf 900814488306401324) (lf 106113677893777) (lf 106113677893777)) (node (lf 128106595147973) (lf 7674584199774221926408) (lf 128106595147973) (lf 128106595147973)) (node (lf 991351) (lf 792723700276658212) (lf 991351) (lf 991351)) (lf 864785690750451723))) (node (node (node (lf 1237127) (lf 112157300195339) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 864791191127326774) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 6493974566855176880140) (lf 14295916691) (lf 14295916691)) (node (lf 3309863) (lf 1044942872669519940) (lf 3309863) (lf 3309863))) (node (node (lf 5436219409) (lf 981870486714007580) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 9150539929242110165056) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 7305658332095684329492) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 981871590655615114) (lf 116553870164008) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11953868501719538221060) (lf 6272523563778688778248) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712016103) (lf 7305631313796454940698) (lf 16712016103) (lf 16712016103)) (lf 9328607239)) (node (node (lf 11476983971) (lf 8265096202707324796972) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 7231916385199915925512) (lf 58829174317131) (lf 58829174317131)) (node (lf 1693419988130267224) (lf 855785095410728998) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 109960223064116)))) (node (node (node (node (lf 548899) (lf 1008906381149601846) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 7114014772) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758931085) (lf 8560172030501967134728) (lf 13758931085) (lf 13758931085)) (node (lf 3482023) (lf 130853024497702) (lf 3482023) (lf 3482023))) (node (node (lf 1663115) (lf 1117015861950873696) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 9150566945342316298294) (lf 12819226791) (lf 12819226791)) (node (lf 16577716375) (lf 1044912086343942156) (lf 16577716375) (lf 16577716375)) (lf 3473719)) (node (node (lf 12013723795) (lf 8043735265026314502172) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 8486511190180933402696) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1071964473386369044) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 2214846491) (lf 1117004865827602472) (lf 2214846491) (lf 2214846491)) (node (lf 15503794375) (lf 5903633718300100444168) (lf 15503794375) (lf 15503794375)) (node (lf 7315726417) (lf 792721501253402656) (lf 7315726417) (lf 7315726417)) (lf 1035913685531148316))) (node (node (node (lf 1597603) (lf 126453166161978) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 1117002666804314164) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972615) (lf 5682263784414951669772) (lf 14966972615) (lf 14966972615)) (node (lf 3260687) (lf 909831590682116158) (lf 3260687) (lf 3260687))) (node (node (lf 7527046286980775231620) (lf 85769020833820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 1117002666804314170) (lf 3691421747) (lf 3691421747)) (node (lf 8120901705) (lf 7010456383720266088468) (lf 8120901705) (lf 8120901705)) (lf 3547567)) (node (node (lf 116558702747780) (lf 954857684640038952) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738356162593) (lf 9150593979034708475980) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 1071944682310991894) (lf 128108608643271) (lf 128108608643271)) (lf 3359091)) (node (node (lf 12819095703) (lf 918828887084269612) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874309) (lf 6125039683181291503624) (lf 57729796874309) (lf 57729796874309)) (node (lf 13651122103079349665842) (lf 7305658340891777351716) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 119856096297000))) (node (node (node (lf 10000375941) (lf 1116998270033264704) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1035951066443415604) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 6051207673089068548108) (lf 123709085524113) (lf 123709085524113)) (node (lf 3391773) (lf 7305793463174249873470) (lf 3391773) (lf 3391773))) (node (node (lf 1695903) (lf 85769020932124) (lf 1695903) (lf 1695903)) (node (lf 65425170161687) (lf 136347495776314) (lf 65425170161687) (lf 65425170161687)) (node (lf 1843405) (lf 6125057704176870785044) (lf 1843405) (lf 1843405)) (lf 3440973)) (node (node (lf 5972959241) (lf 864791188308672552) (lf 5972959241) (lf 5972959241)) (node (lf 13356277955) (lf 1117015860944126048) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 7674737329858134196246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441021)) (node (node (lf 1008894837821505680) (lf 7822284272944942678060) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128106595147913) (lf 828753600028393480) (lf 128106595147913) (lf 128106595147913)) (node (lf 974903) (lf 7674737337554715590692) (lf 974903) (lf 974903)) (lf 1008900883859898412))) (node (node (node (lf 2751537157) (lf 981901276328181844) (lf 2751537157) (lf 2751537157)) (node (lf 95119165653132) (lf 8265042165009354391606) (lf 95119165653132) (lf 95119165653132)) (node (lf 1744981) (lf 7305631306099873546252) (lf 1744981) (lf 1744981)) (node (lf 3457321) (lf 8560226107782356140102) (lf 3457321) (lf 3457321))) (node (node (lf 14026940557) (lf 7822284264148849655836) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 9150566950839874437184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287299617) (lf 8191102047635353419796) (lf 53332287299617) (lf 53332287299617)) (lf 3473755)) (node (node (lf 18143888236565) (lf 900825483422728232) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295802051) (lf 5682263782215928414216) (lf 14295802051) (lf 14295802051)) (node (lf 136355080093896) (lf 6493992588950267789338) (lf 136355080093896) (lf 136355080093896)) (lf 85770967089180)) (node (node (lf 15235113123) (lf 1008900881645305900) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 8560081958509419560968) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712122552) (lf 936849888703545382) (lf 16712122552) (lf 16712122552)) (lf 116557292929076)))) (node (node (node (node (lf 1204357) (lf 100064887128118) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 954868679756480564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 8191246156226359771144) (lf 5436465223) (lf 5436465223)) (node (lf 3178761) (lf 8560081977201117233194) (lf 3178761) (lf 3178761))) (node (node (lf 80999653353768227677749252) (lf 136347495776267) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 1116992771199942710) (lf 35737416605737) (lf 35737416605737)) (node (lf 135254024700054) (lf 6051207677487115059220) (lf 135254024700054) (lf 135254024700054)) (lf 3440955)) (node (node (lf 7748434236364146507923) (lf 9150539909450900865052) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592303) (lf 1117002666804592712) (lf 4362592303) (lf 4362592303)) (node (lf 15637979301) (lf 936830092259754004) (lf 15637979301) (lf 15637979301)) (lf 3441003)) (node (node (lf 4228112411) (lf 116555346772008) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 6493929528659879837704) (lf 1646665) (lf 1646665)) (node (lf 202317387923504) (lf 936849888300892192) (lf 202317387923504) (lf 202317387923504)) (lf 1116978478823964700))) (node (node (node (lf 2483101701) (lf 136348502523962) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1035940071326974004) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 6272559594774731063308) (lf 1712209) (lf 1712209)) (node (lf 3227927) (lf 909834889216999492) (lf 3227927) (lf 3227927))) (node (node (lf 1187979) (lf 7822194192156302082076) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 1117004865827602490) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275482) (lf 1071941383641841684) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211591)) (node (node (lf 12282159251) (lf 100059182432296) (lf 12282159251) (lf 12282159251)) (node (lf 106115691389105) (lf 8486484175180238897236) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805324288199) (lf 828753600967917590) (lf 135805324288199) (lf 135805324288199)) (lf 3375481)) (node (node (lf 2214830097) (lf 819749694074175532) (lf 2214830097) (lf 2214830097)) (node (lf 57729259970569) (lf 8560009900915381501960) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859795) (lf 7010528450110397169700) (lf 1859795) (lf 1859795)) (lf 9329000488))) (node (node (node (lf 13221666949) (lf 1008916277022687304) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 1117019159478976564) (lf 59926403964965) (lf 59926403964965)) (node (lf 1008921229322190992) (lf 6125012663782550487052) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3522845) (lf 1044939574134636606) (lf 3522845) (lf 3522845))) (node (node (lf 1140957193) (lf 7527091322972686172188) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 8265042170506912530496) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1679517) (lf 7674584206371291693076) (lf 1679517) (lf 1679517)) (lf 3211601)) (node (node (lf 1269787) (lf 981884780365135912) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 15973417077) (lf 13624729795) (lf 13624729795)) (node (lf 7047274537) (lf 1044917583902081046) (lf 7047274537) (lf 7047274537)) (lf 3359103)) (node (node (lf 2617548835) (lf 7822320301741961707564) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035209) (lf 747672310840082440) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712130743) (lf 130852890279972) (lf 16712130743) (lf 16712130743)) (lf 1116987274648551468))) (node (node (node (lf 900799099506311300) (lf 116557561544788) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 7822338321638029361206) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623764) (lf 8560027917512914272268) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260715) (lf 1071984267951407174) (lf 3260715) (lf 3260715))) (node (node (lf 11879587985) (lf 9150449837458353291292) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184567) (lf 8043699260418551283784) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401054597152) (lf 828759098391920660) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3318163)) (node (node (lf 10477894764999764770828) (lf 1035933474257109032) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14295867589) (lf 6272559592575707807752) (lf 14295867589) (lf 14295867589)) (node (lf 893035) (lf 6125057710773940551712) (lf 893035) (lf 893035)) (lf 85765799510027)) (node (node (lf 88253503491431971867082756) (lf 900819985864507444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 981897982089117834) (lf 909828288926007304) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 25636552798) (lf 130854233096230) (lf 25636552798) (lf 25636552798)) (lf 123154631229492)))) (node (node (node (node (lf 1204359) (lf 109960223064122) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 105560230330420) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 8191291192222633558024) (lf 6375989319) (lf 6375989319)) (node (lf 3178765) (lf 101166881636400) (lf 3178765) (lf 3178765))) (node (node (lf 95118293082253) (lf 85765799608348) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477609) (lf 981890277923356730) (lf 4362477609) (lf 4362477609)) (node (lf 66526963769429) (lf 828744804740546580) (lf 66526963769429) (lf 66526963769429)) (lf 3309887)) (node (node (lf 5704491029) (lf 8486511165991677591580) (lf 5704491029) (lf 5704491029)) (node (lf 96111964126363120197550110) (lf 954875278302806092) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15168209060) (lf 130851816538132) (lf 15168209060) (lf 15168209060)) (lf 3285391)) (node (node (lf 6375858207) (lf 1117012562409111592) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 7305586267904576503816) (lf 40136939708425) (lf 40136939708425)) (node (lf 958563) (lf 936836689329520672) (lf 958563) (lf 958563)) (lf 9328558120))) (node (node (node (lf 4630618117) (lf 918839882200645643) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 1008922871206674484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223437) (lf 7231790286609372577804) (lf 6510223437) (lf 6510223437)) (node (lf 3424537) (lf 130855172767814) (lf 3424537) (lf 3424537))) (node (node (lf 1695889) (lf 819740897712701468) (lf 1695889) (lf 1695889)) (node (lf 29140480991253) (lf 1117009263874179130) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 828750302298767380) (lf 122610245066907) (lf 122610245066907)) (lf 3342663)) (node (node (lf 1543675913) (lf 112155286732840) (lf 1543675913) (lf 1543675913)) (node (lf 106115624272048) (lf 1008922871877861460) (lf 106115624272048) (lf 106115624272048)) (node (lf 127008828350631) (lf 7305703369191469744150) (lf 127008828350631) (lf 127008828350631)) (lf 3473785)) (node (node (lf 6510092321) (lf 8264961094718503436332) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745161) (lf 6493992579054663139336) (lf 57730333745161) (lf 57730333745161)) (node (lf 991349) (lf 828759099465662500) (lf 991349) (lf 991349)) (lf 94561490010123))) (node (node (node (lf 188423) (lf 954875280248963148) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 954863182198292534) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 7305604284502109274124) (lf 6107603027) (lf 6107603027)) (node (lf 3162407) (lf 8560181070686570725444) (lf 3162407) (lf 3162407))) (node (node (lf 3288473609) (lf 8486322014807327686684) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 9150503900445091135552) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913153249393756454942) (lf 6494001592850987663380) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391829)) (node (node (lf 85232590831888008332066826) (lf 1116992771199516712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 5460866824533992112136) (lf 1613893) (lf 1613893)) (node (lf 8121032777) (lf 6125039693076896153626) (lf 8121032777) (lf 8121032777)) (lf 3473791)) (node (node (lf 11208532131) (lf 8043699245025388494892) (lf 11208532131) (lf 11208532131)) (node (lf 1044945627757707400) (lf 7010528434717234380808) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2039929) (lf 7305703377987562766374) (lf 2039929) (lf 2039929)) (lf 9060171828))) (node (node (node (lf 1138699) (lf 1008926172627337306) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 918834386655871030) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 765688908372852748) (lf 117112149942421) (lf 117112149942421)) (node (lf 3375413) (lf 1044949469739286608) (lf 3375413) (lf 3375413))) (node (node (lf 1204243) (lf 8265042150715703230492) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 9150503904843137646664) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101206689) (lf 936849887495585812) (lf 15101206689) (lf 15101206689)) (lf 3440993)) (node (node (lf 1279039888305586188) (lf 1008916274136809512) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1630279) (lf 7231790284410349322248) (lf 1630279) (lf 1630279)) (node (lf 892973) (lf 6494001599448057430048) (lf 892973) (lf 892973)) (lf 900805696709787676)) (node (node (lf 94569074278532) (lf 1008906378532012084) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 7231979435594699227144) (lf 42336231399437) (lf 42336231399437)) (node (lf 3187075) (lf 882796792335859750) (lf 3187075) (lf 3187075)) (lf 136347495333899))))))
set_option maxRecDepth 524288 in
private def p24220 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2be04480ae81570224055421380d2084a1f8c08f07e10fd604783f4843701a410d421780d2085a10ac069042908660348218849b02341264247811a091a124c08d0491092e046824a872b01ac1ca413b80ce04ea03ec06500f902a604480a8814f022405340ad811202b203cc06500f13a3e0458e8e82cb022c0b241638116058a0b4c08b02d13d260468f489d1701a47454f8f83463c2e0338f0a9f1b1a1433dc7290cf53bf603381a302750a8613c80e3065e0a8274ac06703463a5270ec0bd0b151bde00f802d07291a7e37b869e8e6b38741118bf68d9337b41668d468c871a84364461f8c3e1d14321462584ee036c77e82530c49197639a865d03f13e2e13780ed05551bd603481a305c204ea317c1a301a502d605a862f0e3e1bd426f4ecf80963b3a74dc08d1d353e26146858c9f0f019402580789f0b18bc05a4f0d808e01947864f8380963aca7c0c3cf00f13dfe07d8425884a034a305c60b01353a5609d80171d293df614382aa9ef71ad430b4f798e5a1abc35683349eef09ec77e46c78e8e1b1a7bac08d0502034a1f9c08f07e53dce07b81ce9ee30cf40e64f6f85ce0caa1fbc08f07ed3db6034828301a53dae1d884469ecb065c0418f649ed302fc06882a89ecf10cc7b347158e2a1d343ad85f69ecf0a442c44f6582060b343014f03806a026a397c0bf055518ce31980b4859f02ec06682a885970b3c165872e8c5318a405a47319e06081a333c74d0e6216ba312c0970c4a199a7b1c31312993d8602a81249ebf14d42c6469d8e3e1a727aec0bb019a0aaa7adc6370c8d3c4600880b51e22180233cc6f70cf1192e0cb80830c951ace39a86b29eb3078413646bf8d421afa7abc33705553d560c28ec88c970c7c0ae869f0dee192a305c60b01690996028826503c207fa315c62b01693c4e18280b51e26057279fc08d1e7d3d4e7a083349e37077c78d4f518c36188a11fc305047d3be60348ef89e9f0a141934f4d810a08fa79ac5bf1e693d2e18983309e930a0412646958e9a1a527a3c06500923a52797c0651e5d3d1607b82aa9e871b6c35086269e4719e4312c6f70c49099e04480ed04ce3c8a7a0c73b0d4d3cfe0f3828904993cf679d8a43023e233a79dc11d0242245279cc5e31e6f17d439c874d0e9519be394866e9df30a0c77c445b88b613ca79ac5c70bc51bae3a686ea9e67159c28d473b8e7a1cea318c63101691b7e3a686de9e63170c15882c29e5f03cc03a4f2d85620b02795c2b706360c22777c4270b111d5e3ac87571ddd3ca621380d29e4f10cc2724f058526162274ec067035e3c12331c7350cc5186e39a861a8c07017c30146938eb21a4a310c7470c411cbe2d785f51d3a1cba792c6150bf53c8e02880a68ce71d1c3394f1d80c23c8a32fc18f02e202d404c860b8c521d1430f46098d7e02d430586328bff197c33385ff0c12185c35e8f1c8c5b18b405a4f1d9e3a01ca35cc7350d713c8e0ed82069e430d341c54075809201d278fc08f0842034a31bc7350c6d180e05a862d0c0618dc09a4f1d800a0e1278dc28f00d20b7410946498e3e192278cc7450cbd19163a386448d6b1d1435a4f17816a18b430186b907053c5605a8f138c8a3c463a3862a9e1f0694142833b064d059e04581669e1b03a403a4f0b820a04ea780c08d1e013c2630486669e0f1d3438a4f0585be04ea781c667016a18243184f018516092277fc2df06720c8a77ec1db04093bee05d80bd06553be60ef821280f7019403d47278b2a183e30787269d273a4c2f04ef7803600bc0ff4077809a01da76ac5f90c2b1d5c30a87498e9217d274ac0f100e905ae045816a864b171c74a4323864a03341914691895211042af8ed48c27184c3484ef583d207ac2de4ef3837613ca778c15b02f13bbe2e385fa9ddb1ce4340c74d0d01183639d860d0d4e0cc2775c5d705ee17ba774c1e500613b9e2e785fa9dcb06fc199468b8eb21a2a771c4f11dc31b7c3a686fc8d071a0c199860d0d4d3b7e3ab87590cfd3b761618ebd8bea3af434145e58b7e1792370c73d0dc1190607c83468c23184432046e98eb21ba276dc6511db31cf43414ed78512091a76ac5e11da713c422dc73b0e7a1bfa228c451017e116a768c017005a0df2767c06501e601d2766c4cd03a2073c0d2833e9d970424092449986ae1262764c10502493b1e7638c1d07463052763c3b918420e9c6094ec5817602fc2724ec3817e033c0e743b987720e8460c4ec18d7618e638f86388a6f0e54297c52f0a6e16f275fc0c5019600c275ec73d0e9d07960f181e50b793aee2ea85ea9d7310cc0694eb78b6216dc24a45f18ba617c227ac4dd09e93ad607881a3039d3ace07881d580ca01d20e8c1d501760742758c4fd1d5f109422c4ead80ca0f5403c4eab81ee0cf41554ea9850e162a24cc08f08520fba249c4990b66124a27dc1a709f6073a204c08f06a21022753c42300d60f141a783949d4b019421183cd072901de03280f507a601da204c40908420fba751c5f506621d2c3a686a49d43172c25685e49d3f0fa42bc84b50bea1ba474ec7590e913a6e14682489d3315e41f485749d2f0fa425d4e958bc617e4749c7371d231d643ab4e8f822a0592746c5bf0aca12a42f344678b7e172c2f2446588ca119c0184e8b83ce0a2410d4e89840608c22f0c5bf0bc13a1e21e8441165d) (q (ReplayFast.packedGroup 6 0x326c650507b81164234166908b20f542365be81471a09422e0ad8caa9937326c1828c9298b7009400a8125018202dc26281cf01860304195831b18b5422625081bb1991421e23b908585863ed634486e69adf0224012801501163ed40c54d6d811202340458c551ada094c6b75083802a009c0ff5081855609aa296c52d0b792d4e399860f0b250c36046808b061a2d4c7cc507f8e261a6283ec7270e6541ee18d880ca0f309b483bc0c3016e0aaa83acfe50ae541962bb857d10d1358e3e684c50f9d31ae2bb857f0fa9316e044808b18b64194660817318d5316e62d8d62995f1a2465750738af6205a838c2b11db941be26e84b6a0db0094060813aa0d7030c05b82a8a0d3183c3994ff79fee181a833d00f08e932be3a185e298b732bc0ba8c5aa0cb05bc0b88c3c98e305cc63850638512079c10a50618af608e43a48693060d417e0f681ef0b79417604282750c61416e0ef8214a0b303ec22b4faf869e3eba82bc3f109920fda82ac087083a18a2829c5cd0bf1414607b81a501a5413e07b81a701a51d5e3ab8736a09b117c25b503b80ce40ea825c3fd07f630fa824c5bf1e6e119a823c29b1d4541162ca90438c1e1cfa820d041027e05346ac50419a3e051c653503f988e051c616503d8baa0be42f7503b80d6124a7bdc0f901d6311216bc417074a3dec1c442d185a2169c16b503987fa026281bc055025540d60ca810302b940ce381874ea063023414580d2a05f0164018502d83b209547a6502b81a202fc10a801900f1405e2149016864306ac1458320855b1bc43b086ef0e2615c42d185f6854f0ab405e82a6a0533b643535027830e0d02812c18904d9408e142832aa04310cc754501f8aae1652097ce910bed04a60978017025140762b68ebaa0371c4c2ba50198b821cca80bc35707294056807847aa027170c39950118e66183c2cd500f8dca1d3a806c4dd09e50c2e189830aa01715f430350098bba126a803c373200b11842415003855e400618a82d486a716dc28d851900b20d4c1be4fff86ee147a34bc6971db23cc27fec7090d953fee1b985189ff3142c01846ed88be1bb47fbc6e108ed3fd62e385e49fe70a2c1934ff18e7611dc2d285e49fdf06fc27b4fed887e15f42024fc18a163f027f5c087010a15d62bb85749fd33d041994261853609827f3c12302f93f9638987329fc71d24158869306193f86158830c9fbf07841234fdd9e6e17927edc083010206f40bd4fd988be12ea7ebc0610d7a1ae4784862d0012081a7eac01703fd16be294870f0b5d3f4e02980a89fa3188435b4fcf870a3dee7bd8072884b069c07c84248e8b017c3a28ec102693f3601c80df045e0edc0394fcb808e02a27e4c10d1df93a3e0d4810d02c512fe25f8e8e9f8f02fc05e85889f8b03cc756c04d1d593f0e0d4813a9f8314240184107820e06847dfc18102c53ef606e803f0802026a7ddc0d108a93ee60d1833b03a5150605d82a88a7714ec2a085bc86b30d6c1ac85bc9e271afc1c14e2f810a09f478946c98d9238ba7dbc42307293ed626a812a9ee303dc7b84fb381f60aaa7d8c33b1b293ebe1e383949f5b00ac0924f7183463dc27d5c1b1027518be033862e9f530c140cb815c9d7306cc75c4fa789de111a7d2c4331ed53ae61498eb89f470ac41834fa1880202627cfc3d500f53e7616086810d4a0cc27cdc5130b793e6634987489f2f0d3c1be4f958c5218cc30b86bf00e600141c14f93840e3e0633486bf070d3dae149858a85e7065408182f28e63012c0ea46758e6219d27b2c6d5088d3c861e385369e0717d4356833286ab0d541a985bc9d9b0a4c1944ec78c2a17da3acc04903a91d563a787538e0613c23a8c56d00f518e6332863902691d360828f608e63198c7bb46378bba0bb2179c63702690bae17585b505e51a7608181348cef19dc34e831e8c4b0204312460b8102182a32fc0610e61036606c865e8a6f01ac29b45ff80c617fa11fc085047d1d2e0708f6a8e8f09fc7b24745883a3c8239ec5511d8d1ca626a8ecc8e3f01ac7c0471981023c0a386c05503fd0ee61dd83b880e70174039415d81060572102c0610409026e040809a84830214120415f8106057a0b0c08302c10e1e0318386870b018c1c240978102025a1c1c06307050e2e031838a8713018c1c4420b80c2082a103c061040d08260308208826b017c09a43ed810e0fb204cc08101310276040809c858b170c16242c38b860b0a163c5c3058d11ee2e0847a88f3170423c44778b8211da160c5c30581090e04282428bc716fc2f145e78b7e179a23ac5c108e901d603380748e0b1cf4386468d8e7a1a32336c73d0cd918fe39e863e8d9b1d343a546af8e9a1b32327c74d0c9d18a63a286288d5b1abc356469b8d5e1a6a344c6af0d1119c635786708caf1abc32b47038e0a1c0a378c7050de11b9638286e48da71c1436946c58e0a1b1232ac7050ca91c4e39487188e1f1ca438746d18e521b42361c7290d851c263ac87128df31d6438446a18d421be236dc6a10db5196638f86588c031d1c30046b18e8e1ac232dc7470cb517d63aa85f48e9f1d4c2fa474b8e9617d2399c7510be9181e3a785f48b5f1ccc2d740118c0e0042302c6050021180630080109eef01847bb4f2d8b863cb27c8c5d50bdd3b5e0468ed69d9701547654eb181f23ac21f7c08f07dd) (ReplayFast.packedGroup 6 0x1e7a100c2d50aa2080412b85ed061a0fae44a85570f75095e1008257061b15842a987b484af080412b85d50f75095e2a885571d762252100c13305aa031406180c10402174c195830d04ae206a186c0c5018615843d082578636162471942318a0e0e3c2a542018266049c044808d040216fc2b087b704de1e7c2bb81f31b4d080616a85510bda04cc0938089011a206c15b889904de20042bb81f30b86095a099c2d5026615443d185570ac220bc2f8883882670c340f98805024e093c16a906d018602dc0478089004a0054046802704261e8c0ea86c9057a1f8c157883304da0a541188201040620bc28381331732352c0388569104104ce3f187670112009400a81330bb216f42308469105204ac415812118760fa41f58b7b01ae00d430542319a6e08c45e7813f0cd61a0416246c99a8e37b45fb86c90e6a050c7d8430d824e0976044808d04dd095e3038ed90581049e0938257107220142e5908b0b7e1f147098f3684af049c40282d5061a17542f68567105e1f1406280c3016e1e8c15482990406161c6f24127824e0b54047808d0ee61f6412b84c7110a134c436825d1131095e09387730fb2095c43d879311311ebe2b485188f27170415b878d863641823b9c2d51f2116be10185ae8ee310f42c9476d88822d4a186c0c304b3009c1094257824e0b547c8881a824f0b543b682570ee2049c3b9881318b641cc2df87490e12056c839881704720c342d58572824f41b416a876d04ae1dc4093878d04b215fc26387f30b7e17d43448dc11e6109662df80c301120234013808b02b60adc6b98c591a4a09642fa869b06120b341098d708f1b13343c641278eda095c16a877119361e4c11c857b056e02240128015011a0c3463d8173024e33d23c9c8770b9616fc63586cd0e72129c2f247859d2217e23b8c4d1011e023426b84cb10ca21fc446825d84720fa470c42578eda1f043e182570b7e135475087390d9a15ec3c942578f86095c2738771093e09723b8c7fb0af621da12ec5bf08ce1ce4366858109ae1eba12bc2d50f86172c2df8089011a1e1424f87710bca1ce434086cd1e5a097412b8c7a8f9f16043d747c399261dca3e0c2d50f821f0c40584c7101a056c0b684e7018202dc0458d628f871db42df857f0fd91f063b685bf093e1f042e585e50e7215fc36647c1a0e6047c416476d8f861db43e047cd997e32b40b88c3a8edb0b5426387cd09aa13343b6815b0eda030405b808b0f9e358e0e781bb1ac11f2e39c86811e611f063e082b70b7e1f2c253812105861a1c34486e50e8611dc750845f1ac54246161908f8d121d0c2f247d58af21f52846c089011a09b2845c8690f454096157811d05853fc615782c29c2715ec4194c7d83ea0abc63e82c0992716fc83987dd192641c26e0c779098e04743f94db7997205c46194dad8b96172440a4da79d7a3cb26b6c7390d023cb264dc76b0ee2172c0fa8f2d18fb1a243a1886885ab0b5417e4bc38b9621be2df886e90e71cec434486f9e6e21a62b085e2905b16fc24f874f0c0e1b947f847fb8b7e202c43987ed9e6e3a823d7c57b10d10b5683680c3016e023c0448015011a009c0ea821305aa35bc19e83390392326c3d787e30f3e21bc0ff87c1105a1fec11c84d709961fb43f983e918fa096c709482d811a20b2437c33d011a40923d7cd6f0672072419e84d50f5d21861f48570905b35b441683051b5a2f0c1118dc0905b36dc69882cd1b4d1ebe6b781b50112009400a808d004e04ac26b84cb04da07fc41687af10de1f3409081f5192e333c1668cd4905b0abc4308829105a41ee09082c31f6a3c82430c2af016e00540ea907b0d0e218430886e50f6621cc3e7812108be07d484a8477028e325a83dcf31058204843d681f50f9521862e1868920f6048443087cb0b0217d2844c3e9096941ee05b801503aa1a1c3728611212a3c843d687cb03ea423464b4f218942330622f8476993720143ee88130562324c16186870dca135440584a1099611dc22f880c9927048426a880a85ab009c01282bd20da0b540128015024a031401487f188c2175480284971e4217aa16ac025002a049405b81d520da0224046808b0ef20b5440287730fba202c15882c30d0e195437287f11926424422f880d098a42244094c938ee6030405b81b5039e05e40ad8c5b898a20323f8cc9b19260ce465047798ef2047c08e87f08ef31dc4090878485ab0b540128015024a030c013821320da030405b88290f0a1de40e784c520f51de63d680b7002a0754044808b192633040a28143170d0b560128015024a030c0138213016e075483680c1011a022c62d87790ee21dac15b82c30cfe1a1c34586e52116330416a8b7516da0b341958b7c85ab0adc0a1814f19360b542d28476998332ec5b88c95059a088c66083371979422e15b877105861a1c3088025002a049405b81d5011a022c0da8339212a42348454c5b804a005409280c3004e084c05b81d520da316c3f187a3055e0b0c34386110dca423c84981b5067a0ce484a908d1932088c64e508da11a051c1668ceca12b05445be82cd16e9424e044808b19261314415845f212311dc0a2814716e1423e06080b7105a073c8444c5b804a00540928c5b20f5324e6498c2d02e2325283dc0c3004e084c05b801503aa41b406180c1011a022c195907b2117))) (q (ReplayFast.packedGroup 6 0x180604281db0c012e7e0358065182a0194035806702822e7a635c871095221e230fc0230026133463540438086187a744c06b00d217642a54e65874641ca04dc25b0135397628385189c671a2416340d981b2335e26d903a96df178c77682c289c30e9468b412f87520e941d58e7e81b30e5c06c812f16de13841d2839f0752335c73284f91cc1353e0ed865e89c303640978b6f00d6019c2708e330776051c6a74e3380d60e5c73583b119ae396a6c8c27b1e39138609780d916de13e41cb806b1ce60ed41dd8e5d09c239b25b7c12f01b20e5c035806516de364460a8c13075a335c6044d9180ca0e5c6c88c1d0732335c6064d9180ca0e5c1d0839b19ae302a3abc7571e69335e0118013090231ae267837c96df04bc27c903a901f352c18045598aee3af2270c0230026102c240837c8767423c798412f876604bc62d888f1f9e221c2ac880e87670ecc0978c5b111e0e5c06580b900ca21c42518b6f09c230341cc906089c304bc62d888f10e2128c0328b6f072e01ac1af87c50e7a13842f34b6f825e316c447887109460ecc1cb80cb01720e941d58c6b1d12032c05c80690a2e11647048b6f1ba531ae1cf83a5072e032c05c84591cc10ece0978c5b111e0e5c06580b900d6019463583b310e2128c60a8e5b07623ec21d9cc6b00d6019466b8c1518120ecc4074cd798d60e5c06580b900d6335c72d83b11cd6134c2294cd7877e203a635c12f18d6335c1bb843718b6223c035806510e2128c7198d9099af04bc06580b9072e116466b4cbf8b4e0b0a407c12f18b6223c65f87f50bba3cd440787390d023fc266bc06b00d201947018cd7182531ae1cb80cb0172008c009845306fa364465f85dd0bb231aa719cc1519af328c28b8b6f19ad364603580691c0a36447014cd79ba20eec6e74ca399460eec1de8e74994739ac1df8e6e89c31ce436f847a81b30364032806b1702019c65181471a21036606c83ab0752347406c812f072e13843e2839f074a342c719851719ad38ce0348ceb16df087c3d844e181b20ea41d28d1b1a2e019c27e8ca50286332206cc06516f62e242708c5b0baa2e1c2f583a107363d5c5c280d916fd13860328b89025e01945bd908b07420e9c1cd8b8517162dfc7ab80d9095e223a06cc065072e016c011801309c2133484384090a2e0df45b88b8316e60fe42068e33010e106c5af80d916dd422e0328b869eaf01940348b75019202e413f827716fa3d5c5bc508789fa2e1c1d08b84825f139c0975073873a302a830c45918393e7637f863f02a904be0978397019602e422c8f9c9fa3141c28d40d9807a03625ecc5b70b62125a43fc87f17b13e762208c5b019603240328c1d1fa2162c6114f6f8ade359e283851e825f3dbc2a88441025e0ea46b3812f07520e7c7b78441072e316c06580b900d211647048e610a2e374c10f87b8825f316c7ce84a9093a21e465f87fd0b8a177440c8ff1025e19fa7cec441072e3e727e8c4a9093a21e47e7c5d9197d3e7606580b900d63ec27b7c441072e032c05c806b1ede3e741df8fb188b239aa7cec397019602e403584591cdd3dbe1d483ab08820e5c06580b91d13116473f454d8d020b1a2a4c54d0b6215226b3ced30bcd31be1cf8e3898bf317c6b3817318dd317e0ba816f18bd38d62e385f69c67031c00f816a974f1ce434082c08f971f2c2f34b6196c22dc45af8b6382e22dba5b0cb6116c605cc5d34b6182ea05bc5b04bf59c322fd2341c6831e61387600780031f9d38661d283b11c6902667e880989c27175c17b85ec9bcb048423d4ddf855e3e726e0c6a51b5f0a7c19a4dad9b5e08a46ef4d9180d601a403283a107762f4a6c2c29f1075360e10e821f17d9324e65f8c9298f7032c063806b00ce31ea6b9c223029a334a6b1cb9702822de26a5c5d5197d351e034806700ca2f5c69c81431b053496034806700ca34945c9814d193134960348065028e05045ba4cbf80d6019c64dc461092d324e64984a509422152649c8710956214a63dc49708d21392635c80f110e080c3d84c5ba076032c063806b00ce13942ea8469092d2fde5fd8145173118e631c820a97df007c009812a8ea704bc37d45fb8bf61d4c3b04895862a3b9c446c3310d5a1d8a43fc21d17dd21ee42a81bf107521b626b81ce90cb135426b837c905f2ebc1128bb0905b032405c82aa9053089c1178d7e90433ed479848178446087c6df48138f4a201c1018858901b141c2a547c5819602e422c45ff8bfe081a30fc0dd033205cc2598fa10c3e1f12405c34907360e0a402c12b0f6b13540924047808e1ed23fdc01b004600a4017846509051fe675f83948fe710c41ca47ed9b22088c6c247e3851e3dba3eec0bf1c391f16080817302bd1f0e25981608d3b065434e47c184f6082a3dac0e900f11ebe3d7876f02421e023d7c11f023a1fba3d0c069042a009c069479388c21dce2ee85bc8e2b012403d44b58b4a169c84342ad8aee137415685a90b4a1c542b842ad89ba15dc15684b48ecf141c3d747358b020254364c7330da2101a335c5dd092112d626e84b4861b14142b8425786d60dd401842018b86369a099c2d5026617bc2ea81338402030c099812705aa0314044808d0b0e09b4137829503e6030c013821304ae225440d87bb040637da12bcdad0bc61ce439f86810cde3cb43ee87f91d12) (q (ReplayFast.packedGroup 6 0x1c0c395516584ae14628b1c29b0b2945862ea915f8ace17aa8aec2af22b7048476e515988d216f28abc42b07e145562b08942a26b141c89a4f2182423c828a9c5850522084a8a8c38f07c1453e1578edca29b129c881514b8a0e147289ac38f0b093b4e0df83348da311d436886e293d33b4c2f249b5936a16042bc89e8936b2c7c2bd89dc935f26bc89a89b4a2930064017837c9fbb17d434482c10b4e3f72837c45f20dd27be4f785790af627824f7cb2d0b0227ba8a3c5531341451625084a516251f162e787c4a2870abc2e582d2a28310fc2208a22a27f16fc3665067887e419a89ec5050ae544ee21f8592a273157c2b0893ca26f16fc82e51358b0228e2899c50b03e13b762e18edca2630fa415650678956419a897d12f0af215ec4f2512f93e6160459a49e38aee278a896c1c7068544ae44685f8a253142c28387f8a24f411479a51258aa6164a891c1e503fd44862b885a30bf1447e0fa90f6a1cf172c873511d8d9a1a9419a50fd893e43f288dc35107e9278e2be857f13c542ee23090ba8a9b15342f35119837605e288bc5db0a1e16f288ac07102a944462db85b32221428e2df90a2a22716fc7ee5111841e153a887c45b0bc9443608c8ff0a147439c30385a72145442e7488ee69eaf176c7ab50ada15a091a884c5c30d99183630685e2a15b142c85651058d124412883c2130a9544162d382c0a2070484862510181d6029a842d08508f543fe37c87369ff3148428d83791ff143f62e390e6a1f722348695067837e397a5d3c5c120cd119e5d38466a1f317641c78490a1ef0abc1604e339c6617d2186c7330e260c324d7c57b0af226ba87ac49f21e7048c86250f180a202a2877c29504d1431625a90c4a1db1d3c75e82c30dca43ae2d68478a1d332dc66681711899439e2e18fdc88530d5c21483f0a1cb0f6402683e0974f0abc5d350e38a0e43862ec85bca1bf15342f250dd819e0ca242dc02310b520ee011883aa1530c5485450db9ede1482439c02d003604aa38bc8730e2d0b1615782c4a1b3048416150d788d600c27a9cf530bc943563848720a1a7173c18a85f886bb0d741fb50bf8a0a172433390bea0e3170c83850d19e623bb67768f3483df07bc0f0851aa19f154c2fb90a5a14a1d72866c5b70b621242865c55f0bc143261b88766a18f06a40868164a18b1794861c739212b1a0436f909488ef16b423b50c181f2116285fc7390bc532fe36686070e723b6465f85e2a173159c28390b89cbb159c72e50bda01e11e22fbc5cd0bed42ee2ea8490a173174c2a2454d8a9a1ce285bc123216d0ee623685bc825f04bc1dc500988da04dc8044117826e11b408b50b3a1662d3a85bc1bd1fe242d68148334a16713745a650b18042032412650af854a09c2856c1e10a3d42ae0648030a1533fa423350a783fa147a852c73b1e69428e76c82c2a14316fc2e08a44a13f1b3484ec7391e691f9e01187e6a137127424f8b16a13315d42bb8fe4a12f0a7c808477d80461df2429c02310a5346e6648d1709da346a84ac4770b5a0b0a849c5c71fb9417679b85e69c5f065c717462580c2189282bc42d20ad182620f86088a4f1734293482981e201f23f6c8290fd90b5e07082d68e8b06743a24ca3886e328a7dcc0f71f71026e01e809a8c0301843004e65875639923e1c1990f853e8606e8fa0a0a30a14828423f84fa08fa192c5bf064907a60f4905c9b8710546e1508f899a316a755c2871d551f8e0d787e2a11715dc1865087862a3b9a766c1b31d993f0e0868fc28e3f03cc38f471981ae1c62750c5bf1d411f562c087d4897f06b425f4fe1810602147f044638106021c22e8463097621f2839c1df042541861418218a0bb0b6410b503383be085a7e7c59b2086179a7e5c5bb05e13e261a48386854309441504e1d885a3e222ffce1d0bfd35ae0d984e48f83076c3e04c7180aa04b2630cc6118e235aa7d8c0fb01ee1402651c3a5076d26062ed85070a891cf62a98561130104be097873c877304bc61083b9184d04be0978ca281d303a47e54f578b7a0d5476bc50f00613a4e2e38e930bed370e1a583fb07d936b629987f29aab079c76b4d2d9b5a088c6e14cd7808a0ebc1b24ba1821a3a725cfc01b100916162ec85448b07160c06885848f8b17e43ae868d0e0a0b4c2d5852886c70eb4200803f01ba105c1a4880b0d6e1ae435886d906c61284223461f8106040c0ca8f108c13020c03181990c12202a06cc349082e3ef431186b90705008e033839701b22e7c30f802307520e946a987c500ce187c5cf80d900460ea41d28d5319ae355427e8b9d829234b2011c06700ca2e8c1d0839b17422e74011903b00ce01945d184fd171f052c5c7465d8cba188a065c0cb0192162278ec45f08e9397e81984f69aa33d3433c905c98c305d40b78c608c3f187c09f80d898b7019c03584930196031c6354023872e032c063806b00ce008c009849318b60df4635c4c709c9187e06c81410c3d316e2698c5b18d61274251888e90cb0cd427b87030d55187e0328b9f01b20e5c09e8bb50c3e30341cc8d511839187e03280d9027a2ed41cb80c70172008c009861f10ca073a30fc3970c3d354672f87c4973f03645cf813f00d6019c0a68d509cbf13f481d43bd83921eba1dbc3bd07620edc73743bd9cb20ef472f4dc3843e370a5cfcb9f01b1) (ReplayFast.packedGroup 6 0x5c46644cb1996205c46614cb3998a05c46595225995605c465d4c5998d205bc62c4d6182e63582065c0cb0b35488e2bf90108cbb00f412d865d0135096612c80d2a443088c69c4bf7a4422fda5cbcb97029e050c6a14b97972e05145f65221829e050c6a442e3843208541718ef4a43f00ac125521d83ce14d410a521b8962059290cc0570249479e05d80cf08a935466a891e716f123ce48f81bf11e523f647f84dd11f9485e46e88ab0406247a799c5071e650a260f3828904254856839804b017a0752909cfd7070a002e005800f0cbd48462308494911b414c14f888ca41f0a1c3978ea89f4f0e847d3515786a2455a906c2910431482e49691d50ac227928eac5511d75152e28683910a9510ae21583ee93d727ac25089f0a35312b425389e68f1317e418787888cef11b424b43038b7e427a0eec30303ba19dc7a6498da3aa0d0c14a91268c87016464146338aee15f44c64425884a108c24843ed8342058a04ec34d0836018c04381950c6618ac32186730c420fb47a6815b013918161a580450c09449677a8216a21f0234044826b0f35335e1fd8cd6a21b107c4054e63882e202a718c41b069a0e0a09ac19d026935460a481431939316e36f86c0912737c41668e30911f037c03948898d660d92443c1231fe121e6886848290e30ac41844855895a424240cc2b705a51ec61cf8e6288b7316c2ea85c500b6019c032801f002640ec26d845b0ffa1fbc24f812b194a06d424f910e88b7016c3d8903b09b617140338065003e004c256812b0bca116c65247b18bb217742ea889310f2048440c88371e620c6c33f8e9120a5032e82185e280b71ec4065805a8feb141c035806923511e2614a833e80b7016c4478023203a215202dd20b110e172443487371d221cfc307870f0e723c1c34085610bee414c0cf920d00b61fd47988121023a21c426a878880b7016c44485c90aee422c2828573224a449c20e852903b63542906c561053215fc8934d5181ce3542905c06900d61524011856910a948261b98766a40f0a34902d05f049935ce2a191c28137036c04d4367843e35ca020c041074e0d242398366a16b42d479850158b824052901c2a50546034a900ced1235d47fe0918f30a3fb015c1be4edb9db63cc27f4cfe90bc547ee1589091823a4242827c287209d40a681483329a0315dc2be8b3497f734045fd813f1a9147e6138826f054609328fbc4dd1dcd42be04f90aea3eb013403d51f3862644aa8f8c137092e353424a51ef826e0bc28f6d1c5238d0bce1798646a3d714241b78518a3d3148428d850906f9281e1898a06a157030c85551e7829204f45cb4857895a12bc42b51e58b7216c417751e38bb6152a8f0c50b03f6146a0f7c1ef049945c62ee9170a3bf3754613821f1c1947762568b1a84bf08e412f51db927a12a44a251d38562476270ac2371f450ee62ec83b89b77069419381d29907023c8e94c7f98ea385464182551b8d31d663a825104b631fa63acc7504a636ea4dbc315062626da8ecc3130611475e8e2877285030a04124477388d21dca8eac30f06493e8601f8fa083c716e40f1917c9fab00ac7ea51d386a200c28e8c3ef0856124a553caa71552128c55d4aa7893e2a9a652cb9d19922e1c0a18ca49747264c1018b3c973b42845ce8ba2a14304f409f8bb4a0070a2c1264f638b864282325c27d0c9531ee63d903a8c970c143254d4d885e0e52682c5cf20050cce189833297c7353468249618bb647142de494f92c23d8c4a7481797c62f0440b8daa954f12a455351cf83ea3cb28e6cae706262afa8e5c1b309250c9e05e80bb064d472616d8496a38f17741dc51c585724712175c06901920baa8dfc0cf072942fe2df90be97c746fc5f151c5857600c24b0c315063625828e1c2910429470625384ad160545ee70d8e57060a35d28a2d14522f62d028dfc229043a2f3a8dec425092546ee12b91b98bba11b415d85bca36f19ac8d8c5dd0b760bb27f1c5c31fc535368d88d4ca36b0c4c18351b3853e25128d8c13f18092f8e6ee881717c546be02b812aa35b2a7418d8a648ebb1a343ae51ab8212042c2de51a98ace174c2a54d6d9ada3cd28d3c5bd021e125a8d2c31320a5468e21e919ea33710ec8cd42eb80ce031c19382eaa34315f42fa519f8afa40428cec57d10dd2bde220843f15ed466e1b0849d1cc141f614f907ca14b429471a5199894e12bc58351978bb2151a872c4971f5612421f0c3e121ca07528cac5db0a8d464e18a8330a32341142f3516d85f217b236bd16d0e911b1e36386d688b706d422d464b8202192a4efc4d313bd3b5e2ec85bd0a1a3b5a25bc5ad096d442e1c783d88dbb137488586dca09b1ba48264d5184ea354223ccfb508f11e163c28720a1f70c5487d50d9855e43622b5c56b1d75463e21f8e5e88ef128409086071dba1b8423b5087827e350a3a9c75309e53b7e8438edf21ed463625584f0a23b06fc88e4f799ef2166a8bcd179066140a681482c2a3171a0431e51898a0a461e2e882030a51100e1f48402a30b125424b842f09c9460e21e8402a303013c095517f855e41ea8bec51900b207fa8bdc4ab161145e630786a8a2ef129451447178b921c5c84550938b7e424a8bac2990b2945ce1af8f6ea2e311ac2de516f853641f28b6c6e9096d45ae00c802b025545a62e985eaa2cf)))) (q (q (ReplayFast.packedGroup 6 0xe525d0c015011e02dc00e8c43189601e41eb8c45079e024c6204b9580ca03cc0694b778752311a0b1c163185d187e1aa902e8323164462540938c3e03940318415010e01945bb8c391262024c31681910326063c61e8c49185e022c6268fc71d712dde7e2904b01ca10546238fa701261b62498c27304ea09dc61b8c35243a313230fc399187e01341cb807a890b079c0ef826e8643077c6198321003201e41e781eb09090c860f581e703e602fc07880f501e630e41358321079e12161e4851c8643079c61b8251188e311461884ef005e0e5424285390a02312c115893083ef2dac61a827701e2018c7568c47187e0d2461d8f831d6601f4619803307ae075c10e8c45082e039c731861f0d6e1af461786730cb63c2410282c9059a30f40fb8339064230da5b5cc4d052214d410a80191d652da61eb807c96cf0cf461d4b658b2230e25b1c0e100e50f662a880f106fe10dc5b183d900f92d8e0268eb293d70e8462349c585c230ea4dcc0851a9d26de616848d189126c65d08c3a898313040b54871987621c46188efd021a30bc0cc8197189230f419c8ecd189921c60c78fc3185d1a5e1108ecf186507de0ec825103ee3d3434b88708a631a747ad90348a5b14c429649758ad23dba466c3c71b5922de45b8c0d074a398245bc399073e3072459d145114312bc8e047cd98b21f32245c9b713720c6c4e24485890a122c77a487f9b322ecc0a38d2890ef051c0a6814f192921b65bb81411729217642e825504a2314a42ecc4f04a634ca427d1a913d5212609c88338bba1252417c82f116e0484459482f823a047c4d8482ba096342a40dc81b1a260ffc622481b88020fec621481580360e523f6c7ed1b9a37d410f8bfc8fdb1fb4113822117811fb66d5822d179d1f56489812111991f3e3f6882f176d1ede3db81bf037622823dbc975037222aa11ec87f0f9e08f43db887f0f9e08f45df47cf90fe08ac116822117991ede1128bba8f670e941cc8c0e8f5303cc03e47a7824643ac76e47a386263a8a3cfc46121c10f161e285188f1f15dc3b5c1231db9007600e876b0f3d05c663081708eff129c862476b8ed600743d4877f002a009409580890116062c3bc90a3218a15dc43b477f803a157c2a987a90f461e9c08e877f24121e3a3d3c7a721451eb608e90a28f5300742b087a9094e1eb23d4c01d004a00543d18125099a401c42b47a789a641923d1cd6f0ed71dac00e85610abe1e9c06080b7102a112c436476b8f46030405b876b0f3713440e6476b8f4607243b584cd0ef11dae00a80250f46072409280b70112023401381d50ed60cf484681ff0f6e33cc6688c3716ee08bc12d879a8ed702dc00a81d5004a1e8c0e4812510362dec3d4833b211a33dc117876a8f53023c67e808d19ea022c6568cfb060a20ac41283e910651e8e3d487b30112023413781f3003a158483287a28f6700743cfc5610f3d1ea63e7801d0f5215843d947a9895a424a3d1c5bf1b4e1e8a3b5c015004a0494044879f0ed61ea43cd811d012a30ea3e7c7cf0faa482a40dc0c1016e132c26281ce8f6f00742b087b6902b023c044837108210fae12a825319a500762a88ebb07d600741c7885d0ac61eea3b4c57f208d15261589028876f15441d583b6803b475400e43119b6e32a212ccc631aba05cc65c423d844e08bc1168da8803b20e43dd8899003a08b42bb82011001024e35c8e30803b024c00e855107d608ee2eb85ea826705cc6324093803a15444c080c50186162200ec551003a04cc83b809282bf2d8c5b8412798be32ca049c09301860304195409d96ce02745b2825116d102761298255177d024e047808900fe0234045812717ba09643b4881b1132213c83688390a920c445d48bdf16d6300c5f28b9b047608e411e80db08360d340ca8103013a3e1478883e90c92024c0af425997ba049c2a88815177a09644244bbd8186009c28385d3220d20565ee8bbd102a096606180c50b1a096460d4815818603142c68815062a301a5dec0c50186162485c4549811a022c5f09237175509662928bbc824f0224046826d024d007605b801d0182031406182590b1215225eec0b7002a07525dec0c3018a162c061802704362f6a3dbc7b7221e08e43d14b6796ce2ef412d8bdca46f0c14600523588d2130a15ec02f005a0af2858c5790d993dd68588f74a14f0dec853523384de03b405452318aee444a08dc2b502360b0a917cecf068d3db67b68546995f172c65790f6a45b184c388440d881a3f4a04cc0dd1c620ff404c4fe98b963fa2915c4ad1679245e48b812111a148a60908a56a44f176c17a51ed8b9e0c6c76a46f98df219fa827c23721dd373e5e383a91b9d02be02780ae9cf703c40e74e69887a166a6f1d1ed006136d6219904e9797136c85d48198406206243fcdb510fe2f2a6dacdb50446087c6e44db59b6a08a46f142b385660b0a710c29f125d059626284d102c9358602b8ec890d3172c4344c599c42358462c4e2182ea316262bc17502de315a703c0d700e536fe146824c8c2b15dc6df87130ae244842cf86149b7f1d7c399859d0bf135966b28dcd1c4208746fa4d659aca08ac1108ddc9acb36fc1128daa998b17043664c6d9cf6381c2928e6898bb31740b9816f18d9317662e81751ac932ce6598c409987489461a4cb5803601e20b8cc47196a) (q (ReplayFast.packedGroup 6 0xa1c149810d051a30bc61e8c37060a005c05e8c39052230d4174892905ce076c09a82070a4a312c0ea8b5f01a200b433986b104860fdc28b8c43187e0d341f4839f00720d92174c22303aa2d7a173c1b7189a0a4461a8061021a30bc1498c3d051a30dc18282871872037c10d80d1010604d407f802d0cc2198c322865f0c59086e0db80bd021a30bc00f80250332065c6248c3d1d7231320fcc4b107ed06de00381b7187a04dc19541b7821a30bc07f802b189a0ba432481b7086610b46248c430f860c1410d41b785d2192462682e7021a30bc0fc8c350222043c012802b036e148c29d852d1882312c1c4821b032e04d407f802d060a26e432fc161083612c41fb8c428713001c112822718722e545af42e9989a0b9c0868c2f032e07e461a8061010604d400f8025000e3e1420980d305d231241c48417091a31021c4cc4d021a30bc0cb8083026a07e461a806105ce3e14012801f000e104c06982e9189219940158c451efe03d461c8b5f0446162c2918d9104350ba620c8bbe85cf007c012800701aa038406984271889086e1268c3683f327140158212826b313432f827301fe00ac0fc8427086210cc2168c4518823124621869704360b244f582e7185a04d47608e3085cf00ac32f82730d2e086c08882e905ce30f490383888d2f07e4291842d188610cc62484311882197c13980ff0056001c1268c3704fa30f419587e305921d1461641f98cbe09cc00f80250056001c069824d186e09f461e821503f22eea32fcc3504f630dc139863980560932314cc47207e053c61d8eff1861137e1cb84e90832038436d86a1088e0fe424c84b109be06740cc819f185a30bc4d88c3c87a70ae48889116871309f461b4321829e30c2131c223111d08262188007050e2e5400a801d0e3e312a0f0c3d701f601f20d2c2871e5102ce07a807c800f202c5af8007072e0822003cc47016631140038419189206c461681a7001b05146184007801a30c40038c3d035e038e1908c2c800f02cc62280e101c6001c61681b1034a3122003cb6b186a02cc62280e104fe001a0c6c639186500365b5800d0cbd038607080e51799038e29180e3188202cc622880b16be002461883d3079e0f246258c3f188e13bc6268389031a038c620835720ad06360598c4516d630d4030818d019a310c40d834b088e1b6436a86b30c52335c13d8277186630dc61c81e104c6091a1e9c0e31882033c05d8cb507290e260428087186e387462141a9807230fa071cb6b186a038c61681af187a09fc0c681a9185e020c0598c45034630c4072806107a62d7c1d284170c5a1ae406780cd07110f4e10480b3188a105c0718c2d035230bc041818d16d630d403081a3186203940d78c3d04fe18b435c80cf019a0e5c1c4c3890a4606de2c58c4c834b06dc62640e3988e02cc622841716d630d40a28c31001a06840d28b5f185e30f4070874681672dac61a880b16be2f7462580b318721a5c4058b5f001230c462380e3028a30b2071c0b31872202c5af80e317ba312c5b58c35017606bc7678c3d1866075413f81d700362f8410340e38cd21afc5ef8bdd1896202c5af8b6b186a0e5c1e683d3188230fc2928f8881672f74625880b16be00246188b6b186a0634112827701c62f7c1cb83cd07a6310461f85250692484c7c080b297c3148c2928ea518812f7e405820916bd2f764058b5f07ae082605d807c816702cc5b58c350a4a107c1048c49036206cc61682cd1879037e07180df179b30c40048b5e925330dc6198c3904d609444944b6b96d630b405d80cd10162d7c0ea8019138a084a5b5c3d90cbf202c5af4609855230e2110c1af239506de62380bb019a202c5af8009186207540a28019185a30ec0db8c3505c2084a0dbcc4710162d7c0048c31028a30b40d48c2f0106062c05d81d5009630cc026818d04fe075c3048c4b04422dac32f81b7229622b25b5c80b16be02ec62380091862051461681a9185e09fc3048c4b00fa033c291852518820f3462285911d5230e2304c14f16be3ab461f807d079e0f5c6208c4501ca1822405cc47207e053c0d18c308c73145c61f43d9801230c4190c145188d00261908c41001a0024625801d00ca0f646228c3b1d66006400b86f50c72202c8e18c4c901708448de46399d6600640048c4b064231041ec8c4500ee3e0c006914b042d0e9e1e68cb51d490c86626800d064235ca105c6690d7e3e22006c00d1899017e1e68c44801b30d40048c4b01e2003461c805f188201f41e681f78b22311202fc0091896089462383d9188a01dc61f8349074e149413b8f831866075c7c9400d850e03c45b382aa8013017c6208c4d0012311c006841f082e312462283d71d6100360788ead187e2dac61a8c4d1262202c0fb86bd185a3c2474a82c91f060034619405f879e20a2006c1d7040a0874004cc3b1d5630e2003c19b00be0b34003862d0c06198c006820a800f001c00486388cb740fc5af43ab985a0b9c61e41f98a6a312c05f80bb017a02dc0fc8b5f01ea2e54116cb65188907e60ec8543188214d462580d5006e0eac11680730c322f3432d8c3904a207e25e6c0fb188a00dc2918bcd05ae31025e6c54318992f060ce8199032630b46178fc918612efe6228f7b01ea30c45decb5f029e311a5ddcc3b1e3630ca5dbc3cf00f92ea61e785392056) (ReplayFast.packedGroup 6 0x600180d500122d7c02e800b01c631141d280008053003400389c5027500067ca800101c1000e0018c3d001218a45af40038052000c0588c40805300a461b808d0006310403580070126034c1468c4c8127000c1c48c408053043462280290006310404981a9186a09dc0048b5f0446037c02e8085137218b4291861b022230fc1a7818d0fe631320c6c00916be024c0d48c35072e0d92088c03907622d8a086c029000631040358093035230d413b800916be088c06f805d000e108c626818d003a034c1468c37010a043431689b90c36148c7e68ea7187d04366268003188201ac2118007031a00740698293187a02c60cd819f136d00ce006800702760b6c61d402980122d7c81f8003188201ac0048b5f012606a461a8223001a001c09d82c9091212346238c49083210746228c4d1886063401483571e3e0efc1468c371eee3c6430b82631f9a00cc61f91c51eae3a9a001c00301620432001c00916be024c0d48c35044609dc0018c4501c6037c5bb85fe821b0434033819d08360444621419d8006311404981a9186a09dc0048b5f0446037c00580e38a4a038a088c003188a00245af80071e3e2ddc0018c45012606a461a800916be088c626818d051a149461b8d910cd23c6435f8617070e0014131400386fe024c0d48c3504ee00245af822301be001c00183a5082e31342ff8523022230dc046828d01a6019c616819d0eca079a0cec19b033a30f2088c1a9186a00245af8093044609dc20b80df074a17fc2918c4d06fe000c08882e6833b06747d28c4883cf01747ca4111835230d40ed8085082e00245af83a5012609dc11180df00ba3e5420b800916be0e9404981a9186a09dc1118111040a19a478c861704c600147894111833604420d4c1a9052231320d4c1a9188a01a40718007003a034c2138c4c8353024c14a81a916ca312a0d4c1a90a6a31320d4c1a91882024c003821503ce1e820d4cc4d0a72001c21887a08127024c61c419180122ddc5af4111859221c461640e3831a3132070c3a516c5024e0498f7d1899024e0048b5f188e053c0d4405f9dea0852004c0e10a4607dc02f80091871017e0fb80e10a46017c6208c4d0126312c00e8065000e038c622842700ee034c61f8291051a0e741a48c35186e08947c08d9081c7024c0c840e18126312c071805f1882024c6258209186a1494626801d00ca001c0048c390b220894622842700ee034c61f828d073a30dc1058d908013017c6208c4d0126312c00e8009186201940038111050e0cbc62280d31886038420b83a308660d34624838509da1ae436c8447209608b602681d4841331340498c4b003a01940038291238607dc0698427188a12142c8860883ef024c62580e381e603d4116405f8126312c62682091872017c07a81f680bf31341048c390862024c625801d001230c4032800701a609cc148828d052630d461b8c3d044a076c0718523040e198c33e82a11866164402f8f8681c731341048c390126312c07181f6831f01e4815881481c703d41d34093801230c40718093188a058e1eb80b281270024618800d000e058c0c9818f189230bc2468c41012613046214163801230c4003816318722e841c580091862310c04982e918810e2e626832f885a0a1c5ca42e982c630e40798bb682c700340038163188230ec1e7807d027601ec05f848905b6006c29b416382c630fc0e0c04d1f3d058e1a48399001230c420b893101c2311c2778c3b00c60024618800d000e3a7461e8383065e1aec35c86590c5a0704041816d02c5000e6208c3504ee018c0708413189a10b42198c431892021c1a689eb1e2e00340038193033a30c4616800916be38c435e86bf1e121874174800283cf31342168c43086631244f5834d010e018c070841303ce30dc13a8f17178206740cf83aa871310c46264381806e03540a78073186208a407b8c3886cb09dc00680070c36198c09a903f05d30b2409d4243869e164462588cd1899078630e901709be3124246903e831b311c625824301ea2d7c0f0818d1871090e6238c4b03c230e45b48b5f031b0c842138007001203e45af818d044630d414885350f41063662380df084e090c0c68c370c2e0ba461a82911ebd06360048b5f084e0d940398039006e06321b2c3b5075230fc62085331f5d0ba60068f191b223ddc29182c91dfa30b416682e79ed630f2121c00916be03e4213808d051a18bc81f421b869e23320f0cc4b03c22d7c6238c3b1d560c820dbc455099e11620d4cb67186106960c99054822303ec0d24029801a009c00a8029011e00746218c4b0836310429983cb0ff1002e7eb800b0715043661683d90cb500360868c2d188e0444004800c8007000c03941358446098c001c003040904465af903f021b04d407f802d021a30bc04181b7043631341438293051a0a4461c8c3d186e30d406f830500c20444620848d1892415c62187c3083a3c52088c1b7189a0a4461a82e7051a30dc0ed8135002e02f41438c3905d2081c2928c4b00c204346178293187a0c1406f810f0436020c08880ff125206a40b086491f0a107c624848f1f3506a600b81b7017a31341488c35050e30e4174828d186e0b9c0ed8135040e07545af806101be086c0868c2f010612c412186190c56106c20b83811886311413184090351090e25881b7189a))) (q (q (ReplayFast.packedGroup 6 0x8746f8474781ba1d1a410c577226d20662bb8ae482f306e40bc480b8aee33123f9cb7d028e32823f1c14516d91f562be8ebc8f67009409247859a9a2f623b2c5771db9107e0ad8123083d1d868f09164878b0f2c1e2475393ea234c0918a5e883b020c259841d01691d1e1fe84150c151d160ad811d1db605e238fc15500e2267a380c82119811bfe48b811f023a2912364cf991e55127666286fd0b820d8421d849d202a13dc0ba86c88df70ac48ad46eb837a0cca09ac11d026a16b476e422f99962dc41178cbc8daf17042e18a168dab16e402f46bf8b82170c4a046bd8372152235dc577163d1ae625391dc8d6b0c4c4464485890a3fd220fcedb083d1a860df81b911d11a5e28f83c70a351a462bb80b08cfb09fc13e8dda8cd323b40df88fe8ccb05bc19946618b7216d42dd905f1e7e36fc2a3465f8afe458a1ecc5cd07b1196e1d187b28cb315dc2b9425f8af6097a0cec5d9033918b601a8e068a9717642a54225830a0892206c0ef081903661cc80d88c53170c7ee46198aee448230bc141214117fe28491288b670ae488b452d81d63f4a27ac5bf0b862932279c0551dd10a361468fde89df16cc7e540d581aa22dc1d483a10736302a06ac0d509de0ed41d68c1289df39641dd8c0881ab035472d44c197ea38f2147c28f043112de0de8864816312dc27980b114b2294450f81bf095a130427785e689e713d4279852d096e294451c843f0afa02c450f839708a22d6c83344f589ae13cc26984b70162074450f8a51119e06f45218129023e3322279c4b714a2128452184d3147210fc2be80b1143e06fc2798a4b09ea1c044a4860f053e165a279c4b714a212842638a42816317fc52184f308c218a451684b714a2185c52c85bf09a628e421f857d0c3243e40588b528c2f13cc314852c8bff17fc279c4f3119e135c51c862b14b218b426d86590c2d18b651c862b14b212dc528843f0c5a292c26e84f10df63a442fb8a550ad6114473e462d89e6132c467462b8afa424a279c4b714a213cc380860f0c5629648ea861f147218b432cc5cd0b9e295423b8a028c5b12dc52881bb04121324525462b8dfe1cec26085e689e712dc52881bb09e613dc26e843f1496132451c45fb89ba17ea314c4b70956294230ec5d3217220347e8829120e5186626d85c70c2d12fe25f84968c2f185c52c86190aa212dc30e8a508c3f15f489d46198c2e296425b8a510c3202c430ec4ad1d25186630b8a590bb218642a2c507101a3d9c2a24619896e29441c786911459185e25b8a5122c229542fb87610e063aec2b68a2d08824632304c20f03e117fe25b84a114a117ce2b685ea840f15f4103453b82b61b5a29bd0450bc514ce2838ffe8a5301c41e141358b8204d225bc4d1119e14a425b8a59099a290c094811f0a66137c2b38d1c8a671294296d01d145912de29485bf099e12dc84f45298a52130452c45298aa217ac2e989490aae2952286c5f30bd6175c17c44ef8e861ab41998a0e89bf160c68f44c18ac2252225bc57d147112167a0833281ab035473544778ace384a22dc57723211086091847a883f048c0bc441b9456284c4fb83871279105e21384588813176424b43f78c6e04ea1ecc5050a510efe3c2859285d30ba442e8c5081ef03dc0e943ab857a0d621d3c497020a4392178c29f23250bbe2ab918880bf0bbc178828f00bd0e7608e914e871715f48c743898b823fda1c3c31511190e162e583838b7e3ce21abc4a106ad0e062e882d286cb1c148c343578956275c2b684e7109d0d262e18476865f047409088ee864314d4906430986e21482183c75b0d2a1bac25b830885d3024442e8d3104b634ea173c7d5023e047452042d989920fdc20842a189320f6c149c42107dd09de08590d684e7108c2494263903248b48c342438ae641fc183422581d6082e02780a8841313743a94207887a3de2102c205040e2ec410f8d7e840f08a410e8bae840b35e45d682231aed07de025807a83cf15f418141e18b863a8a0d4c1b9023a42d20d0c46b0722125a0cec50d072215120c9c2d9041e471c30f4191a2f216520c6c11d1db904d608f8ff6822300b400d8124821b0434487811d1479043608f8121119103f6253922a800b00146428c7704a23202071c1a11cf5037e5fd80df193e05345cc40df828e05045bd40d5916e0ec460a40b18aa62952001c0690005024e07d8eae80e72fdc43f4039855e4242019c123104211ea014c577227900362aa8592801716c47fd40099d7a447a003c45b18f500160028e1704aa3722002c25b04a636f2001c1df0c3d00060048b5f207e000c00080f7186200245de4001988e00245af8001077600146224001800231042468c49188e00245af8c39005230d4111800301aa0d9436c8005188a10642748447048616448258c3f1896310c62681110a660782002cc4700122d7c00180f90641000661c8029186a09dc0048b5f0446000430b86b51e32064400280e3040e003c1c340058002185c35a8191187200a461a827700122d7c00182231e32003462280fd082e0e0c007820505923bf2000c00d000e04ec0048b5f187200a461a82230006035405c80b7001a0b242ee80011892121c62383a9070201cc61980390066079430f8c3e800309dc0048b5f0446000c20f8001032630c47bd89eb01c204d40028f130cd1) (ReplayFast.packedGroup 6 0xdf41a9854b033a0e441728490861b15e41f4830c8ee714fc1ef4543893e265229ec01701550f7611f877c831f063c1ee42e58a8614f4204813905ca1dcc79347cb8b8e13744f44007826e001a3e4c20f23c51f161d983d48f0311ac3c0406780ce2bd2065c29501951ee614a87b88f7b10fc57d4735887e1cd23dcc30f0f710c1e18d91f709ba056c183447988be11e479840c9894e0322364c15b0d911ee60e483428f5f417c12547ab95a210fc56b479d817a3eea32fc0bf019e07321fec65f0f3a0ff41fd8c868f3b38dc2008c888cbf322c72083ff1c7100a611c802921aa197a3cacf8b04d11d9612d892a8a6b0abc3b240ad81da02b2003c0070a690f5600383d489e7001c2794761800e1d820c9c007032509de00382768f03001c76b477f800e3c7a321c0070c851df600389608eeb001c7e0476f800e480a212c00708491a0e0038db488cb001c64143bd800e475a1d9c00723890cd60038ff884af001c12b42eb800e40c212ac00720a1034e00380d28063001c018423f800e11920eccf070e1506160dc833481bf06f41c5409783720474341406b974e16948894067887e2c0a032c49f226d016e2e48382807b14442de4023844a06142698128804300f412a81d9012e3c8c11f401f841e4652009d0cb0abe410c18840078042008c00380130fea2162009d01d0041001e00380211f22148c80e805a800f004c1758021003e352c095800700ce01943e78d25077a2e7202dc02305d6008417b8812804300842688006804300843dc8021211e1ebc3ce877f0f550086010885b00b601ac0338065003e004c17e89c480b7008c010806b100e133402d84ad0b960ecc42884d701bd0ece2b08ea102bf1cfc307861e81bf1df401c87e680d70084035802310a6129c40f87e70b8e032609083b2818f15e443040b997aa2f1c10e8bea80d3080c2ab87c48043001c01084cd09a21e543b787750f021ebc2b084a70f950086064802101be004c00f816d024a0bac06380b900d2019426687af02ca133c054827100020cf40af40df82da07cc26687af099e037c41b88270fbe129c87940df81be1ff43f787eb0ac2129c2be913681bf08042be886b10be1584253854c819305b4009806700ca007c09280de8043032405c82a902da007c009802103fe04943de887b116d1ef600987bd00d2019406480b9055200840ff823d03ea1f5c2b484cd0fa21f4c3e485c9094e48c245bc06900ca333c5b9822319a5057e0af9225043e05ba3dec16d0f7a21ee26687ae8f7b05b406480b9055201a4032801f002600840ff87bd024a20b666f8b79043e334a407c5cb01951ef614c87bc8f9f01a46928cec8f63421c67c47a5972608745c8479b829a051c64e42eb8f361f3c175856d06011e6e3d28023018e02e403380650f36074c43d87b1176a32946a3880f043e35f23d8c05b192612b42ea885a8f3720b406380b90f361e9403288b70f62019c14f8b97176122de3d2801f116e27ac09f89f5137233e42688f6093eb1e940118d8493d701a403392211a8522de3d287b1053e051c0a78067116e349a4dcc7a500d226e40a38dc7043e37824dcc06900ce34cc10f8d34909b027463f814705d1203e175801f101e40da3e7c06900ca1e9406480b905560bac3d88067053e0c0445b87cf109a354245bc0c701721e6c0e948038aa6200a449c4b107dd1e964498023116e1e942b687b8916f224c75d87b891270bac2ef8300900717242bb85368fb70abc45b40a5814a09c2175c06700ca01cc06480c700d2019c17582c906521f6c4498d488fb7032406382eb05920ca403287b100d226e40a38bf1059a2f3a175c06700ca037c08c81b50f620bac3ed85491005271609580de9373019c18a8d4480d7019c03585dd193526de2e985ee909b352c5f748478aee164a309c61305a120ee1148bd68f6320ec035806720762f6426d87b1203a21323d8c7b1219e211a3d8ce890aa2429232dc65b18421ec4737465b9946196c60c49b1888210fc5524949856e0ac44ff477183e60c22188c57d0ee1096628581df0a3505be0b7831082eb1644716416f84b205d40b78c54926305ac0c5453f831e07da276c57d0401039627680e48a6b177424b8bd90b760f568b88de2834b3cfc136418f8096075405e905b07aa063c29a853d0a31063e0d2818f0a7d069690a804b03aa02f40d2905a8a7f012c0ea80bd20b60f5429f85188b0b00ec0ba809887ab0f542c24929807605cc81c45858b0a012c05b81d48b0b1614148907303be019412b91c30a7a46e22c2c1df00ca16144948215018614548dd4585a0660f2428a858486a30d441b883f092530f244c044599f66034422c4241881e3f4a0edc1db04f6090248bc1471b4514e62e181231c6506962b48980831f0f3c5d48539005e063c05e821481cb105407281a51ec923fe6dc8c7304a637123c2c7851d6d0fae1f5800088b303ec22c435786ae279a477c95912be127c4aa41a9853e06a2275c1b91b5d107e0ad841f23fe13ac826867e89373ed4660416982d245dc51f416989561284512411582d2059c8638115005a033c1ca849a91db06b40b348cf9e621a1c32a81bb1de1233656a81bb023a3cc48c584ab22291c060908700916f172c5b7459b887e166a447c5bf197d21fe1a78d4c90e306f46d748658ad23f4242ecdcb1c3e)) (q (ReplayFast.packedGroup 6 0x156c18143c5837e232a1aac5bd06aa11fc8fe429d80d60e0a148c7230eb61e242ca41e3871e176423083a7200905d67c1922e816b05d4740406b8aa61584148800312b6000c14880b50ab215842a8855307c213340f1895500d624da0f1c0b5099a078a05ac5530ac20a44001895b016a16fc0018291053a156486483c50aa615841f084270c0e1b842658405151a2a2479080b0884f29dc87e89f8880b1564001829d0522154c2b083e1016a14e426585bf0e921c243668739000615442f285a30ae20fa44fe806b15050f1629c89ff22062a1214ec4d501690a462ac829d0aa2000c118913505220964109429d8aa215642a9856107c20f14001877d080a0a721f0c577134e432431943c589a202d20f1c5610ab215440f184a7084d0a762e585590aa2150c14e84670ee2204a14ec5432225078e89a838f053a3f1c1f040b5816a13340f180b10aee000c2b089371282129c82441e383c6133405a41e383c6158421385610aa6000c45689a712b60abc3c741e38ab243242b0863303c60e748ae88a683c7156486485610c66000c2df8551113a255480781e2816b02d41e2877c816b02d42b085530ab2000c2a883c509a61f1420243c58ab2482405ac0b5078a02d42b08641928a127c4a043c58162158400187e7126d02d61e280b52192156205ac3c50ac202d42ac80030aa218cc32082af21ce442c45b835f0da6264c3b588aa8da716fc24f88a7125e1cd44c346418c66177c44e88ef0f5914e6256887a880b0dcc202895a83c714e442c87a6816b02d42698559016a112c3a940b58c82278c05a84c70aa615641b985510da61014058829d099a078c52746d38aa615640018551053a13345458a91152a44c453e44058b7e17d415786890fa60b0205ac5590aa202d414e877c816b15842a9864113c610dc2ac85bf0aa20a7405a874f0e6617d4873914f0da6183c34490f7080a242448988bd08e6165c12d8406880b221c4ca40b58aa2156414e873d0aa619044f184370006237c05a8a94853b44d411882911ddd02d62e385bf0e66183c3a786e50da61d243848e9109ce154c00185511c6a17e42cb8feb033e09e440f89bd101229dc14e8095080a0f9c1f480b4903f14e43b587a703e616ac1af8659229609444e0473d83263bbc39e47e78b9648c239ec5590aa244d41e246418ab219042a884cd0896000c2a985610c661cf445b8995115a1f9c4ad473d8ac2000c2df893723da24e2320c73d0ab2000c2ef8551116e0f1423084d3200e0bf400583a7071a19023e6c1bb09ed1d4e86483c48e7b1564495873d0896134c1e2473d9256160c00185df0ea61cf417d84cd03a2209c6cd475392561df4409881f12561df42a880030b7e17d434487cd06be14840f98201058e43dc3a947cd8b7e177c495873d0efa1d2434580030aa20bec27f84f9025225842068ea7092643340988fc30a3634143e681f30402234a4b0c5831c7524ae00185590aa222de1c791e10a0e454c11841339986315c0998d5e90f7129c542486b88be4222430c02d08d6439242fc1c304420d0a118c5d9046115662ac818e814b029413880a323d11f9e157876a8b0316044ea857913b116062bd858115f90ede28387e6875f0edc7328c09075e304a42dc5c70bf1156628385512272157c28d81f3000616fc2b089511306156487b406b80d618a242cc1f310b101ae0f9806b10b30d7c8a5485382520002428c5770afe276241bc36d0a312036076820a8507418c14147738ee6203235dc57d0d75209e3db855b0fad1df62b0877c903f150c2b09103084d1cf62b0873c9027154c3e243c58ac20f12403c46d0fbd105e1b784168fcf0ddc28c47d383e614823e2c5770afa2cc20f1ca3722622922001c003099a158400181e30efa109c25381210b06347c380c4d10251109e2a9899483c7078c21385070bb600742a887010ec20e3c2368137092d1c063b380590fcd078e00181e3098a44e42af897b12fa1c044b1410b821646ba0f1c4a7095e25ea001c5610006078c25691468efb154c4a3451d805e14722a1c5610aa6150c4d0473d8aa625da0f1c00303c515162bb90928a3b00b400d87f489df02f47e94283842a0a0c13443c58aa61f4c4d0420f93c6424a0f1c5c70aa648c44d34193817a034422b418f8abe1cf2001c3c50006141c2ed801d0aa20e3c406820f031e095c2a29008831f063c28e400380061544283851b03fa00740c9819d88c247ac3be419380061544283851b03fa14648f0801d0f8a0672001c4270a0e176c2a88003101a083c8be40038726109c77b85070bb600742a88003100e01640c981e30efa465c2448f0505e9000e2138ef71faa141c2ed801d0aa2204c02c81e30efa000c24484ee9027141c403c5510a31109e28385510a35105e283837b07b90f162838551084e105c40390c9078a115c7e38980900f1544283851b03fa14648f0801d08a21f161b687c4882f154421384172192115c7e3838f1301109e21184271301190682c864108ad105e2a88fd10a0e146402c81ff003e3f1c20b47eb898e1fac24a47fd941a0c4c50d47f5803a154412b87750a311fbe09b82f48fd706cc8c247e78bb607fc12c82308fbf17748f847d7837223ca3e9c947115a43d44ca47d187661e4a3e7c4dd1615152e0fb91f50a410b96284878485c70a0c171419d8bb6) (ReplayFast.packedGroup 6 0x15f45e140918bbe032a009c0950bbe436c1bd892905120d7c2668451002601ac2f3873f0d8618ac0488a7b14d215e42bb8a7e812318ac04a85df21b60dec4948289099a0244009823d0a52439a2bcc44107863f3c11482231b6114a6294857715f914a603585e70e721a0487b873f0d86177c86d835f08a211041e083c306fe01b410f881e847b172c31584cd24622cb2048c013012a133411e89f913fe27dc74684a908761ce4357806b0bbe15f40488fce847b1334009809500d6172c2f187390d5e08f4525806b0bbe299c2be80ca81230a5404844078af23cda11ec06b0b96178c39f86c3099a004c2ef90db06be08f446189070a5108f6469806b0b96178c3a0870322821f32065c0cb012309c41348091008e0a2420391730479234e03585cb0bc6133451a873f0c1e01ac533880f908e02c2009c013101e133403588d3095220da469c9790afa297a41bc6332125203e266806b12b2262c2e585e30e7202b62ad89a2802713348ed893d126e24fc2e58012812b133410789ad052a01ac2df8095095202b45348837233d02b64dc8384812b133422888d3041e26b4056829500d6203c4f789bf14f6237453781f5087a025463949ef8b96178c39c8681223e27bc528480f9496298c4ff8a67101d26be2e485cb152126b646984cd00d6278c4d69137135e294652884a9070a26ea528c385137d26be266845100d60a640fa8dc5135e12a41c28836935f26bc1c28a6e935f10f452849ad80d616fc4d78a4b14ce404414c89ad095226ca533c43d228228a24d7c06b135e44da531c57d1469297e89b838512b212a44a848d380d613344694a5d80d62972469c92d0bbe2974469838512a12976496913694b315dc2be8afd09522cb252ac5770afa2752528c38514f5292e51a84a914452756058890b204a29fa4dcc57d0afe26e44ea420da0c608343ca4a439252082c05e824c936b1aec2b98a891686461c4cb44efa3f213bc12647a18a221e843ba45818b02128c4da4a2d99c62df410f8cd48c4b323c6138d1d1c363834715803b0446189202dc05b226d1e86060808d016e030c06287a103aa00740448a2c80b7016c07e4a39811a022405b80c3210128b6002823d221d287e6968bd3043a2fa2507cac713ea2b222d7c2b70b5d280e59784a11641076684581d905dd27d643490ff05dd27ae7068dd523be08747978e2a925b15fc2be892c93d30a7c7a9429388960a4a4f0c57f22dd27468b38598920f110421e8906938b3174658800084ef00c413b8105092903861f1838d08ad00de01b80e0934f09f413d8df892470fac66848bb837e06e445d487b90f6269c0df892293832c6c3e58b18937312a44f049a790f623da4d2c2e9027e02724c0c98106360c5454d498194ba0c4c531496181a24372495c92b07420eec60d492b98460ea47384929a46609a247ad1ad06260c5452f48cb8fb208e441c416f9d0e05ba43dc1bb03722bca1dfc5cd077d034e21a80d2906f232c534482b91ea12523c0c87b106d06b60d68492826704cc5b043b987721e04018481b903620ac684445596e608745ba42739d6209cc22a48f5819e3c2a477c441087a262a469c4af095626920b7caff087e2c4a099c16f043e04ca465c43f14dd22f66f881471a6d22de5e9839b17a114966fb85251c7d21ee43d8bd5076a37f243dc3bb075a2f4241dc83b1b062f241118dc69077378441d8db290b32f246e983a51ba11ec642c82230f612166676813f1a7120de5eb8dff07623822413c82717aa0e845e9482787520eec701465b8cb62f5a40fcbd71c0a0e94704465b9bfe0e7c70244c1817a03340e743af875e196a1ccc4c1073231bc5fc481386ee114205ac0b51d092026038847a873338641cc8bf28fcf03e422b45419c7e37dc2928e4c88f710f423d44f789a6278a1a0cf9d09ed0a161a3834120460a142a0447b86c2047c1e18c5b08f51f4e3ba87d08f5b15f453f4665a3a6199479847a794d212a453d47898232401a3bec31b20a51d5e046808920f11a2e2ef856e8b4715dc1c142f185e218342d184a7095a2a242668a928b471834178806b094e1a2c2d18ae5122a06e418a8fe88b471a2c17884ad0c1a13342e5806b0bc61ce434085a312411a2e17884ad094e12bc30685cb00d616fc26a8ae5160e2cfc2f1873b062a1d5c26d8fe9036a1404225900b163d183603585458aee0c0a178c06b0a8a0bc44ae8a670bce1d0c35687410c221ce4340860d11c206e40c2877d016118362a282f100d6179c39d85bf09ae402c53f42f185e215143c4806b0b96178439b868b0e721a040589025115e0c54306478985e201ac2e585e10e721a042a285a311e90bc62a280b10f1201ac2e585e10e861ab439c86810a8a436426a82f1132d1e262a2806b0b96178439c86810162436426a8ae48efb0474163822902a91dc62bb86cc8ea706ec4e8473d8a0e1e7a306c5cb21ee183410e91428e6b33144a046d38882278230ec5770c0d181608f812111850f160dc83c48b474094058442581a21092172c50705c9156e2e190b088ff037449443e18aee0f8219ac559066908c62b48230821711fc085401f8a1e007a005c56d0015156628488368aa709c47a4826e84c717441314543805a2e7a212c0c50849109e2b3861c801b15dc00640398b9600e2202c0870c09077613e81dc87c3))))) (q (q (q (ReplayFast.packedGroup 6 0xdd41b58a39076601ac2ef858306020834726420f81921354110820e80bf04dc02f4245819213542ef822100d6032426582830bce1ce436f8244850729641814245a26e1f142e4824506be436a122c6bb1e3a48c42be8b2684431344064420d8bba0f1c0f7830105da08847a78ff304d107be106828281a7013c52140c98196004c2ee80c903de091402d85df00d6278c3e285c90bc61cdc7488a5906e6147c2dc850b05060c0406982ec848b016c2ef85830602392a0f7c4cd019104e6180858081a70c3c1e940c986a601ac18186bb0d221f1403285c90afa48c448540a59a5a287c5e2405b814a219402d84d503dd016e02d830f00d60c9202dc1ef09a2016c14a806b0af2171c07e88030a6e02c435d80c90129016e05281ef00b609a484682710146418c0098583215e177420b851f0a360dac265911b078e0f441d982f502720f542de8245090e034a20bc5dd0b721fbc251405b83de01ac4f184d100b5083e03589e300b507be052847506e607bc14282a50a3e142c23e41ef814a11d41b9820f00d6105c0f782688b0316dc36a420f841e029423a837300d6105c260c51f054a16dc2858483041647e220bc4172139083e035820f213911f68fc820b200d083e052847506e6083c20b82690a3e16dc2d8920509820d0a20bc5bf082d11d61a98578882f278c36643d3a0a61f12107c4cd041e0d4e0358303094e1aea107c4cd0af107be28f850b2005029605281ef09a2135445041ef87a6083c15285df21b63f4c00981ef014a0f4c14a806b23320a062bb9126841f0f4c05280130bbe083c20b88570502131c1a9439188c20dbc3ef845a86a7177423082cf1ed2461427281370cd611d428383530722147c1bd803088eb15bc1ca836f0a41116e1bd836f0fa5105e266820e87a70f4c26a83d30026177c20b826908ea3f44046850712ea429c22d441787a6029400985df08fa215c2c08507082e147a2c0c4610ade148428d91eb06f61f7c3d0447d899a0f4e05285df07a6083c13880a500d6177c8cc8577131a14b486d43d389a222ca107c0a50b02032a052c0a509aa15e20f7c2a304de11f42b781ee814b029400983d30a0e083c152851f1fa615e423ec26f0a0e147c2ed91f908fa417a2bcc06b226e1aec8a6869087a702942ef820f054a0a8c86d856f1fa607bc13740a58026029428383d3041e09a4138851f211a028c277836f0fa113be2ed914906fa0d3c79f8dbf0a9d105e283841703da0d4a1e9c013014a141c107826904e2147c846805307a6116e1b783b30f3d0f4e8a484ee86a70ae430441ed8bb63c046aa824b1d361ebc0f683d30912489a052c0a509aa177c23a820e814b177c22d83530ade02921a9c5df06a615bc0358e4886a7116c009806b0bbe05b42ee856f0592436c2bc851b06a6152c90082e50f5e0b8431245798ade436c02991e888b7177c22d847584d215bc86d91e109dd116e03585df025215bc7158d1d105e0a6452e40138026101c065428593c6032e0358302812b15dc14240138026172c035863307050246035857880730a6c71040138026135401c406788821f2a01cc5cb00ce129c06580390a3e141c281806b0b96178439f870f0e723c1c04886bb136a08dc8778536812301ac2e585e10e7216fc2cd82af0072147c28186670a0e168c22f8095164e27d459240678d7621ba01cc35f0b46004c065806b0b96134401c8fd123c2160c10b80670d7614dc6ec821d1c21019e2e585e10e7e1c3c39c86df1e3a025459282ef164d00e603585e10e721abc00982f1215e3ab422d86bb08ea219401c8af5163611044e04039812200e403344758b0614dc61482291bad116e1af806b0bc21ce478386df08ea3c742d4919d164e116c82786588b47132c00944a38a161dd405191f8850b15f455a40cb8b36172c63e80cb0bbe166c42789e321cd032e00982f10392177c17e8284815b15dc4374065824612d486185e08027004c03580cb00ca02b4203806b0c56168c49b89f9016201ac2d184c513fa117c1f484a30e2e2802251c50710ca147c25189f68c57101c47088d7113a131446d845f07d218ac38b88de8c57141c432851f11aa128e1af84a30da2460a032c0cb080e004c03585bf00ca2a1453b843f16a5101e2bb87ac80cb101c065806b0b4601944ff45a38246223a203c0cb00d6238446b88dd093e10fc2f3873f0c1e211a065c06b0b96004c06586bb0705032e03585cb0bc61ce4340859b110e032c0f3c5770afa242a056c1e714ed00e621e80908027004c1b987a7099a01ac01c80ad095a101a056c5cb00260dcc03585e30e721a04056859b8b9601ac11ec5a3016102b628f85b710f100e600983730f4e133403585df0a3e16dc2d89125015a18ac14a85e70e721cfc340860f0072234c11e882114fe29542cd423d847a29ea469ca01100602c201cc5e70e7e183c39c868110ba234c483857713ea166c01c8908920f27542be859a91a700e448f89f51241217641080b0815b133403585e70e721cfc056860f10ba234c4a9855b12b9234e03584cd0bce1ce4056873f0c1e21743408a5521cd217630f893e8f4f15a48a5462b85fa21722bcc9e3070502b64a280ad131514a60798270880f16fc53d89af1526101c2f1423d8ab62a4a009c4cd00d6004c11e81e70f4d08f600984cd14b2032e0358384812b) (q (ReplayFast.packedGroup 6 0x3c3c0248df5003a31e40078de9006a00dc021816d19c200ec17183351b02068c1fb82b901320d3c31b8df1009a05345e740999bea00742078deb074602646f684650c8601343f68bcf05ae1494143842d0c5d01260078de9006e33842078ead0a8d010e67082e305920cd46c081a3081e0734196833b1bce0fdc1f682b91ae205cc3258f491bb500de0078de900ae0b8c76484d5235d00d60078de9081e37741168bcf1be20534670854306da0cd46c08043081e003c6f4822d179e37c40a68ce1117a3e3c2ee8105077605b463c803500920f1c6f580991bda042c0478deb092213cc01b83f922ad01266ee8c790a2e36ac40b82710ec9010e0078de9081e08b45e78df1117a05346b08ce0801f103c0078397076201f45e7400f98f210041af8437066a3604007804900863c3c04d4043866a36042c88bcf08023c3c071824f1f7a189c36d874b09ce03dc0218f73034622f2021c3351b02070c3b78df7204e1a0c216818319c237cc6f680431ae1038e20782a9050e37da04dcde7011602340478d711bb6104418288248093003c5e78ddd18f2012420086230e32026c12782531b560a346fb4049979e186c31688170862338402a880519c2041445e400f98f2100401f8661002a012c0248dab19c21de40718ddd1aca026c32e8623001e2222071c401007e0cd46c0859101c61acc1b484731be1038e20080dd066a360431186d91f42111c0b6817309ce038c6b84779881e01f41e78df106c637aa36ac63d02a9164620c8df70d0637ca19ac40f066a2f3c2c88d37027a1d646704661881e07522c8c59119c2052c6f845ed881e01f22c8c335179e103c03a45599b7e37da2a3cbcf086305346f8440f9f8e37da083c1071be1102e45e8bce820f05340838ce0806f37746d580371ea2026a1b6c5911be900de5e78817006e36aa146c28d1bb50cd60a78df0834b174418a912a831f128c8f0856d2291028e0518270825f175c72e850706da456202fc4d709a618142ac8779066a017c0fe854b23c2063c28385190816103c0d2812f08620ee4330826d054616220d2c5d92372151c77c81a4831f134c26b84cf0bda063c28c46058c0a23ec08e8a24831f160c2d885eb031d17b626b84d305ce1b542ac8779066a017c2a585150bda160c23685bd021e30ac09f8d5a8dab155c2aa860506f117b626b84d3099e160c2ea818f91661bfc0c78e8486f3229c08e894080bf14848f0805f081e47e202fc51b1fa2135c2c085b10b6e152c2f685eb147214841bc851b0b6e3f442ac91e10602017a2f6d12505f20bc43f685ed12da252c4d4899911621b543c74539862614e231bc3b30c6d18561f486148f3f1704876441d837610720c6cacd14ae170c0c68f311db2181c2bb8b50831b48a45a284d5124a295c56682b116a215dc0c647738b8641d42d58edc8ebb1f7403e472f8aee15f457e47298922124c2368efc8e2f3824713822318390bb64d282ed12451be600c8fac8ddb209c40f46e18bee2cca36ac2b1056e24da369c57f22e91b462fa910507050b4e2e782d30eba3b9a20ec4a108390a5e08e88ce84870c6c121425f852e097a363c29904bd1aee2bb806b224d097e0fa825f1f1a473a357c8591b9e0eec1d08bc489c3138468846658d5a1a2434d86648cd7281c509466983fa07ec018466785f2175c18040c98b6216e406491e48cb303ac8784625892e124c2348ec4827323cc09c81bb15e114e62e185770c2a1b343a4875b0d2617f425991d2895b158c73442458b8638ca110c2ef0df23fc207ec38f0bb20e9a02dc4c5048a13143128539095a000c450822121a235b40f9805b10ca03f41f084d71e75189626282450cb21892256c4ad094e264a32cc1f30b9643dc34487430c5701ac2f146258b9622840358053219203f42f1873f0e1e12b42538b3f05de264a247c487091e07921fdc3fb0d8e370a20ad1ab206d0fee20a83fb0e950d9e0a68367028e326230bcca510ee189430b8b8e8c4b21dc3f18b708c130a7c14c89ce8bc3178469f8d4118a60d8c69e45e1828a36346338d8906c6362a2edc0d10e5d0a265f187f3029a05045cd40f781ee03347a2426b8512418413545299e1a14a403e45a38cd206ec0dc8ad68b3710f4369458186ee14822bcc729068d153e46588988a6f13f40e744ef8b6e142402f4335a3c200c40fe833480bf17741d9805f0061128e28581fb0a3d08fe2db90a7047d11f608887fa88eb13747718cc0883b40347708cc085c7177417141178576045a20bc5550621056e09186ed02b50f4e22083d287d715fc834917487ab17042e18a2487a715545a9437d8afe15dc49a436d86da0de41d94353924e048c5a343258dc23c82176c00107d6096c67942e3857647ba155c4511a2d0a162528de4850711ac0184245894e12b451f4221895a129c55d415b82b641ba069c0d30aa508462588498841f00b4403400b801617ca106c4610fd507be2b487728333066420e4139865a1f5a086c16d0219032617182f4813f0abc158894c80a7004c02d80c9050a014c28390a70a3e0dbc51c83b30e79014e0648507050a147c432805b002645242ed855300a613bc1be892904d20d3c04f82ab1efa08442a740c98192083c02d80130bbe083428f8a3903de16e42d8850b060204e4176813720061dd4051826e841b083c02d8013048a) (ReplayFast.packedGroup 6 0x2aa2110caa9044208e62b1896a844308840d280790b822aa426b8063156508b62be8b52844328340d280791552129447481f304422b2c1168aa91e662b1c2ae896a845b07cc47482211596069403c8123045a25ac0fa89cb0472090c2648ac119821b9c3568689110e298417b8aa10d4236ba121c96b155201c42948b7a847325ac0d2807915522024559422d834a04a2110c1a500f22a9c0358065141906961108acb155225ac2b281a50bce088456585bf0e76402c2698ab2844308e45508eeb044106960d28acb045a3bac5508239941a170c55484d3156615f4366872312d60a7c256422d834a2b2c110ca0d0baa25ac8af81d3158d06962578aa88027069456340098bbe298456588690e721a0481288e909ae004c0f982c50242135400441d394c2148c0e98a0f1595074e53081d3070e2a820e9ca61203a2aa403881d300f204841108ac883a740742ea822d08c240148fa81d28463298455085070ace434c3ad86810a3607cc87b8a0c845b002c38a896b155201c477584610baa074e2698ab314c225ac0058aa922be2b1c2288203087a44945ea41cd865e23020ccc29f0f45064e40580b0830f164c5a987250b3e0d920c1c1230f3d06062de83b32249042e59d84a51619041e2bd80ca81ff3edc753835b0a3d03de284851e8187030c062858c80931e342cf804881e717042e189fa81c71bfc42940dd823e04744fd40b58406003a04cccdb19de087c5c44079947e264c2e1805f15c22aec03c829f012e3a8c488857d09ae2c6a03ccabb00be0c4c57040778e4e404a031c57d087a2d4a02fc077001328fc00489e7150a264c02f8ba300c6407458180710132063c10b8079013707dc294409993262a1459f805f167a135c488811d044101e658d8b0308a210f45ea405f8132018c02f8e5d1e66109c02c8f9680bf264c04c8b030ac601e403185d31cba3ccc2b3800913ce2c0c4c9807100be152c01ac035171502662b5806280f32a144c98ae1053e0c5451f80631bbe0abc0f983311e661a9c59e8ba30d1a0e0203bceeb00c72d040358545167d00260048b410afe032a004c06315c23bac5428a3f0afe264c2e1800880c72cfc55d899304be28fa02dc29b053224ea024c57b04720adc12140418e264062002cebb00920c240298041011a0224137801d0112023483580050fb1010602d806306ea0f240248ebb05fa001c02040638092148202dc0490a42016c02483750a363f4412c84ef042d016e78680490612014c75d823100b608b4290405b831a02f405f80f501e6161c6b28541131e0f2421483fc8093012402581d5016e1dd428c80490096075405b87750ec203d405f80bb1f063b3c786853f04623aec1cb83c906e20dcc1b591af00f21f741a88063031a01ac02d893105ce348a031c9e303aa1f7407a80bb016e3c34636854105fa0ef40b580630b920a72031c18b0dfe018c874807680f33aec02581d506020f2429f82310fba15040c6809900063932024c53f0462012c75d80490792001c03c809b03aa0bfc3ee85408137012c1e4800701330bc40c64079809601241e480071d7607547678f8305fa3bec1a2405b80b602d203bc5571161001e012802b000d018e6d28e831cee348c2c28c90809314fc02482e3005a08c40258ebb1e1a07547678f83017e03d416c83f1068e017678682f1009b063400783fd131e080c5404049805a009429f804b0092177409b83b305ea3c34767802b200609b47ea40499d760bf2021c55713310106290851b06ea08b405b8774806f079c462820111c500d628a8414804302f41438f6c801f103c19a8d81001e37bc01b8bcf1be222f40a681a319c23e3c2ee8021006a074c77588b308c210948604035866a360400784ff1bdd008619a8d81006e2f3c45e8df1029a338408281a31f7e00846ee83351b0200dc5e788bd0346003c6f780430892103c02082eb1bb609d427e8df309ce37c40a68ce1006a31e406b805d1ae213140cc8ded0a860a4a020c00f1bde0cd46c0804309fa37cc22584e70042377401b8bcf117a37c40a68ce11f1e00d463c80d700ba379c8db82790081010e19a8d81006e2f3c6f8814d19c2103c45e81a3030e073a010c3351b0200dc5e788bd0346003c6f7840f0042112c2248f751e1e003c6f783351b0213f46f984e7006e2f3c45e8df1029a33847c7803518f2035c02e8de7236e19f4020c107098a12646b881991bd9008619a8d81006e2f3c45e8df1029a33847c785dd020a068c01a8c7901ae003c6f7840f039e3ee40b681811bce46c46b884251eea1f9c6ed84d3004240dc6d54037801e37bc19a8d81006e13f46f98df100ee37a42f683d7079a37d46f5910d0d6e1ac47a38f8319c201046d54037866a360401b8f4719c100de6f8800f1bde01dc6f483351b02103c0a08d3703463ad426a84d7006e37b40c9877e806f37c401a8c7907fe1ae47c88a02806b0cd46c08f0d0069003e0078f0d001e0cd46c08035979e151c67088bd009e3d52007c00f006a102a007c00f1bd2103c1164035866a36040d1800f1bd2103c01b813b1e16005c67080351be205345e783c900f100d663c83351b02068c01b8035027600942c880dd1bd6018c19a8d8103463c2c6708fc31ae205cc09d80ff0056010c6f38e2f0ab2376a021c1a30276009419d896104a900de01a83351b02))) (q (q (ReplayFast.packedGroup 6 0xcdc0ea8263040646246c38711028a184a131ceeb09a20084255856d13ed07567078e2d043a088c6eb8c2900961d420e4c5230b0606042ea85eb0aa23bac0e48343052a075470782030aee13442ca80210e423a442fb84dd099627f20eac1c906860a542ea85eb1dd613440ea41eb9b0e053c5ed41d58aa2008425085050aee165439287210e0a3a4429391890bee0dfc5e589fa83933e44291858303023bac19e81c903aa383c716821d0446375c7c18c2883ab008428285d50bd6154425084d5141227ec18d8262830317542f58eeb0642085c147821920c20064013802b005e07ac05e834303aa3bf40c08461025641045d28c2902822e32184c65b116e0ed41d48dfa85d70a3c830833e85bb28ec5948745156d0b4e798803484fb09f46b18bec84fb1e6c3d8427b82c603e430b41db84520d9c0ed81410f4908a641684550452088c66741db86ce358a0cbc461074d05ce2f08d8f1a8604f467c415d9772245c69741019afa2eb40a68cb881af22ec3a988b481870abc76f8315112a0874169408f9d76002c5378a7b08a2256421e80710baa135423088dd023a02345c28111074e36b4611408d83821c54802408b983a1c5468b407f9e5a00d201dcb591fc9009672482c9011602340448d751c36323c01d8d5705c20b7c7068e5722f6065c0128d1d020205cc0ae8e850c8e198c06185230f810096724803b1aae023470d82e105be269c045917b0112323c01282c900fe1d3426a903680ff38346ea89eb0cea40b201dc089191e023470d808b1aea009472482c90d3a040c31a86730c8a00ec68e807f05ba395c8bd8fa904fa40b40b68f611ba901fe0458d750d3a18ec78486350c4219cc0ca8103011e39e40448c8f011a386c05b807f004e383413d8f7713d61c343ac824f184e076c06b871907ce180a01dc2c9011635d434e863b1e1218d43108103011e39e40448c8f011a386c7248173007611fc2988e7f22f60b7470686010f820d341a585231cea3a9c73342e38ada143216cc73b0c55056e20f815a85af07d410042c58b86078410085f5052a07cc34d8e1504d10ade14f86ba855312ac252807885270de408f8121113504fe60e8d53027e345a148c6cd0eb6434a146c1f3050f134c029427589363fc2003c017000d09ce08f841c84d740cc13542618a1e1f2212fc3730721096607c827284ab129423d420d899a083208ac8ed0229090e2bf826083df07bc3d341d9848625bc0ec831312c5090e1218eeb020d090e4a881d90636258a0ecc1d9048613544bd424384aa090c4bf81d904be24f40838f210dce3bac3568ee512dd095649e824312fe07644a8825912f6095412fc4cb12f9096626a81d884ab1b7479042538f5244b403e424389a2076649e81d912de228c129897f037a0474121425384a613344bd425383b2228c08f896f037224f4121c54912c507660838eeb12a224f4451811d055e076476e42218b7e1b420ecc5771305041e4c2806b130a3cd439d85bf0c3a260a063c0c709ae235408e84c914da134c2678a6b083a29ba063ca690afa031c46a811d1dba0ac452d40c794d2170c2658a6d09aa13448058a6b064a29ba024c0031e6900a628280c6804302c40148021009211dc1218a52809300a42bb8021149e25142ab804914a60bdc2c185cd16ae02b636682908093293c4a285570b9208f2014c9450052294c4ff85cb015900a6110894522d2293c1108049005207640c7810713fd0886024802903b2063c51a89ff0ace15b4527821714ce11444a282030b06382a0ecc04900f217044ff84c9148e251422f81d90aa2159c52785050ba216bc01a41d9805225144ff91e103b239745278107842e080c2ab810683b300a48f0894513fe0dc4514856322d2293c10b8203020f160c708404984a6131c523800b145215dc21e83e9020e0d7c20186cf0e0a3aec4ff85670091041e4ff8e5d149e07644a2404984422512010ca1b0162251414f86bb14a640740248a4f0162286c4a2829f0d76294c2b385d30a0e041c51a87f71452299c22885631c523a0c7ae85db004216220c9c59d2255041e4a281070092293c2b190c91451041e05885771436041c3fe8190820f46cc50d40498092155c4a240498092294c79a87371d22041a024ca1b00921d6c12a819300f109560058a29020e1d7c307831104a7134c51a4107943601268d280348053094c0838a530052286c4d980b1006a11dc4ff89490091094e4a28a4f0aae041c5298029143602c44d98eeb13fe0bbc38287250da500a64d989450162094c5278557005200d2129c945020e294c1298563203a28a2129c9b3128a041c5298567065a0a9c14c8b5507d5041e4d981070161090e348823980060c0a118c691227d08861778a4e83a7170c2bf874e80274074587400992d62a8414f8a0d00ca29840048acb0462004a01ac035034a407456541a580ca074c506406580ca2b2c80e803480cb283403281a511d204740018a0d09a62acc2be888e834b1354032c079229a283201ac1a500f22aa4110803515962a9c2af8a0d00ca23a4314857d09ae2aca0e9c00912d500d64b58239034a01e455481d30ba6159c7998e5d141a152c03881210069074e1218aa1141a2b1c4b58eeb03a5090e4b5823904422aa414f8071046a19c4337872d0d52061447484d7156615f425642398472) (ReplayFast.packedGroup 6 0x4642ea8099105e31fc0a082e881331184802849710fe1252049c1191f223bac74581e9042e40cc10c9061003200ac01780bd019a034403d8093027609ac3f882ed105d00fe0098eeb007e085c10c8019005600bc37c80bd019a034403d813b072a124c27d8616812709a4053403f8baa17ac0098eeb01b200fc0cb80b30126026407590e50152125a075c26708da3bac7c880ff1dd617540cb84930312185a04cc0931dd617540cb80b30452026487285b7045203b4120851e81333e4419e8eeb0baa065c2368491204233345c6814f1a3d024e7758f910baa065c05980eb03020cf404982a5054609bc31c90e502e611a423080cf036e026409990c70359026630b81b10132140447e92170552346a049ceeb1f2217540cb80b301d6060419e85eb1ed20b3c0b9846d0cee04042488fc30a2204cc0d184bd098a1324049819a83470d7427284cf09f2066e06a881b11f106067758f9105aa0cf42ea819710c217ac28981010cd20b3c0b9c13b0c2d040623691a681d73bac2ea8197016617ac11480eb02e6060424984910b7604020c0c5d51dd6065c0c08fd51f56185a0c0ceeb04da0d0c14581b3065505ce2ea8eeb09f61ca2080c5d50bd63bac7c88f9b08da03fe77e8e9d068503ae0cb8229017603ac09d846d015103ae11480010a2e09f413d822316fe2e045c38363170902ce3d491f5008e01f403d81f7016602ec0788017027605cc10e8061997233640a28c96807f17540098eeb00ae060401f4057822204a41ca8d4d08c220aa01fc01300ae03642ea9005007e122424680611dd617ac07580e51f86405c26180ff0056043c2de85130aa503fe775813b1dfa033c0db84110a021362075c0eb0276033c1d5839481d700b47ea83951ed208a2072c0bb017e1bdc09d40dba37e04ea030ceeb1f2201447e19017091212342618057200a01842ea85eb01b60cdc1338099145a03fc13f85830a0213641fc80e5043e3372072cb8717062dc45c282a901c9036e11483431d3a02a60878f9a80a3068c77e80eb039e005c26780a8807f004c02b900501b201847c88eeb065a185c19c833d051208a413e827904462e1c5b682cd033600fc02891010cb2099412784c910da133c0ee82a902d229bc535907b14d900fe80b8b8316fe000406d803f07fe040477b8fb708222e141d68a688203093c305874708262e1407c81b680af17542f58f911dd63ebc1a780c5019e10bc02b81010276145c1148147867a185a080c46d092a043c01e40578df2015c13b40d98baa004c06c8147069e04040ea921882033e448fa85d5020217aa0a3cf9123ea17542f58eeb032e04065ba8ced029e32ec19e8517045103662ea80131dd6040406c819716ea33b40d7814f028e32ec64c81a30e5203e429b4197832e04a20d7c5d51dd633945ba8ced19d6339c0a7836319760004394818981d613ea06cc7a9008e1c540fb80b319be000406c825b199d0406080818180fa01ec05f88148203405c0808fb7072a3534067818102523c2c908418199ca2dd46768ceb19d233bc0a384e919320fec7e184b319550406016811116ea33b40a7814719763bf464c40ab99d633b41d68ce481470aa458784a11609004e8b08012811720ec0a5822880bf076c41d40138146407426a84d70156134422880130202132c02f81210115040622087bc81171284045807108ea2c2a02fceeb160a2c745438b37087e01c425585cf0bf63074187825280272cac009845100be10f403881210552022a055d161203a17542f58551145601c426a8a41094a135c51b843d06c20f0c36086df1e3a132c52440a3a03a06042918eeb0baa1354051826303ea062426b80ab10e60e9c0d78d4d1e161252055c4cb09a23bac29185d5224a02ac08082e5092e12542de82bd1a9904067c88eeb1f86062c78681c306863a747ea82290202052c41d41c3859e03b40f540ab9f223bac29185d5224a0ce419e81c3038e094c0e4813b002e3f54055822910761ebc04ec14d013907260e185d5230906260c0901d0146098c77585231f2213542db846d09ae06240e48339067a094c125828f042e40cc8a4851e851f0a6413e424b8baa105409591810032092c42641c98baa135c2dd85b709aa072420a83550a3d0726291846b035e0624234846d12623c3430b41af819e0b3c1ca885e831311b4775848902760b3c42f40a381463e4419b833d1dd6148c26a84d7031e085c04d84d10b06062403882a91851062677580c70406072470740a389ae13540c7908d031211ac2368669014600c20c4c5230baa17ac77584d509ae063c10b809b051e12540c481c3035e0d0a0c4cf0b0276043c2de851304e220ec114818902960812147c5230baa17ac26584d7013613442288eeb09aa063c10b828f019e10bc219918521ca0e9c0878ed10b7a035428980c7107608a4101814d17b50a3e2658d6b09ca069c1a1426384c63bac29185d50bd613540388315137a080c14784d106ad0a3e77584d509ae277421e84d108a2382460e828f04a50c5603884a50242135c26884510b36022a131ceeb09aa275c4dd82630d0a1c3c17789d884c7048479889c681b333ac0008ce701b233920f5cfc31e1604ec29e818a83ab04143c291aa8303060405841c98686361c0f5814b1e5e33c20c0c523030217542f585511f22160c0e4830f0672)) (q (ReplayFast.packedGroup 6 0x1cc0f19033207a0bfc269805c806f1354007900500aa20140828023004a40f417f84cd03a201cc07a87308047000401b84d5200a003c76581f3023200940f18461098e134c08882fd05d60d1c0ba857900460a8407c83e307fa154428985bd0b8a013434487430bc601b40c6404d8112018c1c14037a00a003c02a84d51d9607cc08c802508c2133426384d31d9e20340268001054a0bf404785510a2616f408888050b8a0a840828073036a3b0c82c83fd006e0b742df85e30e721a043668063858e1a42026c4d5200a003c7678055004a13340e8903d05fe20140828072801f0094049903d004a078c269900509aa01d4406826f1d16133404984c70222003c24c842b07de0a840318492801f2034029804d001e03ec3ac409380ea135426984c0811f03841ef407589aa134c802802504e203a4105822501763c2c039807500020bf40394089921a28ec8128a8080eb40f417f404d85f60132036c98f016a2a02031c0bf00e90096031806d04ba009409b845b01110096012879300c60b92044c08921b501b601287930a2a133428981fd00c61424285846121c602240fb84d5011e134c26380930cd23afc2ff80b7003a423422983af052a4194893806c8127177408a8116811f018c01287930e9a0b92031c0250f26118487180890bba401c26684c709aa023c3a69185041a20cc06081a701920d0c031408f89aa401c26980250f26142c069408981120094230879321c6145412e825e811300942ee84d509a640142f587930df2144c06940258b720aec01290a709aa0494802402585760094044845a804b133415d82b908b60dcc2a9801d098e145c01287571dd6135442b8885112220e440082970f2d022e01083c503762302007c05303a20c0443d800f1b2635ec5d98d9518d2087c1ff898e80db2c345178aaf16260a5c48240698bea3b7434482b1058e25b40fa89cc80c7141c28581fd060213ba030c37506d60ecc1c785690a0e09841dc40058bba0e3c0f785692192001c1b5837504c2001475f825722a202dc22b403f807e2cea02fc4d71a0100fe2508b4a807b0e3433b8283092d004e25580608003004c77585d50bd6000401e803f09a60a4c2b3805f132a25547f8867f1d221df44b3406188821f3202fc5d50bd615b40ec8567007e3bac269829300be133c26484a500c2255c4cd8ff108821a1c38187cc80c309d4139895880bf22744568ff10cfe3a443be889e807f00fc27385d50bd615b42b381d908a212ac220805f00c1015e02b819680c304a41498d1680bf12ac775805f0afa22944a984c70376173c104898880bf017c456839d12b5017e2e183d2807f170c2ea85eb0aa200fc2b681d900be1334031898680bf17542f5856d03b2159c01f8eeb00f222ac047898b134204747f886850c1e105a01fc46f025204842ea85eb1dd615b40ec803f00be254a01fc4a508de10f41b08d171a1a058c8f38ed10276096430b403d8002004c01e84d709a200fc775895900bf18cc8ae403f89aa134403c403d8baa17ac2b684e70002170c2ea85eb0aa2004c0ec803d09ae1354477822d130d00f6009800109ae00f47758953099645fc4c4403d824211bc0ec84ab09ce17542f585511dd60fe421d83611bca1b8c36183c106fe218401e91fd055500f60ec83f909ce11448cd4001802600f477585d50bd624fc0008021126e15442be843f22c2251c1df831b127100062688000807b004c26b80018baa17ac2b685d50bd63bac00081970ace015a000c1d90002226c2ea85eb1dd6017c01f803d12820a4c2528b8709c2086c68f403d83b2175426984cd127e008421d81bb095604fc6cf803d1df900fe02f840d03b2226c2ea85eb1dd6018401f8069128212940b88eb10e5101a623090e5007a125a030c5671d4d017e0ec80010baa17ac775900512820a4c2528b871a1a0ec41cf8d171a22159c21181b701ca09ea000c5d50bd63bac80e816303823c34036889b0aa207643d4807d0e2a01ec0fb808d105202f405d8019002e250414982130276129412a800100c202ac67c81d70cb9004e8b0901d002500fe7e184bf092500b618d80688027004c77585d50bd600fc08c8093005a07dc28b900505ce181402882030f020c2421181b70fba383c5ed83b51c01014606e88d9024222fa016c1190baa17ac2a88eeb005a014414a80ed00be0b9c79e85770b2a1c8c392870505de03cc366405f84824012028c02d023217542f58eeb00be01448028241017604ec01ec10f0079014602f8093005a3c3441d8eeb05ce181402884a501ba2362028c1310baa17ac7c88f0d0aa23bac10185d100a20d0c1878e9d05a211b4087868f0b7a1c3c281852b0a220dfc184405f805a3c34049809c805b04647c8805f067a1ea430b805f1dd6022c2ea80a70f5204642ea85eb1dd60b3c7b4813b005a11b401e83950c0a16f428880d501f606da045c05f011647e42ea85eb054a1ea40498eeb0056128c7d5813b0b06033c0db8faf2176181437686af1256087c614408b9f2204643d4814680bf09c404981190132022c02f807d00f602f400c8246813b046402f408b8132024c7758119243e022a04cc093023217542f58eeb0132029c04581190baa005c03d883b007a0274417403d88da00f4802408b9dfa04ec05d807d01160812053c5bb021e0af406d90e48133) (ReplayFast.packedGroup 6 0x1360658001018e02b456c804d06262aaa026c0ad15b2013402c84d11201016602c85c30372030c781404d809a016605680c71455013605980ad019601940268eeb15b10136032804d019602cc23b8f330ace141c72e883d00b20672032c0a300ca076414f80c322121a9476940c3815a15dc58a40a380ca170c0ec829f223a01340658567076e1cba032c0cb016600840568b0f009a3974799837703e62be42be820100c9013606180b3015a032c0638b0f14562c1458580a31e421b7c37e8eeb009a2b62063d1610195030e26580c7019602cc06181d905ee04a40e886050b46037c72e8f330ace47d40f98ccb045e09142c78459198d037e06380cb0166030c17b83d500421fa44618a1302d2037c0978a22818f032c05980c303b20bdc0568b0f14562c1456c80a3037e020c6e040c38166032c77580cb136e0f540568b0f160a2b640ec80c3120202b451584d715f615f41a440c3815a21c43528771162902ce0658001018602cc0658f3303e62a6450982010aee2b6a061c0c703b20a7c87d40b3819600040568a7115b202cc2698afb0afa039451540b3815a29c456c8b0f03b20a7c20d80b30186132c3e740ad8196000405680ed01e6240c56d80e7155903ce0ec857701da170c3b887230e16155c1ec859520fa08741008a9881db03b40ec40ad81e6148c2e680cb0b0607642ab80ad05ee03b407a81d90aae170c83e84d70e5d03d607980cb0a4617342c181d90aae02b417b84d109ae132c07a40ad83b213445ab84d70e5e1144723907d015a1eaa07acadb15aa2b5c8988ad081e7132c07980b1144e135426b83d5061a288a079c0c70b86132c26a84d701e61cbc8ae40f3960e2bd41868b0081db284c335888c81d70a6c8f940e7a34a19943b140e1a2820082065c0e10196039c267872e81d30a3465740e781c2039c03585bf10a21b3407440e781c216fc0758b1101da29cc02487390d9a1cbc26b890301ba039a076c06b070a1cbc26b84d31206037458340eb80d616fc2bb877101d30e0c39c85cb0092031a073c025160d03962e1829081c328bc55780e513b6038458b40e5962e03944828a2f0b8615dc2fa8689155e47fc58491ed004a29d2072caaf09a22c4c51781d909ae01d457f40e18d8e041a06ec06b093e43d442e40db80423e8c01a40d983e61b3404ac6911e5a0252064c8ef03b101fe03f8020818f031c4fb402d805a027457380030b8e20641c1409d9032285c04e8ae3153a08040f98f32813b25c42ab80d915ce03242918ae50b0615dc04e823b005902764b88a170dae15b4569809d00e2026c2688129065e2e32064c9cf153a25c42ab86d301921c8a02ec0e70832017206cc60d15c900b606c8ae314ca2a74016897081b3033c1788ae6819f159c2e9916c81931a048e78a16816f15fc16b40b59dba16b41c440b394e224045158b05161e42dc56c40ab8afa444a054c943056e02c2030c0610ecd029e45790f5132d02763b6807880bb0174318401180ba004204cc05d0c05024e4d88034811f42ac10a40758afa170c21f80748113170c2b184410532488a043cb49123643d459c4085810a134c04340858bc61ce43408f2d11ce021455c408780d6178c39c86811e5a2b0c2ad8ab0810b048c77682c68107048484a408185b6043c77e4075840244245a987230456165a039c1f309d901b62e085f480c705740a2814f1749017602e80630c56171c02e40638e72018c7838fea80c71ce434a80b11fc220c202ec07300c601b402e811d0fc901760318083010205f4039806d0fca1954039805d00da074c3e3406d80ba01b43df806d00c601740418081037204740bb86550d5636bc3cc406d80c60204042829b048619ec354818480bb01d4036805d00e6020c04380630112211443e808f00f2024c328864d0d1a1ba425c84bb08c6136c2d285ad0baa009424a881102624002049c0750112018c03980991089023e43e8083010e02047ec86f30cae3f9c010408980da018c044871d0cae01cc04780991085023e03680890e361bc404787090106021c25d85a10aee1d22044c06d010e02140448575011f020c04388811fb2133443a40898de61a6c0398083010a3fac044406380ea018c04380850f16023c37787130aea1e42047c06d00c61e1c04180871fb213343c1407580c601d43c8806300da1e1c04382ac80db018c0438085011e01d43c8806d012501d60418087010a01d47ed86530c9a1c4c3498575061620c203ac0730106021440e884b0aee01d2047c08f0139024e0318073010602143bb830b0ef5023e04380850aea1c7434d80630106024c185808f0eed024e0398092811f021c04285750e3a1a6c32b808301020c2c3f081b9011d0276262888a8133020c04081b902f5023e08e817680c701cc26884d709aa023c0318083010a218c00480790afa0c2c2e08f98812720747f087e4811f020c042883f103a15f403acfe30fc9018e03a8083010e02040428fed0d961a4c031808990620c2c42540758106021c042883f10ce15d438e869b0616208a039c00100b901b680d869880c7021c04080851fda3ff42ba405d8ffe170c04380852132225a026c1bf2019005600a87b2806f0b4c01040239eb209c2007c373004640140078055098e13542698025022220140828037009a12648e8404da07a0bfc26684d503a2)))) (q (q (ReplayFast.packedGroup 6 0x1cc254804d01860a1c03581f30442134c007892c818701ac039849f060602ae2bb8996813f135c02981f300e613540438837093e259c2768986810f021c269893f0b8e15f414e408780e6139c32085c7010e02ac49f4087810e135c44d408792820374039c073013e00942698086813f027c03980490e7216fc3b88996813f453403980490e721a4439a4087925a08e2039c073010e16fc26784c500a6000c0f9809f126e226c49f89390afa1b2204fc5bf013e0b0434486330be9021e043807389a2008401a84d700a601cc4c5408780422564455808700f2048c03587da816748d400140ad89260f2c28040a986c2013204ecabf20e2291204bc4c50005019e06a83db00990166250812108e900fe2ee91c90b79003601981f7007e134c4f1806b0b7e003482e403f8bbe0bf426984d5006601342668451007e145c2b7839900b21cf42dd848280b307ec00a8ecb047e14ba01fc45100d601345fe8e45077600cc0f980e100d6119c2e38407070500ce02980330a661a2c2c04033809a01ac2ef90db06be151402980b10066133c257807900ce004a019c06b0b8e178c39c86df0509004e2648002801b12bc026400380260034001903c801b000400940038026000401f809715d600cc50c804d0026016457484ab0006027422080830e46003457640a38b0630a204bc0130ace08ea01fc03f012e250c00980a322c22922051c577053e155c2ca872d0d5a00fc7a58a0a812f00fc058400389aa000a042c555009901be255804c80bb0c4c162403f807e01662688002807f00cc026800309ae00fc59185c313360a7c2b191a2807f000c26a800309ae00cc57b804d0b8606fc2558fef07161bf40418b1880674074009c0330026000c178806b00921ce439f87430d0219bc35684d700a607cc01f8aed0162267414f8daf058e052411a403f8aee004c00184d700a607cc01982f100921cdc748873f0c1e1ce434082c900d6171c1408e350bf2164c02c8f2d007e09e40cf8841063e1a7c02e4059802600cc0548a18807f004c02487390d02000c26b805303e600fc4a18f2d12d100fe009800309ae02a4009805303e6012439c868105823cb42d3919d156100ce009800309ae014c0f9806b007e35b4019403f802601ac79a87371d221cfc30785c7000602c4519861f050217e43dc80208067000c268800309ae2ac400981a5002601ac0af8f3480272b144cf8a4d0006004c594807509a22d2a009c4d70005002621e804c8007002426680130b7e000c037803300a607cc8a682c70faa2c62019c4cf0011000e00180130b8e232451e81b9094e00ca001c0030026183457640178ada08ea009c013009a005c00182e2802f29340018aef123a04740dc85491589004e00b8012806727a44a14013807e004c001810d0066286452681b90b8e12bc2f287390e821214854864f0c2205e40a9819502060212019c03f00b20d7c01985c7095e3fd48fd87390dbe108455c403380b20d7c01f810d00260e5c0018aef02162cec0dc9085010600cc21082af056a18f437381530cae05e40ca808585e6058202cc03f021a004c1cb800300b22bbc0858b3b0372020c31e871e80b312bc01f810d0b8e004c86f81f3072e436a01fc01311922474257801700de43144874017899a0022009c009002e458400188f1002622a4266829f025201bc48784a519f2483c68f4017801213340098009002e264425281350afa133c4c440178252004c08e8009072e000c0388017094a00b40d48ab8802f2e1c023807b00fa20a40b8801701760592009c00912863aec2a88003143223240dc829f040e133c51940098012004c0018a9f14320ac4478803f15de171c42a403f8006004c0048a9f11e228644b9901d1199004e004803f1192282c37583130d463a44009885b1499004e01f88c91416002437586ab0e06232480e8012807f002402c808500120164473803f121e0d242bb891a807f0c4c012803f1171016602c8577012e2b0a02cc5c3037a016436686a510e225a2004c021000600245748919012f0c4c04b408780d603a2042c00311e222a414f90fb11b500fe46485c300061da44784003810e000401f80a300921cec27a84cf0006402c5194003800200fc04384cf00a607cc2e380a300060212043c087000213d4051803f00921ce43b88b48810f02b42738001007e028c024873909ea08e43b8857f0afa028c043802513bd021e0008087007d02b6000803f0b8e028c001823c80df0474090890e807f00fc562891d149a13d408e8f310d1246842678b28807f293456282b1015a093c48e80a3004a2cec3b5899f167647fc34387030caa184433f8e910afa048c5a58883007e44643e681bb096a3bcc0aa8159083211140bf85f900de0c7430540ad933e27b42bf84f50c0e3b6452691cf1589028e00080a301662ca42be8a4d151e0abc48e84f50c0e1ccc76c87050c1e02b40918b3b133e0b040f98b4d05de06349048fd1009a154418840b38002028c48e8a4d015a048c2698b3a815b00040518a8f149a14d45a640a3815a171c05988c9147a028c26780dd0041028e8aa80a28167171c00084f50166028c2b0898905b2402a059c0ad099e01ac2e383830aee021a056c5c700d6134c051401380260132051c05303e60e0c2be8a33195e29e2032c0790242008202cc3131e05) (q (ReplayFast.packedGroup 6 0x18a002c4cd0036009403584d3000a032c08b84f7026600dc2c1804100520fa401d406b86f601ac02a90da80d70dec802405f9b4236742598d6880bb021c09180a68087135c035805d000613547b187490dd2017c021886b006d010e02e84d51ec6017c00180a7005a0c4c02140738262008202ec4d51ec617d435687490d26135c07480b101ce080415891b51e96017412880ec80873c942d2804280bf134400184d509ba01e42e084d701ca00d42be87490d2603fc189802101b60784162820104a2030a021ce9f006d0106076805f01d21b1c058401d80b2170c04b811702ba01cc03b816b099a010c22f801d0b6214641af90bc803b0274020817100ee05ac00e80d303f607f43fa80ad09a2133c04b8117099a010c22f851d006e141409a807300b2170c0ae84f90b0609dc097816f1a2a033474781ab07d2416c17a8ca71a0e0b2c07940ad812e133c0ae8113021213e42c1816e80ef010427c84ff099a05c40698551012e0274268807718e2041405640d382e2010422784cf09a213e406985210a3e0f2c86640d387a23f4c8f085528083027407184cd022a09a411b8097099e13440ae8073022e00dc282858301a615cc02080f4822b038c2668097013a1344267811702ba0a540398ea901a6017c07a85570b2a170483440d3806e04d41f48d1501a60064015812c81c7038c26884cd025202740e581c509f604bc04b40e38a02057402c81f3058e133c26d8097006e045c342867f0e263a440148114813b0574271809d017e05c42248731099a13440948097099e43c407180d120b600dc209824f09ce160c68c8cf1171a05cc687851706d605ac09982271a2a0fa402f417388023ef47a1874a813b05c422484cf0b0605cc2848097026602720b9c4490a3e1a5c1b584350266025a0b8c1170ade02140b54077899e05742c1812f038a00dc039813502de34540d583e9068603a414a8076825f1344267858302ba04bc0b7c135196e34842598d1482d713440ae8583099a04a4691415d899a1344000810c82870dcc409406380c605746ac8143185101361e1804c82cf10e40264165874201320b1c443009905861cf804c82bf0e94026415b875201320acc3b5009901c6038804c82ab12940264153888201320a7c39b009905261dd804c828f158c026413f8962139209ac4b107e504ce25883f4825f12c40b340d9896205aa001c4cb0005032e2638002813f11a400140618bb2068202cc09f098a04d4074812f01963d8c06c8691020600840998059093a013421f813f00c2045c5a9855700a504fe34891ed01a904ce265809e825f131c04fc003013e04bc099409f81963d8c09a80e90006036434890190e9e1c4c3788691006e185404f83051d3104d62678021025e004a099c4cd004104c621f80e8825f00dc26e8577226204bc0748f630196117c26b80590a760362097d13109a603a204ec38d08690036006809c80d300340344043801a010a071c00d01c5045e006818c822b00343704111801a153a087c00d02dd043600686fe821700348e64107801a44ba081c00d100104060068aa281ff003457940f5801a2c82079c00d150103b600689e481d3003451d40e7801a2b7a072c00d165d037e006890c81bb003451040d9801a284206ac00d1409032e0068a44818f00343dd40c3801a27c205bc00d0fb102c60068ab6814f003455f4095801a20d2048c00d1385022600688f6810f0034475407f801a25b202fc00d131d016600688d080a700344a54051801a257a024c00d133100de006803700a22d1a01bc049001e00da028c00d00a62d3c039805080a70034029800300b2249c01b8acf0092003c5a3815b016100de0068acf01620ac42e1805f006e2d3c03986071db213341a982c280e7133c0354037801a017c567805309ce00da02fc00d0162170c026805309a2017c5a790b308821d5484d84d5168d01ae0068d0080b300340588053000613445a784d5168e016426b843f1669014e006805309923402029c00d098e014c058835320e22b3a029c00d098e017c5a38051959e1bec0584049801a02c44f98acf016e26a201bc00d169e000c0268927060e2a5c058815b168e00944f98089135100ce14c829f13a5003600680490e721a04019806b0606134c04a400d8066003400785c70066134c048403380d600cc3488302806700dc0288053006607cc03585770441014e01981f300d6171c05885e30e721a041108caf058e2a24203812309ae2382019c865006501460358f350e7201442df8771229a02c2028c06b010e3cd439f860f0e1e01e401b807300a6014426b861f163a462458f4053950e0f84544405180d63cd439f870f0b0600dc03580730bbe04a417e8d0305ce3cf48c48050806f014c04380490e721a0403582310186029c257849f009a01fc01a8037000a0afc8ff8471123e42fc49040c380921ce402982310d0216fc3b88abd1e7a3cc2053c0490e72014c11890c50c1a3cf2029c0490e721a042df84d701b2014a04ac05303e6025204fc3e91d2e16a42b84087899e014c0f9806b1e6a1ce43408095060501ce04380a700e6003402487390d02027c39d85bf09a6402c4b2409f851a3cb2039c0c3010e027c03940a78186021c04f80c700e701ac03991370aee029a063c0c3010e134c035805303e61e242a640c3810e) (ReplayFast.packedGroup 6 0x1fc027400f800a02fc0178013072a015405d80bd00e602fc0178013072a03ec22680af2292003c04e8091012602640548299003d0156267914900cd004e0228012803f2f9c711815b1c49004e05f80bd0026162400f401380b2004a027c13b0c49012601780bf0092001c1ca4049809203e40788067000a452426b806c809303e40788067000a133c8a4400b8016012460b8165184901260a4815f1ce5005e00b80491075010e01b8912802f1c5c052815b0171004600380c3005200f40568017010e0044014871500ce00142a880ad008621cc094916b018a10bc055827700aa013c26b827113c602dc063c6bf16a5004601480ad010e005c00280108187005c060c0050e0100462888010816f01c40208c1c800300040e640b380021e52019c001006502c60008138800f4584003405b8002016a057c18f000d02b60008666815700042ed40a78002182204ec001129d02660008980812b000432f40938002122a048c00111e9023e00087b6811b0004907408b80023eca044c001064d021e2f58006810b17a400340838bae001a03fc5d5000d01de0008af0805b0004016407580022b72039c001065101b600081d080d7000450e4069800224ea031c001054d0186000897680bf17bc003405d800226aa02bc56d000d013677a808e802f001c80e80051a2e0554001c003009a01e426880370aee2452001c04d00f213440008007000600b42e1802900a6016400b805680b3000417c4057828e425a029c037114d01360008059000600b42e181bf1fde397c38386ad1b5e02aa001c04d00b200040018053005a39541898a0880a7000c02684a11caa001c026901d0942014c18981bf1b3e20a460e80711271014e000893b00e2307478681f70f52026c6468dd31c4e096c4d54003800200a400182df0645000e0008003009a139c029802d037e36ec02b40538002139c6dd84a100ae014c6a94003809a000c02cc03d00dd000e0008119009a000c26e847509e200b438381bf0d5a0ccc5044003800604a202bcd2b1b3e05040a28cc680a704f468b404d8042013401e894102aa014c268889a809b00f40268071053e13440288155183a1ea4713405382da047c0948d16809b001c02985d70be60004016804d0152133c50a404d800224ec0a38071005a055402686c50e56203a029c00105f200a2028c037118d01162b380068087150c1ca404182aa01bc03c403da03a001a006c1470afa003201dc071170d00de0008007006e407401d82c9005a0a7c0a3803f0ace00f402080430012058c0b380451b5e1a9435386810c7e19b4038823304fe133c51883190236047404c8150809305940524045800206e40164043800200b40dc800700024074016829f028e36bc354860f0b310106000802d053e01e40a9806f096d00fe75d8006807b001c80e8147000200b414f81910aee22345a1403b800200dc016829f21f6001c000802d019e2a1c47a888c806f0004016894105261af44b340018002001a014cf91000d00964e2812702c22d8200ecc17182212cc5d540158242020c36a40138be2001a008d1ab235d003e0078011180205647294011829e0584602400f9ca22ffc0ad8e4e801b002484b400b9cda39f40ad8c1e800f001402c801300220174006800b001e00740ae80130022001c04380a703060d7c12281f31acd003e005815d001d004e0088007021a41c2008c0130022005400984d109ae048403c807501e9005600981210091004e268800d800e41c401a800d094202d2008c121014d003e2e1800700d1002e007800b0086022406e85c1000e17d434491ff0201002e00380430016003c02c8037002617042fa868902460b1c39987130cae00541898317012a1dac0c1811b05661dcc2d580450ae20d2c20280110c9219e481685a71fce1f0c76340158b823b542d3876a802700dc04380df0a72004a005c00b001f00b400380a70216012414f81930331002e01b80430b82002c00780870ee21a94275807e801f0404005c00700861704303806d20323b6434d8713001602248ff80dc801700dc3b8875b062617e430c86150bfa169c1f284db23b2055c05940078aee00da002c007000a0bf4003800b001e1334269810f08a233fc00a8bf9029a390a00ac00b1052002c003800f099a134c087845119fe365c0a58e42801f002c00284d50902003c28f85b10a0e015a007c00f00aa04143da400f800e002c17284810a32147c26684610ade17642048061092a46ac2798393018231aa005c4cd200e001423080fd000e045c8038119001e134c00280150b86002c1638ff1012207d40284015820e01cc02980d50aae061a005c007001e134c0838ebc800f000481e8005800a002c0038567041e009400082a709a611840468015099a135423e900508a2074405786f901960464033870d042235341ca884913c6034490d90ad0076017c06b808b00521eda01dc09320e20382014c1f511fd005600280070016159c107846106f60dbc28887d3004e1fe401f8f90800f08ec002c02508c2001400384cd06ee041c1b783730286043c00a85070b6607b41ee81ff020602dc08880c703ea36e200ac10f022e15bc0428b5d16a5001e23080250bba0014891851f01ee14842858507200a032c26a84cd000a17740928015026e001c1078277007a0f3c09f8583034e))) (q (q (ReplayFast.packedGroup 5 0x55400f400b807a148c005802500e2028a009c0090026154401f4013800a004c01680070b8627844e44013800a1ad40164007801200f4003803f008a0a7c009801f80e2007600e808d0f5230a200ece2d0eba2fb200cc29f02a627447f74013807e001402b816902aa13440284007807a0014009805d0afe01a414c803f008a01ac031802d203e1c8474885f709b60554003802a802701a401f804500d6001401f80570a4600b42c1809b00e20554614400b801600fc02b8714801700fc02b8005003e002401f8047001601ec03e801902aa02f414f801319b2048402d802280270874009824718e9004e0118ced008a0852004c0130007001401f8003008a0024016892f132a173407589668013000c1be803f00ae0082001c005003a07cc01e80310066261c00480030f3a02bc12680b2806704840aa8633016900c6002803d007e011426b8053052604a40aa84de804304840aa80b4803b0074009c0050d7e00fc02289470b9a1a4400280570aa23b1c5a984db086e054c0098020803b00fc02b803109a20014029829302aa0b1c34386e5003900c6002803f00ae00c426b84510192000c09080108063001401f80570526023c094806d00823322015c05d00d20a64015402f8e2a00aa00ac1b9002900ae0388bec8053054c0048074804f00dc4724025807a0552011c12100b9007e01c802c803b330404b401b800a00b200bc03312660a6c030400b9f0e420c77b8fd50096002c0184007a3ea07dc003807b003601f405f8395219a147a009c501105200a401f8013099e13442808085003a019c768852d0a22145c2de845d09261bd47b8801704e20df4029829302aa0e2200ec03f010a004c2688501000e0d6404a8394802714042dd85b500be020424a400f805a00dc489888d00a5002e005801900f5002e01f8013001e02fc005802f0106007c1ca862505c200a2005c01d003200bc013800f0766020c01580130eea02fc04485bd017a001400f839505ea07c4243809f0046022c033800b06be13740328034804702f41248271014202ba00ec019005e009c00783b3010600ac0098775017e02242de80bd0b1600141ca8049017607cc0ef85170cd20bd40338063091e04ac077809f01b207e4012818b003a0a4c44d837d0489007e00c802f004e003c1d98083002600ac00f804d20be0794899401f817600ac04b80d9003200140958551017e00bc0098395009202f402784cf1f6214042689149112610dc07780250b16008c0f380c7003b01c400e8c2902aa053c053801e809f121c0248019005600140958616806b00d4010847900f1003e0078013017e00ac01780bb072a) (ReplayFast.packedGroup 3 0x26c060803a800b00fc02280070006170c000800f00ee001400a800d123e135c595400f80de00fc0228007000600040a9800f0036048403880110682114426b80b0801f001c001806f007e154400c4005800a01e2005c00516390026002804280030014004800b0002135c01e800f01361344014801e800300040028007001e00b4091803d0a4604a426f800502aa00b2000c005001200f4007802d0a460004094807102aa2e1c3ae8d1e801f001400e803d00821344002803d02aa148c0078313004d0076004803d00e2148c14f801c803f114405b4015804a01c400a4013805e33e2005c0070006004c291803d0016)) (q (ReplayFast.packedGroup 1 0x1400b800e8007001c001829f001e00fc02280010012001c00185c309ae0034005400f800e000c0908155000a018c009400582aa001c09080050006) (ReplayFast.packedGroup 0 0x3d007e011400080030036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24220 : (runProg 6 (evenMask 217) (s24220,get4 s24220 0) p24220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h55 h56 h63 h64 h76 h84 h90 h93 h107 h108 h110 h114 h117 h120 h127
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24220 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4308 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R Z5322 u90 90),Z922,Z922⟩,⟨Z1937,Z6849,Z1937,Z1937⟩,⟨Z3319,(R Z7611 u55 55),Z3319,Z3319⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4635 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z5462,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 Z2180 110),Z6980,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3564,(R (R Z7845 u55 55) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z392 1),Z4997,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5664,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z7133 u28 28) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3761⟩,⟨⟨Z679,(R Z5133 u84 84),Z679,Z679⟩,⟨Z1771,Z6741,Z1771,Z1771⟩,⟨(R u62 Z2792 62),(R Z7413 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4376 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,(R Z5350 u90 90),Z974,Z974⟩,⟨(R u71 Z2007 71),Z6876,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3373,(R Z7695 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z289,(R Z4908 u84 84),Z289,Z289⟩,⟨Z1203,(R Z5514 u93 93),Z1203,Z1203⟩,⟨(R u12 Z2255 12),Z7044,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3613⟩,⟨⟨(R u12 Z456 12),(R Z5038 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1600 u93 93),Z5715,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7171 u55 55),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3826⟩,⟨⟨(R u71 Z733 71),(R Z5173 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,Z6759,Z1823,Z1823⟩,⟨(R u57 Z2936 57),Z7480,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R Z5377 u90 90),Z1046,Z1046⟩,⟨(R u56 Z2047 56),Z6894,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3437,(R Z7754 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z324 71),(R Z4939 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5559 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2336,Z7073,Z2336,Z2336⟩,Z3653⟩,⟨⟨(R u12 Z550 12),(R (R Z5078 u84 84) u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5772,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2656,Z7243,Z2656,Z2656⟩,Z3863⟩,⟨⟨Z782,Z5217,Z782,Z782⟩,⟨Z1839,(R Z6796 u28 28),Z1839,Z1839⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7513,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4516,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5424 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6928 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3500,(R Z7808 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z341 7),(R Z4962 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,Z5610,Z1375,Z1375⟩,⟨(R u107 Z2428 107),(R Z7097 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3710⟩,⟨⟨Z625,(R (R Z5102 u84 84) u93 93),Z625,Z625⟩,⟨Z1723,Z6715,Z1723,Z1723⟩,⟨(R u56 Z2684 56),(R Z7297 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3885⟩,⟨⟨(R u65 Z843 65),Z5261,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u108 108),Z6822,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z3092 u64 64),(R Z7584 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4329,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,(R (R Z5330 u90 90) u93 93),Z942,Z942⟩,⟨Z1951,Z6856,Z1951,Z1951⟩,⟨Z3326,(R Z7623 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4658 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5469 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2230 107),(R Z6995 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3570⟩,⟨⟨(R u65 Z421 65),Z5007,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5670,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7146,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3784⟩,⟨⟨(R u110 Z693 110),(R Z5140 u84 84),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R Z1790 u43 43),Z6745,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7436,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4384 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R Z5356 u90 90),Z982,Z982⟩,⟨(R u71 Z2016 71),(R (R Z6880 u55 55) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3382,Z7725,Z3382,Z3382⟩⟩,⟨⟨Z295,(R Z4913 u84 84),Z295,Z295⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5525 u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2259,Z7054,Z2259,Z2259⟩,Z3617⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5059 u84 84) u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1604 u127 127),Z5730,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2635 u55 55),(R Z7192 u28 28),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3830⟩,⟨⟨(R u71 Z742 71),(R (R Z5188 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,Z6770,Z1827,Z1827⟩,⟨(R u57 Z2945 57),Z7490,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4452,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5392 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2061,Z6898,Z2061,Z2061⟩,⟨Z3446,(R (R Z7764 u28 28) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z328 71),(R Z4944 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R (R Z5568 u93 93) u117 117),Z1341,Z1341⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7078 u108 108),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3670⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1663 1),(R Z5819 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R (R Z7253 u28 28) u108 108),Z2662,Z2662⟩,Z3873⟩,⟨⟨Z800,(R Z5225 u93 93),Z800,Z800⟩,⟨Z1848,(R Z6802 u108 108),Z1848,Z1848⟩,⟨(R u57 Z3020 57),Z7520,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4214⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4540 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5443,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6936 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3506,(R Z7822 u55 55),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z361 71),(R Z4972 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,Z5625,Z1387,Z1387⟩,⟨Z2459,Z7101,Z2459,Z2459⟩,Z3733⟩,⟨⟨(R Z650 u93 93),(R (R Z5107 u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1738 u50 50),Z6720,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u114 Z2695 114),Z7302,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3966⟩,⟨⟨(R u65 Z851 65),(R Z5273 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z6832,Z1879,Z1879⟩,⟨Z3106,(R Z7589 u28 28),Z3106,Z3106⟩,(R Z4268 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4343,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R (R Z5338 u90 90) u93 93),Z961,Z961⟩,⟨(R Z1973 u118 118),Z6863,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3337,(R Z7632 u55 55),Z3337,Z3337⟩⟩,⟨⟨Z247,Z4668,Z247,Z247⟩,⟨(R u71 Z1174 71),Z5489,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7036 u55 55),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3579⟩,⟨⟨(R u65 Z428 65),Z5014,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,(R Z5689 u117 117),Z1554,Z1554⟩,⟨(R u114 Z2589 114),(R Z7154 u108 108),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3792⟩,⟨⟨(R u7 Z713 7),(R Z5149 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1805 107),Z6750,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2897 56),Z7442,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4407 u93 93) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z992 u28 28),(R Z5363 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2022 71),Z6886,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3388,(R (R Z7737 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z315 7),(R Z4919 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),(R Z5534 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z7060,Z2295,Z2295⟩,Z3633⟩,⟨⟨Z493,(R Z5066 u84 84),Z493,Z493⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5743 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2644,Z7203,Z2644,Z2644⟩,Z3835⟩,⟨⟨(R u71 Z749 71),(R Z5198 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,Z6782,Z1831,Z1831⟩,⟨(R u121 Z2955 121),Z7496,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4470,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z5399 u90 90) u117 117),Z1077,Z1077⟩,⟨(R Z2077 u120 120),Z6905,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3454,(R Z7772 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z332 71),(R Z4950 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1362 u28 28),Z5587,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7083,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3675⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z5090 u84 84),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨(R u65 Z1692 65),(R Z5864 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z7274 u108 108),Z2666,Z2666⟩,Z3877⟩,⟨⟨(R Z807 u76 76),Z5240,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1856,Z6810,Z1856,Z1856⟩,⟨(R u57 Z3033 57),(R Z7548 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4234⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4562,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5449,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2140,(R Z6942 u108 108),Z2140,Z2140⟩,⟨Z3515,(R Z7826 u55 55),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z365 71),Z4983,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1391,Z5633,Z1391,Z1391⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7106 u55 55),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3739⟩,⟨⟨Z654,(R Z5117 u84 84),Z654,Z654⟩,⟨(R u114 Z1750 114),Z6733,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z7322 u28 28),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,(R Z4060 u90 90)⟩,⟨⟨Z859,Z5296,Z859,Z859⟩,⟨(R Z1920 u117 117),(R Z6839 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7593 u28 28) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4362,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R Z5344 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),Z6867,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3352,(R Z7646 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z269,(R Z4716 u117 117),Z269,Z269⟩,⟨(R u56 Z1195 56),(R Z5509 u93 93),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R u107 Z2240 107) u108 108),Z7040,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3594⟩,⟨⟨Z440,Z5029,Z440,Z440⟩,⟨(R u63 Z1563 63),Z5709,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),(R Z7166 u55 55),(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,Z3806⟩,⟨⟨(R u7 Z720 7),(R Z5155 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R Z6754 u28 28),Z1819,Z1819⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R Z7449 u28 28) u108 108),(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4416 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R (R Z5369 u90 90) u117 117),Z1032,Z1032⟩,⟨(R u56 Z2036 56),Z6890,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3427,(R Z7743 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z319 71),Z4929,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5543 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7068,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3645⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1638,(R Z5764 u117 117),Z1638,Z1638⟩,⟨Z2649,(R Z7223 u108 108),Z2649,Z2649⟩,Z3859⟩,⟨⟨(R u12 Z770 12),Z5209,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1835,(R Z6792 u55 55),Z1835,Z1835⟩,⟨(R u121 Z2962 121),Z7507,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4494,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1086,(R (R Z5413 u90 90) u117 117),Z1086,Z1086⟩,⟨(R Z2081 u120 120),(R Z6922 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3472,Z7798,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z336 7),Z4956,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,Z5593,Z1369,Z1369⟩,⟨(R u110 Z2396 110),(R Z7091 u108 108),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3691⟩,⟨⟨Z602,(R Z5095 u84 84),Z602,Z602⟩,⟨(R u65 Z1700 65),(R Z6669 u55 55),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,(R (R Z7289 u55 55) u108 108),Z2674,Z2674⟩,Z3881⟩,⟨⟨(R u1 Z817 1),(R Z5254 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1865 u108 108),Z6816,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7566 u55 55),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4248⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4582,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),Z5456,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2161 u46 46),(R Z6961 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3524,(R Z7838 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z369 71),Z4991,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5656,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u110 Z2482 110),(R Z7124 u108 108),(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3757⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5127 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u114 Z1757 114),Z6737,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u62 Z2780 62),Z7400,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4068 u93 93)⟩,⟨⟨(R Z887 u50 50),(R Z5316 u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1924,(R Z6843 u28 28),Z1924,Z1924⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7601 u108 108),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,(R Z4296 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4314 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,(R (R Z5323 u90 90) u117 117),Z926,Z926⟩,⟨(R Z1945 u46 46),Z6850,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3322,Z7613,Z3322,Z3322⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4641,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z5465,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6988 u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3566,(R Z7848 u55 55),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z398 1),(R Z4998 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1458,Z5665,Z1458,Z1458⟩,⟨Z2507,(R (R Z7136 u28 28) u55 55),Z2507,Z2507⟩,Z3762⟩,⟨⟨(R u110 Z682 110),(R (R Z5134 u84 84) u117 117),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R Z1787 u43 43),Z6742,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7419 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4379 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z5352 u90 90),Z976,Z976⟩,⟨(R u71 Z2010 71),(R Z6877 u55 55),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3375,Z7705,Z3375,Z3375⟩⟩,⟨⟨Z290,(R Z4909 u84 84),Z290,Z290⟩,⟨Z1210,(R Z5519 u93 93),Z1210,Z1210⟩,⟨Z2256,Z7046,Z2256,Z2256⟩,Z3614⟩,⟨⟨Z459,Z5040,Z459,Z459⟩,⟨(R (R Z1601 u93 93) u127 127),Z5725,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2613,(R Z7172 u55 55),Z2613,Z2613⟩,Z3827⟩,⟨⟨(R u71 Z736 71),(R (R Z5174 u84 84) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1824,(R Z6760 u108 108),Z1824,Z1824⟩,⟨(R u57 Z2939 57),(R (R Z7485 u55 55) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4439,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R (R Z5378 u90 90) u117 117),Z1049,Z1049⟩,⟨(R u56 Z2049 56),Z6895,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3441,(R (R Z7759 u28 28) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z325 71),(R Z4940 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5562 u93 93) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),Z7074,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3656⟩,⟨⟨(R u12 Z551 12),(R (R Z5080 u84 84) u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5779 u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2658,(R Z7244 u108 108),Z2658,Z2658⟩,Z3864⟩,⟨⟨Z787,Z5220,Z787,Z787⟩,⟨Z1844,Z6797,Z1844,Z1844⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7515,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4527,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5432,Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z6932,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3501,Z7810,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z342 7),(R Z4968 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,Z5612,Z1376,Z1376⟩,⟨(R u107 Z2432 107),Z7098,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3712⟩,⟨⟨(R Z646 u93 93),(R (R Z5103 u84 84) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1734,Z6716,Z1734,Z1734⟩,⟨(R u56 Z2685 56),Z7298,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3886⟩,⟨⟨(R u65 Z845 65),(R Z5264 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1870 u108 108),(R Z6829 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7586,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4332,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R (R Z5332 u90 90) u93 93),Z943,Z943⟩,⟨(R u110 Z1961 110),Z6858,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3328,(R Z7626 u55 55),Z3328,Z3328⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),Z5483,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2232 107),(R Z6996 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3572⟩,⟨⟨(R u65 Z422 65),(R Z5008 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5682,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7147,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3786⟩,⟨⟨(R Z699 u94 94),(R Z5141 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1791 u43 43),Z6746,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7437,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4392 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R Z5358 u90 90),Z983,Z983⟩,⟨(R u71 Z2018 71),(R Z6883 u55 55),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3384,(R Z7728 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z296,(R Z4914 u84 84),Z296,Z296⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5527 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u12 Z2260 12),Z7055,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3618⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5061 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5733,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2637,Z7197,Z2637,Z2637⟩,Z3831⟩,⟨⟨(R u71 Z745 71),(R Z5195 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1828,Z6772,Z1828,Z1828⟩,⟨(R u57 Z2946 57),(R Z7491 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4455 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5393 u90 90) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2067,Z6899,Z2067,Z2067⟩,⟨Z3447,(R (R (R Z7765 u28 28) u55 55) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z329 71),(R Z4945 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1353,(R Z5570 u93 93),Z1353,Z1353⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7080,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3671⟩,⟨⟨(R u12 Z559 12),(R (R Z5086 u84 84) u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u1 Z1666 1),Z5821,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,(R Z7255 u28 28),Z2663,Z2663⟩,Z3874⟩,⟨⟨Z804,(R Z5228 u93 93),Z804,Z804⟩,⟨Z1850,Z6804,Z1850,Z1850⟩,⟨(R u57 Z3022 57),(R (R Z7527 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4216⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4546,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1125 u118 118),Z5444,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6937,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3509,(R Z7823 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z362 71),(R Z4977 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1388,Z5627,Z1388,Z1388⟩,⟨Z2461,Z7102,Z2461,Z2461⟩,Z3735⟩,⟨⟨(R Z651 u93 93),(R (R Z5108 u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u114 Z1741 114),Z6722,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2700,(R Z7303 u108 108),Z2700,Z2700⟩,(R Z4052 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5275,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z6834,Z1885,Z1885⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7590 u28 28),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩,(R Z4270 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z5340 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z6864,Z1977,Z1977⟩,⟨Z3339,Z7637,Z3339,Z3339⟩⟩,⟨⟨Z265,Z4702,Z265,Z265⟩,⟨(R u71 Z1175 71),(R Z5490 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 Z2237 107) u108 108),Z7037,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3589⟩,⟨⟨(R u65 Z430 65),Z5016,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1557 63),Z5691,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u114 Z2590 114),Z7158,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3801⟩,⟨⟨(R u7 Z714 7),(R Z5150 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1808 107),Z6751,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),(R Z7445 u28 28),(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4408 u93 93) u117 117),Z35,Z35⟩,⟨(R Z995 u28 28),(R Z5365 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2023 71),Z6887,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3390,(R (R Z7740 u28 28) u55 55),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z316 7),(R Z4921 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1244 57),(R Z5535 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2310,Z7061,Z2310,Z2310⟩,Z3635⟩,⟨⟨(R u12 Z499 12),(R Z5068 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5745,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z7204,Z2645,Z2645⟩,Z3839⟩,⟨⟨(R u71 Z751 71),(R Z5201 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1832,(R Z6783 u28 28),Z1832,Z1832⟩,⟨(R u121 Z2956 121),(R Z7497 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4474,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5401 u90 90),Z1079,Z1079⟩,⟨Z2078,Z6906,Z2078,Z2078⟩,⟨Z3455,(R Z7778 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z333 71),(R Z4952 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),Z5588,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7084,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3677⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5091 u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1694 65),Z6245,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2671 56),(R Z7283 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3878⟩,⟨⟨(R Z809 u76 76),Z5242,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1857,Z6811,Z1857,Z1857⟩,⟨(R u121 Z3046 121),(R Z7557 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4238 u117 117)⟩⟩,⟨⟨⟨Z164,Z4564,Z164,Z164⟩,⟨Z1129,(R Z5450 u117 117),Z1129,Z1129⟩,⟨Z2151,Z6954,Z2151,Z2151⟩,⟨Z3519,(R Z7827 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z366 71),Z4986,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,Z5636,Z1392,Z1392⟩,⟨(R (R Z2477 u46 46) u64 64),Z7107,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3741⟩,⟨⟨Z657,(R Z5119 u84 84),Z657,Z657⟩,⟨(R u114 Z1752 114),Z6734,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z7333 u28 28),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,Z4064⟩,⟨⟨Z864,(R Z5308 u117 117),Z864,Z864⟩,⟨(R Z1921 u117 117),(R Z6840 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z7594 u28 28),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩,(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4364,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z5345 u90 90),Z969,Z969⟩,⟨(R u7 Z1990 7),(R Z6868 u55 55),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3353,(R Z7683 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z270,(R (R Z4905 u84 84) u90 90),Z270,Z270⟩,⟨(R u56 Z1197 56),(R Z5510 u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2241 107),Z7041,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3596⟩,⟨⟨Z446,(R Z5032 u117 117),Z446,Z446⟩,⟨(R u63 Z1566 63),Z5710,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R Z7167 u108 108),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3808⟩,⟨⟨(R u7 Z722 7),(R Z5165 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,Z6755,Z1820,Z1820⟩,⟨(R (R u56 Z2904 56) u64 64),(R (R Z7452 u28 28) u55 55),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4422,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5371 u90 90),Z1038,Z1038⟩,⟨Z2041,(R Z6891 u28 28),Z2041,Z2041⟩,⟨Z3428,(R (R Z7747 u28 28) u55 55),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z320 71),Z4930,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5544 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7069,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3647⟩,⟨⟨(R Z540 u76 76),(R (R Z5075 u84 84) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1640,Z5766,Z1640,Z1640⟩,⟨Z2651,Z7227,Z2651,Z2651⟩,Z3860⟩,⟨⟨(R u12 Z771 12),Z5210,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1836,Z6793,Z1836,Z1836⟩,⟨(R u121 Z2963 121),(R Z7508 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z88,Z4506,Z88,Z88⟩,⟨Z1088,(R Z5419 u93 93),Z1088,Z1088⟩,⟨(R Z2082 u120 120),Z6923,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3489,(R Z7799 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z337 7),Z4958,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R Z5594 u117 117),Z1370,Z1370⟩,⟨Z2401,Z7092,Z2401,Z2401⟩,Z3696⟩,⟨⟨Z609,(R Z5097 u84 84),Z609,Z609⟩,⟨(R u65 Z1701 65),(R Z6673 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2675,(R Z7292 u55 55),Z2675,Z2675⟩,Z3882⟩,⟨⟨(R u1 Z823 1),Z5256,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1866 u108 108),(R Z6817 u55 55),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z3059 121),(R Z7568 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4584,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z5457,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u46 46),(R Z6972 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3531,(R Z7842 u55 55),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z370 71),Z4992,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5658,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u110 Z2484 110),(R Z7128 u28 28),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3758⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5128 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u114 Z1758 114),(R Z6738 u28 28),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u62 Z2781 62),(R Z7401 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4071⟩,⟨⟨(R u114 Z897 114),(R Z5317 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1925,(R (R Z6844 u28 28) u108 108),Z1925,Z1925⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7605,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4316 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R Z5325 u90 90),Z938,Z938⟩,⟨(R Z1948 u46 46),(R Z6852 u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3323,(R Z7614 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4644,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z5466,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2226 107),Z6990,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3568,(R (R Z7851 u55 55) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z415 65),Z5000,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5667,Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z7141 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3763⟩,⟨⟨Z689,(R Z5136 u84 84),Z689,Z689⟩,⟨Z1788,Z6743,Z1788,Z1788⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7421,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4380 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,(R Z5353 u90 90),Z977,Z977⟩,⟨(R u71 Z2012 71),(R Z6878 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3378,(R Z7708 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z293,(R Z4910 u84 84),Z293,Z293⟩,⟨Z1222,(R Z5521 u93 93),Z1222,Z1222⟩,⟨(R u12 Z2257 12),(R Z7049 u108 108),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3615⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5049,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5727,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2623,(R Z7178 u28 28),Z2623,Z2623⟩,Z3828⟩,⟨⟨(R u71 Z739 71),(R Z5176 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,(R Z6763 u55 55),Z1825,Z1825⟩,⟨(R u57 Z2940 57),(R Z7488 u55 55),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4443,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1050,(R Z5380 u90 90),Z1050,Z1050⟩,⟨(R u56 Z2050 56),Z6896,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3443,(R Z7761 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z326 71),(R Z4941 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1312 u28 28),(R Z5564 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7075,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3658⟩,⟨⟨(R u12 Z553 12),(R (R Z5081 u84 84) u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1657 u128 128),Z5781,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2660,(R Z7248 u28 28),Z2660,Z2660⟩,Z3866⟩,⟨⟨Z794,(R Z5222 u93 93),Z794,Z794⟩,⟨Z1845,Z6799,Z1845,Z1845⟩,⟨Z3018,Z7517,Z3018,Z3018⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4528,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,Z5433,Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6933,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3503,(R Z7812 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z343 7),(R Z4969 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,(R Z5613 u117 117),Z1381,Z1381⟩,⟨(R Z2451 u127 127),Z7099,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3713⟩,⟨⟨Z647,(R (R Z5104 u84 84) u93 93),Z647,Z647⟩,⟨(R Z1735 u50 50),Z6717,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2686,Z7299,Z2686,Z2686⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z6830,Z1871,Z1871⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7587 u55 55),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4340,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,(R (R Z5333 u90 90) u93 93),Z954,Z954⟩,⟨Z1963,(R Z6859 u108 108),Z1963,Z1963⟩,⟨Z3333,(R Z7628 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4660 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5484 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2233 107),(R Z7027 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3575⟩,⟨⟨(R u65 Z424 65),Z5010,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5685,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z7148 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3787⟩,⟨⟨Z705,(R (R Z5144 u84 84) u117 117),Z705,Z705⟩,⟨(R u107 Z1796 107),(R Z6747 u55 55),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7439,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4396 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R (R Z5359 u90 90) u117 117),Z986,Z986⟩,⟨(R u71 Z2019 71),Z6884,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3385,(R (R Z7729 u55 55) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z297,(R Z4916 u84 84),Z297,Z297⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5528 u93 93) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2261 12),(R Z7058 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3619⟩,⟨⟨(R Z491 u90 90),(R Z5062 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1606,(R Z5734 u117 117),Z1606,Z1606⟩,⟨Z2640,(R Z7198 u108 108),Z2640,Z2640⟩,Z3832⟩,⟨⟨(R u71 Z746 71),(R Z5196 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,Z6779,Z1829,Z1829⟩,⟨(R u57 Z2947 57),Z7492,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4462,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5395 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2071,(R Z6900 u55 55),Z2071,Z2071⟩,⟨Z3451,(R (R Z7768 u28 28) u55 55),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z330 71),(R Z4947 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z5579 u93 93),Z1358,Z1358⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7081 u55 55),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3672⟩,⟨⟨(R u12 Z561 12),(R (R Z5088 u84 84) u93 93),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1672 1),(R Z5833 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2664,(R Z7261 u108 108),Z2664,Z2664⟩,Z3875⟩,⟨⟨(R Z805 u76 76),(R Z5233 u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1851,Z6807,Z1851,Z1851⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7529 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4224⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨(R (R Z1126 u94 94) u118 118),Z5446,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6938,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3510,Z7824,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z363 71),Z4979,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,(R Z5628 u117 117),Z1389,Z1389⟩,⟨Z2463,(R Z7103 u108 108),Z2463,Z2463⟩,Z3737⟩,⟨⟨Z652,(R (R Z5113 u84 84) u93 93),Z652,Z652⟩,⟨(R u114 Z1744 114),Z6731,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2706 114),Z7308,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z4056⟩,⟨⟨(R u65 Z854 65),Z5290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z6835 u108 108),Z1893,Z1893⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7591 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4352,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z5341 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R Z6865 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3341,(R Z7639 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z267,Z4704,Z267,Z267⟩,⟨Z1182,(R Z5499 u117 117),Z1182,Z1182⟩,⟨(R (R u107 Z2238 107) u108 108),Z7038,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3591⟩,⟨⟨(R u65 Z431 65),(R Z5017 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1560 63),(R Z5698 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u114 Z2596 114),(R Z7162 u55 55),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3803⟩,⟨⟨(R u7 Z716 7),(R Z5152 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,Z6752,Z1814,Z1814⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),(R Z7447 u28 28),(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4413 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z996 u28 28),(R Z5366 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2024,Z6888,Z2024,Z2024⟩,⟨Z3424,(R Z7741 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z317 7),Z4924,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),(R (R Z5538 u93 93) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7064 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3642⟩,⟨⟨(R Z519 u43 43),(R (R Z5069 u84 84) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5748 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z7216,Z2646,Z2646⟩,Z3854⟩,⟨⟨Z758,(R (R Z5204 u90 90) u117 117),Z758,Z758⟩,⟨Z1833,(R Z6789 u108 108),Z1833,Z1833⟩,⟨(R u121 Z2957 121),Z7499,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4486,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R (R Z5408 u90 90) u117 117),Z1082,Z1082⟩,⟨(R Z2079 u120 120),Z6918,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3456,(R Z7787 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z334,Z4954,Z334,Z334⟩,⟨(R Z1364 u28 28),Z5590,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7086,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3689⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5092 u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1695 65),Z6525,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2672 56),(R Z7287 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3879⟩,⟨⟨(R Z810 u76 76),Z5247,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1860,Z6813,Z1860,Z1860⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7562 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4575 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z5452,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u46 46),(R Z6955 u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3521,(R Z7828 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z367 71),(R Z4987 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1393,Z5653,Z1393,Z1393⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7108 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3754⟩,⟨⟨Z663,(R Z5120 u84 84),Z663,Z663⟩,⟨(R u114 Z1754 114),Z6735,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z7393 u108 108),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,(R Z4066 u93 93)⟩,⟨⟨Z875,(R (R Z5313 u90 90) u93 93),Z875,Z875⟩,⟨(R Z1922 u117 117),(R Z6841 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7595 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4371 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,(R Z5347 u90 90),Z971,Z971⟩,⟨(R u7 Z1992 7),(R Z6874 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3359,(R Z7691 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z271,(R Z4906 u84 84),Z271,Z271⟩,⟨(R u56 Z1198 56),(R Z5511 u93 93),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2253,Z7042,Z2253,Z2253⟩,Z3610⟩,⟨⟨(R u12 Z452 12),Z5034,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u63 Z1568 63),Z5712,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7168 u108 108),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3809⟩,⟨⟨(R u7 Z723 7),(R (R Z5168 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z6756,Z1821,Z1821⟩,⟨(R u57 Z2933 57),Z7474,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4424,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,(R Z5374 u90 90),Z1041,Z1041⟩,⟨(R u56 Z2042 56),Z6892,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3433,(R Z7749 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z321 71),Z4932,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5547 u93 93) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u110 Z2323 110),Z7071,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3649⟩,⟨⟨(R u12 Z547 12),(R (R Z5076 u84 84) u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1649,Z5769,Z1649,Z1649⟩,⟨Z2652,Z7240,Z2652,Z2652⟩,Z3861⟩,⟨⟨Z774,Z5212,Z774,Z774⟩,⟨Z1837,Z6794,Z1837,Z1837⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7510,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4508,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1095,(R Z5420 u93 93),Z1095,Z1095⟩,⟨Z2083,Z6924,Z2083,Z2083⟩,⟨Z3491,Z7800,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z338 7),Z4959,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,Z5601,Z1372,Z1372⟩,⟨(R u63 Z2404 63),(R Z7094 u55 55),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3707⟩,⟨⟨Z620,(R (R Z5098 u84 84) u117 117),Z620,Z620⟩,⟨(R u65 Z1704 65),Z6681,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2676,Z7293,Z2676,Z2676⟩,Z3883⟩,⟨⟨(R u1 Z828 1),Z5258,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1867,Z6818,Z1867,Z1867⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7578 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4623,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5459,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z2167 110),Z6976,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3547,(R Z7843 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z386,Z4994,Z386,Z386⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5659 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2489,(R Z7131 u28 28),Z2489,Z2489⟩,Z3759⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5130 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1760,Z6739,Z1760,Z1760⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7407 u108 108),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4074⟩,⟨⟨(R u114 Z909 114),(R Z5319 u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1928,(R Z6846 u28 28),Z1928,Z1928⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z7607,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩,(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4322,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R (R Z5328 u90 90) u93 93),Z940,Z940⟩,⟨(R Z1950 u46 46),(R Z6855 u55 55),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3325,(R Z7622 u55 55),Z3325,Z3325⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4654,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),Z5468,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2228 107),(R Z6993 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3569⟩,⟨⟨(R u65 Z418 65),Z5005,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5668 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7144 u55 55),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3764⟩,⟨⟨(R u110 Z691 110),(R Z5138 u84 84),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R Z1789 u43 43),(R Z6744 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7422 u55 55),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4382 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,(R Z5355 u90 90),Z980,Z980⟩,⟨(R u71 Z2013 71),(R Z6879 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3380,(R Z7723 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z294,(R Z4911 u84 84),Z294,Z294⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5522 u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u12 Z2258 12),(R Z7052 u55 55),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3616⟩,⟨⟨(R Z488 u76 76),(R Z5052 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5728 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2634 u55 55),Z7191,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3829⟩,⟨⟨(R u71 Z740 71),(R (R Z5183 u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1826,Z6764,Z1826,Z1826⟩,⟨(R u57 Z2941 57),Z7489,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4450,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u117 117),(R Z5390 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2052,(R Z6897 u108 108),Z2052,Z2052⟩,⟨Z3445,(R (R Z7762 u28 28) u55 55),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z327 71),(R Z4942 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5567 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7077,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3663⟩,⟨⟨(R u12 Z555 12),(R (R Z5083 u84 84) u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5784 u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2661,(R Z7251 u28 28),Z2661,Z2661⟩,Z3868⟩,⟨⟨Z798,(R Z5223 u93 93),Z798,Z798⟩,⟨Z1847,Z6801,Z1847,Z1847⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7518 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5439 u117 117),Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6935,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3505,(R Z7813 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z344 7),(R Z4971 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z5615,Z1384,Z1384⟩,⟨Z2454,Z7100,Z2454,Z2454⟩,Z3715⟩,⟨⟨(R Z649 u93 93),(R (R Z5105 u84 84) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1736 u50 50),Z6719,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2694 114),Z7300,(R u114 Z2694 114),(R u114 Z2694 114)⟩,(R Z3918 u93 93)⟩,⟨⟨(R u65 Z849 65),Z5270,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,Z6831,Z1874,Z1874⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7588 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4342,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R (R (R Z5336 u90 90) u93 93) u117 117),Z958,Z958⟩,⟨(R u110 Z1968 110),Z6861,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3335,(R (R Z7629 u55 55) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4666,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z5486,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2234 107),(R Z7032 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3577⟩,⟨⟨(R u65 Z427 65),Z5013,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z5688,Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R Z7151 u55 55),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R u7 Z707 7),(R Z5146 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1799 107),Z6749,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2890 56),(R Z7440 u108 108),(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4404 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,(R Z5361 u90 90),Z989,Z989⟩,⟨(R u71 Z2021 71),Z6885,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3386,(R Z7735 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z298,(R (R Z4917 u84 84) u117 117),Z298,Z298⟩,⟨(R u57 Z1239 57),(R Z5530 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2262 12),Z7059,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3620⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5063 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1614,Z5736,Z1614,Z1614⟩,⟨Z2642,(R Z7201 u55 55),Z2642,Z2642⟩,Z3833⟩,⟨⟨(R u71 Z748 71),(R Z5197 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1830,Z6780,Z1830,Z1830⟩,⟨(R (R u57 Z2948 57) u61 61),Z7494,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4464,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5398 u90 90),Z1076,Z1076⟩,⟨Z2074,Z6903,Z2074,Z2074⟩,⟨Z3452,Z7769,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4948 u90 90) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1360,(R (R Z5582 u93 93) u117 117),Z1360,Z1360⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7082,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3674⟩,⟨⟨(R u12 Z564 12),(R Z5089 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1689 65),(R Z5848 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z7273,Z2665,Z2665⟩,Z3876⟩,⟨⟨(R Z806 u76 76),Z5237,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1854,(R Z6808 u28 28),Z1854,Z1854⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7547,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4228⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4560,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5447,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2136,Z6939,Z2136,Z2136⟩,⟨Z3512,Z7825,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z364 71),Z4981,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,Z5630,Z1390,Z1390⟩,⟨Z2472,Z7104,Z2472,Z2472⟩,Z3738⟩,⟨⟨Z653,(R Z5115 u84 84),Z653,Z653⟩,⟨(R u114 Z1746 114),Z6732,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7309,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4058 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5294 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z6837,Z1919,Z1919⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7592 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4356 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z5342 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),Z6866,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3351,Z7641,Z3351,Z3351⟩⟩,⟨⟨Z268,(R Z4715 u117 117),Z268,Z268⟩,⟨Z1193,(R Z5504 u117 117),Z1193,Z1193⟩,⟨(R (R u107 Z2239 107) u108 108),Z7039,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3593⟩,⟨⟨Z436,Z5019,Z436,Z436⟩,⟨(R u63 Z1562 63),(R Z5703 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u114 Z2602 114),(R Z7163 u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3805⟩,⟨⟨(R u7 Z719 7),(R (R Z5153 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z6753,Z1818,Z1818⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z7448 u28 28),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4414 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5368 u90 90),Z1023,Z1023⟩,⟨Z2030,Z6889,Z2030,Z2030⟩,⟨Z3425,(R Z7742 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z318 71),Z4927,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z5540 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7067 u55 55),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3644⟩,⟨⟨(R u107 Z535 107),(R (R Z5073 u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1637,Z5763,Z1637,Z1637⟩,⟨Z2647,(R Z7217 u28 28),Z2647,Z2647⟩,Z3858⟩,⟨⟨(R u12 Z769 12),(R Z5208 u93 93),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1834,Z6791,Z1834,Z1834⟩,⟨(R u121 Z2961 121),Z7503,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4488,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1083,(R Z5410 u90 90),Z1083,Z1083⟩,⟨(R Z2080 u120 120),Z6919,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3458,(R Z7792 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z335 7),Z4955,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),Z5591,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7090,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3690⟩,⟨⟨Z599,(R Z5094 u84 84),Z599,Z599⟩,⟨(R u65 Z1698 65),(R (R Z6565 u28 28) u55 55),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2673 56),(R Z7288 u108 108),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3880⟩,⟨⟨(R u1 Z814 1),Z5248,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1863,(R Z6814 u108 108),Z1863,Z1863⟩,⟨(R u121 Z3048 121),(R (R Z7563 u55 55) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4246⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4576 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),Z5454,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u46 46),Z6957,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3522,(R Z7832 u55 55),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z368 71),Z4989,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1427,Z5655,Z1427,Z1427⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7118 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3756⟩,⟨⟨(R Z673 u30 30),(R Z5122 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u114 Z1755 114),Z6736,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7398,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4067 u93 93)⟩,⟨⟨Z885,(R Z5315 u90 90),Z885,Z885⟩,⟨(R Z1923 u117 117),(R Z6842 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z7596 u28 28) u55 55),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩,(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4374 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R (R Z5348 u90 90) u117 117),Z973,Z973⟩,⟨(R u7 Z1995 7),Z6875,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3372,(R (R Z7693 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z287,(R (R Z4907 u84 84) u93 93),Z287,Z287⟩,⟨(R u56 Z1200 56),(R Z5513 u93 93),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2254,(R Z7043 u28 28),Z2254,Z2254⟩,Z3611⟩,⟨⟨(R u12 Z453 12),Z5037,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1574,(R Z5713 u117 117),Z1574,Z1574⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R Z7169 u55 55) u108 108),(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3823⟩,⟨⟨(R u7 Z725 7),(R Z5170 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,Z6757,Z1822,Z1822⟩,⟨(R u57 Z2935 57),(R Z7479 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4427,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R Z5375 u90 90),Z1044,Z1044⟩,⟨(R u56 Z2044 56),Z6893,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3434,(R (R Z7753 u28 28) u55 55),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z322 71),(R Z4937 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1296,(R Z5549 u93 93),Z1296,Z1296⟩,⟨Z2334,(R Z7072 u28 28),Z2334,Z2334⟩,Z3651⟩,⟨⟨(R u12 Z548 12),(R (R Z5077 u84 84) u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5770 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2655,Z7241,Z2655,Z2655⟩,Z3862⟩,⟨⟨(R u12 Z777 12),Z5215,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1838,Z6795,Z1838,Z1838⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4514,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5421 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),Z6925,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3498,Z7801,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z340 7),Z4961,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,Z5606,Z1373,Z1373⟩,⟨(R Z2423 u43 43),Z7096,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3708⟩,⟨⟨Z621,(R Z5100 u84 84),Z621,Z621⟩,⟨Z1712,Z6713,Z1712,Z1712⟩,⟨(R u56 Z2683 56),Z7294,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3884⟩,⟨⟨(R u65 Z840 65),Z5260,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u108 108),Z6820,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3071,Z7581,Z3071,Z3071⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨Z194,Z4624,Z194,Z194⟩,⟨(R u7 Z1146 7),(R Z5460 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z6978 u108 108),Z2171,Z2171⟩,⟨Z3563,(R Z7844 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z387,Z4995,Z387,Z387⟩,⟨(R (R Z1445 u76 76) u84 84),Z5661,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u110 Z2495 110),(R Z7132 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3760⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5131 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1765,Z6740,Z1765,Z1765⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7412,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4076⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5320 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,Z6848,Z1931,Z1931⟩,⟨Z3318,(R Z7608 u108 108),Z3318,Z3318⟩,(R Z4307 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24220 ok24220)
