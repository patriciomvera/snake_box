import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1106006) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 8486457122796149047324) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 1117012562409242714) (lf 7449731143) (lf 7449731143)) (node (lf 1657385143260282928) (lf 7305631306099873546252) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 81000834017453136398098442) (lf 119852807749643) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 1116987273641639980) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930389) (lf 137998776270870) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056413) (lf 828753600967917590) (lf 2056413) (lf 2056413))) (node (node (lf 1243008891726479364) (lf 119858310889516) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 137451504287898) (lf 8043735281518988918842) (lf 137451504287898) (lf 137451504287898)) (node (lf 123160269275294) (lf 1130525565817438282) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260715) (lf 891813892295540772) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 15435874390) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 109958277021768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 792726996127137800) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539301) (lf 15570763856) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335429) (lf 819740897712504843) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1026906484061798428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 137998641561608) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 7453277316283856453644) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 1008918473160097803) (lf 1187979) (lf 1187979)) (node (lf 11879694508) (lf 837769592020877366) (lf 11879694508) (lf 11879694508)) (node (lf 12765570287955624935450) (lf 1130496975696117792) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3350935) (lf 828753601236353050) (lf 3350935) (lf 3350935))) (node (node (lf 86871553228934) (lf 136351656640566) (lf 86871553228934) (lf 86871553228934)) (node (lf 483383) (lf 954873077803057216) (lf 483383) (lf 483383)) (node (lf 141302345490593) (lf 127552744161288) (lf 141302345490593) (lf 141302345490593)) (node (lf 3547567) (lf 8781442903887011250214) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 16643981418) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 1035940071327055948) (lf 14564270279) (lf 14564270279)) (node (lf 136355080093924) (lf 15570763784) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359091) (lf 130857453862992) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 94562295316487) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350181) (lf 837764095804915756) (lf 33538393350181) (lf 33538393350181)) (node (lf 12544308438262509879316) (lf 138004682096648) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986798679) (lf 5682272796012252938260) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 1026940568519524363) (lf 1140957193) (lf 1140957193)) (node (lf 12013838485) (lf 7822338321638029361206) (lf 12013838485) (lf 12013838485)) (node (lf 6510321749) (lf 138001058676774) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 8191246166121964421146) (lf 3244303) (lf 3244303))) (node (node (lf 120409073901723) (lf 14630469696) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 116555346772032) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 747680004065902600) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 1044957170481479718) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 116555346788436) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742797) (lf 5682263784414951669772) (lf 7315742797) (lf 7315742797)) (lf 3441021))) (node (node (node (lf 4899086345) (lf 102258876825611) (lf 4899086345) (lf 4899086345)) (node (lf 1062946280693907620) (lf 8043699245025388494892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 1130496974890811412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185273) (lf 891794095449096212) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812127763) (lf 112160655638556) (lf 1812127763) (lf 1812127763)) (node (lf 828762948696850582) (lf 1026920777712959542) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1826911) (lf 1130512369932877872) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1044943975939096608) (lf 3375389) (lf 3375389))) (node (node (lf 33537050976269) (lf 13690912844) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369674957) (lf 125351439925312) (lf 15369674957) (lf 15369674957)) (node (lf 65428391780423) (lf 765702099425329160) (lf 65428391780423) (lf 65428391780423)) (node (lf 3473755) (lf 1044943977012838448) (lf 3473755) (lf 3473755))) (node (node (lf 6778363941) (lf 85769021030428) (lf 6778363941) (lf 6778363941)) (node (lf 14832738507) (lf 119853881704534) (lf 14832738507) (lf 14832738507)) (node (lf 7449927727) (lf 6272568601973985820684) (lf 7449927727) (lf 7449927727)) (lf 11543830572)))) (node (node (node (node (lf 548869) (lf 14630838362) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 1026906483659030556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 1035953265735155812) (lf 16040714443) (lf 16040714443)) (node (lf 958563) (lf 7305658327697637818380) (lf 958563) (lf 958563))) (node (node (lf 112711552966797) (lf 125351036977163) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 9150566939844758159404) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 1130493676758532122) (lf 136354476007636) (lf 136354476007636)) (node (lf 140754267504860) (lf 792716003158392854) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14295408787) (lf 136350985551916) (lf 14295408787) (lf 14295408787)) (node (lf 4094124077) (lf 9150539925943575281722) (lf 4094124077) (lf 4094124077)) (node (lf 53332690018385) (lf 138004682096720) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440941) (lf 972867685371740196) (lf 3440941) (lf 3440941))) (node (node (lf 253979) (lf 125358956118106) (lf 253979) (lf 253979)) (node (lf 8486430125394151096454) (lf 1008916274808094792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 891809487940616200) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 972886377069412422) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597575) (lf 954848892238331932) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 7527091331768779194412) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704933395) (lf 137999446966280) (lf 5704933395) (lf 5704933395)) (node (lf 1126035161941164210) (lf 7453376395475658784780) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695889) (lf 1026937269984591879) (lf 1695889) (lf 1695889)) (node (lf 11879678096) (lf 8486340043499488362550) (lf 11879678096) (lf 11879678096)) (node (lf 122610245066955) (lf 1130525562998865952) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 828755800259641370) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (node (lf 4362575921) (lf 109958276907072) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976714764448) (lf 738671705165299720) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260743) (lf 972878685722574886) (lf 3260743) (lf 3260743))) (node (node (lf 10625756967207516225552) (lf 7527046286976412385308) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127557845983430) (lf 981896876067078220) (lf 127557845983430) (lf 127557845983430)) (node (lf 136355080077512) (lf 999907975236206600) (lf 136355080077512) (lf 136355080077512)) (lf 3375481))) (node (node (node (lf 1155205) (lf 94567060389932) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307602444) (lf 981879282807078956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916693) (lf 1130493675819008012) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 6272613642368306118676) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 1026943869403299936) (lf 2214731785) (lf 2214731785)) (node (lf 101167016476820) (lf 8265096208204882935862) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241820701) (lf 1130525563401519142) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 6125057710773940551712) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539944263818) (lf 868416) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13758963907) (lf 125351037157440) (lf 13758963907) (lf 13758963907)) (node (lf 13134604257418382426148) (lf 82468740972552) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375445) (lf 1044931881982099498) (lf 3375445) (lf 3375445))) (node (node (lf 6644129827) (lf 7527109337371195686940) (lf 6644129827) (lf 6644129827)) (node (lf 927853687049044106) (lf 981901274113589332) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 892973) (lf 6272559594774731063308) (lf 892973) (lf 892973)) (lf 3359103))) (node (node (node (lf 221195) (lf 981886979388424203) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 9150503889449974857772) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 81371712847892) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315186360) (lf 999880487445594132) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570256915) (lf 123155772080156) (lf 5570256915) (lf 5570256915)) (node (lf 1107986675685179542) (lf 102260353269818) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332690001951) (lf 1130525564072607792) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178785) (lf 1071984265401319456) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 13691076684) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276964864194) (lf 7822338331533634011208) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 13208400242012121219110) (lf 90165322481672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342687) (lf 1071953475720052784) (lf 3342687) (lf 3342687))) (node (node (lf 15369281699) (lf 7822338307344378200092) (lf 15369281699) (lf 15369281699)) (node (lf 14832738445) (lf 1117015860944044118) (lf 14832738445) (lf 14832738445)) (node (lf 61030076833871) (lf 8781325796003048243212) (lf 61030076833871) (lf 61030076833871)) (lf 12214255627)))) (node (node (node (node (lf 548875) (lf 15301959780) (lf 548875) (lf 548875)) (node (lf 3288653833) (lf 8486484144393913319452) (lf 3288653833) (lf 3288653833)) (node (lf 1071978770998051014) (lf 137998105485324) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 811091) (lf 828755799320117260) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 954873077803057163) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 401455) (lf 1026915280154820652) (lf 401455) (lf 401455)) (node (lf 1794139) (lf 1130512368456482842) (lf 1794139) (lf 1794139)) (node (lf 210014640652382) (lf 972859988790345750) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14295408773) (lf 112162400469046) (lf 14295408773) (lf 14295408773)) (node (lf 4094009373) (lf 8486484160886587736122) (lf 4094009373) (lf 4094009373)) (node (lf 53332287299617) (lf 138004683096174) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 1044957170347261988) (lf 3244351) (lf 3244351))) (node (node (lf 778271) (lf 126458870415456) (lf 778271) (lf 778271)) (node (lf 1646665) (lf 8265096220299510841420) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 999895880608120840) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457387) (lf 1044953874094030918) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 981870490002604060) (lf 1335443) (lf 1335443)) (node (lf 837764100167843978) (lf 8412535047308448284716) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916691) (lf 138000520839176) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 909804095912099852) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 123151745466379) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 954863182198341686) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675162) (lf 1130500274499485732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 8191120065332397817882) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 125356808634426) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187618913386528) (lf 1026932871938015296) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1859683) (lf 891794094777597960) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 891803991053746214) (lf 3162443) (lf 3162443))) (node (node (lf 1008894837821505680) (lf 8264916049926136627228) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829040083011) (lf 1008918473831350348) (lf 58829040083011) (lf 58829040083011)) (node (lf 13355938164705535475786) (lf 118753162035208) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3473785))) (node (node (node (lf 1105927) (lf 837769590141796363) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 94565114052652) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679573217428) (lf 1130500272888872972) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1693419988264583256) (lf 828753600833699860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436088337) (lf 1117015861950873696) (lf 5436088337) (lf 5436088337)) (node (lf 3691405351) (lf 100062672371766) (lf 3691405351) (lf 3691405351)) (node (lf 14832853197) (lf 1130512369530224682) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 6494001599448057430048) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 13422477384) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369609411) (lf 1026940568519524416) (lf 15369609411) (lf 15369609411)) (node (lf 15369789605) (lf 747685501624123400) (lf 15369789605) (lf 15369789605)) (node (lf 3490133) (lf 909828291610361904) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 8412553052910864777244) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 1008922871877861460) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 7453151215494289850380) (lf 15906676941) (lf 15906676941)) (lf 3473791))) (node (node (node (lf 1269899) (lf 102261695397899) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 8412670155297269645356) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332425) (lf 1130488178931875862) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 5903651740395191353366) (lf 2056411) (lf 2056411))) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1035930175722225722) (lf 1531963) (lf 1531963)) (node (lf 6376087583) (lf 138004682702958) (lf 6376087583) (lf 6376087583)) (node (lf 3326241) (lf 747687703466000420) (lf 3326241) (lf 3326241))) (node (node (lf 121506840682637) (lf 123159530176596) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276964814980) (lf 918844282260521032) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 135805726957799) (lf 792724797103849480) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490145) (lf 1071984266475061296) (lf 3490145) (lf 3490145))) (node (node (lf 15369281669) (lf 8412634117704157593628) (lf 15369281669) (lf 15369281669)) (node (lf 5436465227) (lf 8412724223781565628506) (lf 5436465227) (lf 5436465227)) (node (lf 16040902830) (lf 6493947545257412608012) (lf 16040902830) (lf 16040902830)) (lf 12483387450)))) (node (node (node (node (lf 77978150488493595035746308) (lf 868363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 162730942447624) (lf 8486511165991677591580) (lf 162730942447624) (lf 162730942447624)) (node (lf 5436448841) (lf 16845283408) (lf 5436448841) (lf 5436448841)) (node (lf 2023635) (lf 8191120057635816423436) (lf 2023635) (lf 2023635))) (node (node (lf 253963) (lf 112155958018059) (lf 253963) (lf 253963)) (node (lf 4362477613) (lf 837769590544482358) (lf 4362477613) (lf 4362477613)) (node (lf 52232909840411) (lf 138004279803930) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 6272613645666841002010) (lf 3195139) (lf 3195139))) (node (node (lf 10256777031044682629126) (lf 123157516910646) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532539) (lf 9150593969139103825978) (lf 532539) (lf 532539)) (node (lf 12986944727638820388896) (lf 747674506507681800) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408193) (lf 7305703377987562766374) (lf 3408193) (lf 3408193))) (node (node (lf 10671579287) (lf 15301689444) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 9150539935839179931724) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608659657) (lf 111063023042568) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408241) (lf 8191327257303536304202) (lf 3408241) (lf 3408241)))) (node (node (node (lf 872488965) (lf 1026906486276390940) (lf 872488965) (lf 872488965)) (node (lf 33538393350187) (lf 7822257251347178405932) (lf 33538393350187) (lf 33538393350187)) (node (lf 1744981) (lf 16844980232) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 127552744718348) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 9329000534) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 1026920777310011446) (lf 12550824099) (lf 12550824099)) (node (lf 6510321755) (lf 1130525563267301412) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 7305703371390492999706) (lf 3293453) (lf 3293453))) (node (node (lf 102814874558611) (lf 13422362688) (lf 102814874558611) (lf 102814874558611)) (node (lf 1663171) (lf 981901273039798336) (lf 1663171) (lf 1663171)) (node (lf 15504023779) (lf 999880487445102600) (lf 15504023779) (lf 15504023779)) (node (lf 3375437) (lf 972868784883367974) (lf 3375437) (lf 3375437))) (node (node (lf 123156108116112) (lf 9150359765465805717532) (lf 123156108116112) (lf 123156108116112)) (node (lf 99739700883462732043010058) (lf 1035940071595622476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164155175485482) (lf 1071975465952673800) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3219847))) (node (node (node (lf 581639) (lf 981884780365135883) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 8043681230626878980140) (lf 130304007577765) (lf 130304007577765)) (node (lf 47834326425623) (lf 1130525561656688652) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 792714903646765076) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879587985) (lf 100066027552796) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 9150566945342316298294) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 138004279935018) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 7305676353091263610912) (lf 3195163) (lf 3195163))) (node (node (lf 33537319477269) (lf 126457259802696) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758963845) (lf 1026943867054456896) (lf 13758963845) (lf 13758963845)) (node (lf 15906676901) (lf 972865486348091400) (lf 15906676901) (lf 15906676901)) (node (lf 3277145) (lf 1071957878195994672) (lf 3277145) (lf 3277145))) (node (node (lf 12013887651) (lf 85767678853148) (lf 12013887651) (lf 12013887651)) (node (lf 12249124504285802504266) (lf 1035944469642133588) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1957999) (lf 1044916486805815308) (lf 1957999) (lf 1957999)) (lf 9060401163))) (node (node (node (lf 42334217805837) (lf 112155286831115) (lf 42334217805837) (lf 42334217805837)) (node (lf 385063) (lf 981879282807259180) (lf 385063) (lf 385063)) (node (lf 12691792317210438565960) (lf 1130496975025029142) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 761917) (lf 6272631657866327261206) (lf 761917) (lf 761917))) (node (node (lf 12013756563) (lf 109962706092076) (lf 12013756563) (lf 12013756563)) (node (lf 3959840811) (lf 8043699252721969889338) (lf 3959840811) (lf 3959840811)) (node (lf 123160269373646) (lf 138004280164422) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309863) (lf 828759099465662500) (lf 3309863) (lf 3309863))) (node (node (lf 990878240020267148) (lf 136353669906516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 954873079279550536) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288167) (lf 972868784883023880) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391845) (lf 127556637884486) (lf 3391845) (lf 3391845))) (node (node (lf 6912598055) (lf 954848888681562140) (lf 6912598055) (lf 6912598055)) (node (lf 5302214727) (lf 1026940568922259546) (lf 5302214727) (lf 5302214727)) (node (lf 7449747505) (lf 7969687071156861091852) (lf 7449747505) (lf 7449747505)) (lf 13422911560))))) (node (node (node (node (node (lf 90117) (lf 704523) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 954848890023739420) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 1026943867457142880) (lf 7449862223) (lf 7449862223)) (node (lf 202317522141232) (lf 7453223273088327909388) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 81000834017453136196747268) (lf 123154362794048) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040468655) (lf 8265123224305089069100) (lf 16040468655) (lf 16040468655)) (node (lf 136903762026697) (lf 1130525562327777302) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105581) (lf 7305658333195195957270) (lf 2105581) (lf 2105581))) (node (node (lf 10182981046450943836164) (lf 123156845821996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 137451504222362) (lf 8265096210403906191418) (lf 137451504222362) (lf 137451504222362)) (node (lf 122610177917086) (lf 1130534361910591562) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309867) (lf 101166076264484) (lf 3309867) (lf 3309867))) (node (node (lf 270367) (lf 868438) (lf 270367) (lf 270367)) (node (lf 127007083520195) (lf 8265123239698251857992) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941383) (lf 101166478606344) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359079) (lf 999917876880851032) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597573) (lf 837755296490422283) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 1035913683316555804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 82471224000520) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1044931879968833548) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 112157300195339) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 8043618185729653817398) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765561280206010400794) (lf 1130500274231050272) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3482023) (lf 7305658335394219212826) (lf 3482023) (lf 3482023))) (node (node (lf 100065692762246) (lf 12482773050) (lf 100065692762246) (lf 100065692762246)) (node (lf 483375) (lf 109956934729792) (lf 483375) (lf 483375)) (node (lf 123709890961569) (lf 675621309442588680) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162439) (lf 891813892429758502) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293661) (lf 6862963500321660567580) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638012103) (lf 112157300277324) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 130854232637448) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391859) (lf 1044957173836922968) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483200005) (lf 94562295316491) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 918828887084367916) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262711230484) (lf 1130484879725854732) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7986798647) (lf 675621313334919188) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 1026940571136852058) (lf 2214731789) (lf 2214731789)) (node (lf 12416491669) (lf 8043699250522946633782) (lf 12416491669) (lf 12416491669)) (node (lf 6510321741) (lf 1130512369261789222) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 127553684242458) (lf 3260687) (lf 3260687))) (node (node (lf 120409073868947) (lf 15033172032) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 1117009263874179136) (lf 15235342531) (lf 15235342531)) (node (lf 1035953273856082082) (lf 792716001010696200) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211601) (lf 1071984265803972646) (lf 3211601) (lf 3211601))) (node (node (lf 3422871587) (lf 8486322014807327686684) (lf 3422871587) (lf 3422871587)) (node (lf 120410282221763) (lf 1117009263874195540) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 5903624713299868942348) (lf 7315742765) (lf 7315742765)) (lf 3473789))) (node (node (node (lf 9740205138888510980100) (lf 918836583665713163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 8265060173910305767468) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 1130500273425743892) (lf 1777753) (lf 1777753)) (node (lf 141303956054201) (lf 7969885233938512265236) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3422740499) (lf 116558702215196) (lf 3422740499) (lf 3422740499)) (node (lf 1107986675685277862) (lf 900822184887844922) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332690034775) (lf 1130514568956166192) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473693) (lf 127554086895648) (lf 3473693) (lf 3473693))) (node (node (lf 51129237020685) (lf 119860458373196) (lf 51129237020685) (lf 51129237020685)) (node (lf 14295867525) (lf 1117018059967332416) (lf 14295867525) (lf 14295867525)) (node (lf 61029808136231) (lf 792723697592205320) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 8781541988576371720240) (lf 3490139) (lf 3490139))) (node (node (lf 10773348923200854310916) (lf 7527172387765978988572) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906480331) (lf 1117012562409111638) (lf 15906480331) (lf 15906480331)) (node (lf 909391) (lf 7305586270103599759372) (lf 909391) (lf 909391)) (lf 11543085067)))) (node (node (node (node (lf 286727) (lf 15033491552) (lf 286727) (lf 286727)) (node (lf 8486322024707295297670) (lf 85769021210652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 1117018059967381604) (lf 14966972615) (lf 14966972615)) (node (lf 958547) (lf 7453232280287582666764) (lf 958547) (lf 958547))) (node (node (lf 6346382602072256233604) (lf 7114063883) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 8412724198492798189612) (lf 1450033) (lf 1450033)) (node (lf 136354006204616) (lf 1130494776270176282) (lf 136354006204616) (lf 136354006204616)) (node (lf 974959) (lf 8781442895090918227990) (lf 974959) (lf 974959))) (node (node (lf 10537312389) (lf 102266795671606) (lf 10537312389) (lf 10537312389)) (node (lf 4094124061) (lf 981886979388653626) (lf 4094124061) (lf 4094124061)) (node (lf 53332690018337) (lf 1130534362850115672) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 999889283538616356) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 14630600794) (lf 6375596059) (lf 6375596059)) (node (lf 1035937878814244998) (lf 1035937872572366920) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394310) (lf 909823886718533640) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359083) (lf 127556637032518) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 85767678558219) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 7822239236948668891180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107619411) (lf 137999715434504) (lf 6107619411) (lf 6107619411)) (node (lf 991349) (lf 891789697402585100) (lf 991349) (lf 991349))) (node (node (lf 1302667) (lf 1026937269984591883) (lf 1302667) (lf 1302667)) (node (lf 1499315) (lf 837769593363054646) (lf 1499315) (lf 1499315)) (node (lf 122610245001371) (lf 1130534359092019232) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 7453250302382673575962) (lf 3227913) (lf 3227913))) (node (node (lf 50029725442067) (lf 12482953274) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362575905) (lf 954875276826345536) (lf 4362575905) (lf 4362575905)) (node (lf 1153045214564941984) (lf 747678904554258440) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3342663) (lf 999900283486847014) (lf 3342663) (lf 3342663))) (node (node (lf 123705863954589) (lf 7822194192156302082076) (lf 123705863954589) (lf 123705863954589)) (node (lf 1663051) (lf 9150566957436944203852) (lf 1663051) (lf 1663051)) (node (lf 59930564976683) (lf 127556636950536) (lf 59930564976683) (lf 59930564976683)) (lf 3408249))) (node (node (node (lf 11074183301) (lf 1008900883591462956) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 1008900880973955116) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832836821) (lf 1130494775330652172) (lf 14832836821) (lf 14832836821)) (node (lf 2039929) (lf 720657309608706068) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 1035951068658057312) (lf 3288473609) (lf 3288473609)) (node (lf 11946721428) (lf 8412670160794827784246) (lf 11946721428) (lf 11946721428)) (node (lf 6241755165) (lf 138004279902246) (lf 6241755165) (lf 6241755165)) (node (lf 3227925) (lf 6493992592248802672672) (lf 3227925) (lf 3227925))) (node (node (lf 8043618171440365453450) (lf 16643981376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295834819) (lf 7114244160) (lf 14295834819) (lf 14295834819)) (node (lf 1603345245797105700) (lf 972859988789870600) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3391829) (lf 127555698245674) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 7822257242551085383708) (lf 11208532131) (lf 11208532131)) (node (lf 981897982156300426) (lf 9150566961834990714964) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693645) (lf 6493920523659648335884) (lf 7315693645) (lf 7315693645)) (lf 3383707))) (node (node (node (lf 352267) (lf 981886982677020730) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 954857684774584364) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348809) (lf 137998642053140) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315055288) (lf 127553281589268) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 981886979388473402) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338127) (lf 138004279984176) (lf 6510338127) (lf 6510338127)) (node (lf 3211553) (lf 6272640672762163413028) (lf 3211553) (lf 3211553))) (node (node (lf 86322065875085) (lf 136353133035596) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284611940484) (lf 8043699260418551283784) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 131407277777123) (lf 972867685371379720) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375457) (lf 1044953872617635888) (lf 3375457) (lf 3375457))) (node (node (lf 11611185285) (lf 918820091662532636) (lf 11611185285) (lf 11611185285)) (node (lf 15906480269) (lf 125351439925334) (lf 15906480269) (lf 15906480269)) (node (lf 7449960527) (lf 6051225687487578062860) (lf 7449960527) (lf 7449960527)) (lf 12214951990)))) (node (node (node (node (lf 286739) (lf 15436144742) (lf 286739) (lf 286739)) (node (lf 3288637449) (lf 981870487788011548) (lf 3288637449) (lf 3288637449)) (node (lf 5436465225) (lf 137999716098084) (lf 5436465225) (lf 5436465225)) (node (lf 13651122103079349665842) (lf 7305676342096147333132) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 139275) (lf 1008916276754251848) (lf 139275) (lf 139275)) (node (lf 4362477615) (lf 9150611975841031946284) (lf 4362477615) (lf 4362477615)) (node (lf 52233044189259) (lf 1130514567479771162) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018081) (lf 127553415806998) (lf 17249018081) (lf 17249018081))) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11658630518499585654812) (lf 981886980462428218) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 12986944728738600517712) (lf 666609712007053320) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 1071984265669754916) (lf 3277119) (lf 3277119))) (node (node (lf 10805829787) (lf 15033253984) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 8412670172889455689804) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 127555160375304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506539) (lf 1044957172628963398) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597587) (lf 1008892087498440732) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 819749697295401004) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698569923) (lf 16845832200) (lf 14698569923) (lf 14698569923)) (node (lf 991351) (lf 8191264172823892541452) (lf 991351) (lf 991351))) (node (node (lf 1433735) (lf 125351037157387) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 100061330014262) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029609626) (lf 1130512369127571492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 1044928582373425178) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 126456320278586) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 112157300195392) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 909808493555515400) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 7969885243834116915238) (lf 3195211) (lf 3195211))) (node (node (lf 123156108132508) (lf 8412490002516081475612) (lf 123156108132508) (lf 123156108132508)) (node (lf 58829979623499) (lf 9150593979034708475980) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535475754) (lf 15569911816) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3506553))) (node (node (node (lf 73735) (lf 837769595577647158) (lf 73735) (lf 73735)) (node (lf 130303739125925) (lf 1116987273641459756) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232775721031) (lf 1130512367516958732) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307144792) (lf 7305658332095684329492) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5436219409) (lf 125351439925259) (lf 5436219409) (lf 5436219409)) (node (lf 3691307031) (lf 8265123229802647207990) (lf 3691307031) (lf 3691307031)) (node (lf 14832853149) (lf 1130514568553513002) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 828753601639006240) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 119860189937736) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369674947) (lf 1035947767908483136) (lf 15369674947) (lf 15369674947)) (node (lf 15906709733) (lf 792721498568917000) (lf 15906709733) (lf 15906709733)) (node (lf 3359063) (lf 101166881570864) (lf 3359063) (lf 3359063))) (node (node (lf 11476983971) (lf 837755299711893532) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140427) (lf 9150593983432754987092) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676909) (lf 666609716033650700) (lf 15906676909) (lf 15906676909)) (lf 3506559))) (node (node (node (lf 1400971) (lf 102263910383674) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8486457131592242069548) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 1130491477466808342) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 7305631311597431685142) (lf 2056379) (lf 2056379))) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (node (lf 4094124075) (lf 102261695447098) (lf 4094124075) (lf 4094124075)) (node (lf 6376054863) (lf 1130514570432561222) (lf 6376054863) (lf 6376054863)) (node (lf 3227941) (lf 7969741127546529169444) (lf 3227941) (lf 3227941))) (node (node (lf 720662262378037388) (lf 125358553464916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026937276964864132) (lf 9150503904843137646664) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 131407277777095) (lf 101166210138120) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 108863999836230) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284114751620) (lf 8486421093999130017820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 1008926170412744794) (lf 5436465223) (lf 5436465223)) (node (lf 16040706222) (lf 828747003226963980) (lf 16040706222) (lf 16040706222)) (lf 1105984)))) (node (node (node (node (lf 1106053) (lf 1138794) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1008892085552283676) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 138003608412254) (lf 6510223437) (lf 6510223437)) (node (lf 2023603) (lf 1044928581433901068) (lf 2023603) (lf 2023603))) (node (node (lf 647179) (lf 112159514869836) (lf 647179) (lf 647179)) (node (lf 532529) (lf 7379535399074901999670) (lf 532529) (lf 532529)) (node (lf 50033349713947) (lf 1130534358689366042) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 7305631313796454940698) (lf 3252619) (lf 3252619))) (node (node (lf 10256777044239291965446) (lf 125356540198966) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362526767) (lf 1026922976736215098) (lf 4362526767) (lf 4362526767)) (node (lf 123710025212121) (lf 765688905285599240) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440961) (lf 792724799251415078) (lf 3440961) (lf 3440961))) (node (node (lf 14966579355) (lf 136354743648356) (lf 14966579355) (lf 14966579355)) (node (lf 1477229061658452038) (lf 981896874993303628) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 136904835915977) (lf 12348686344) (lf 136904835915977) (lf 136904835915977)) (node (lf 3441009) (lf 999917870841004112) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1409359877) (lf 85769020735499) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 8043618180232095678508) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262711230546) (lf 138003205521416) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 974951) (lf 1044953870201716748) (lf 974951) (lf 974951))) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 1035927976698970166) (lf 12550824083) (lf 12550824083)) (node (lf 6241869909) (lf 1130534359360454692) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 909828290133966874) (lf 3326221) (lf 3326221))) (node (node (lf 120407060603027) (lf 13690830912) (lf 120407060603027) (lf 120407060603027)) (node (lf 1728707) (lf 1008922871206674496) (lf 1728707) (lf 1728707)) (node (lf 15369789635) (lf 127553281097736) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 999890383050244134) (lf 3391821) (lf 3391821))) (node (node (lf 1335331) (lf 819740898383806492) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1117004865827848268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 127558247759880) (lf 1941613) (lf 1941613)) (lf 3375485))) (node (node (node (lf 1237127) (lf 1008906381149601846) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 8265042159511796252716) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 1130534357749841932) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456441) (lf 1044931880505704468) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 8412724203990356328502) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804045) (lf 1130534359763107882) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 7305703374689027883040) (lf 3244315) (lf 3244315))) (node (node (lf 51129505521685) (lf 13422641224) (lf 51129505521685) (lf 51129505521685)) (node (lf 15369674953) (lf 123152416636992) (lf 15369674953) (lf 15369674953)) (node (lf 1062977070778040484) (lf 999887084514967560) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359067) (lf 7453376415266868084784) (lf 3359067) (lf 3359067))) (node (node (lf 15235113123) (lf 981870486714056732) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114947084) (lf 1117009263874359380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960551) (lf 8781316788803793485836) (lf 7449960551) (lf 7449960551)) (lf 10470088732))) (node (node (node (lf 80999653353768227677749252) (lf 116553870213131) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 1008900880974135340) (lf 7449468967) (lf 7449468967)) (node (lf 12691900407449987498056) (lf 1130500273559961622) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1711431637323710524) (lf 6493992586751244533782) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14161240211) (lf 112161729380396) (lf 14161240211) (lf 14161240211)) (node (lf 3959775259) (lf 8265060181606887161914) (lf 3959775259) (lf 3959775259)) (node (lf 1008928926708908190) (lf 1130534361642156102) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 7305703376888051138596) (lf 3408169) (lf 3408169))) (node (node (lf 990879889489035404) (lf 14630469718) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98530627489893313900199942) (lf 9150539933640156676168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 999890383049900040) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424613) (lf 111063023091786) (lf 3424613) (lf 3424613))) (node (node (lf 6912663591) (lf 8043735265026314502172) (lf 6912663591) (lf 6912663591)) (node (lf 6375989323) (lf 9150612001129799385178) (lf 6375989323) (lf 6375989323)) (node (lf 7315529777) (lf 8191048000041778364428) (lf 7315529777) (lf 7315529777)) (lf 13691314252))))) (node (node (node (node (node (lf 155653) (lf 1138774) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 9150539909450900865052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 9150612004428334268512) (lf 13893198023) (lf 13893198023)) (node (lf 202317387923504) (lf 1044925282898968588) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 112711552868493) (lf 123151745286155) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 8412697176895033917484) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930377) (lf 1130534358420930582) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105565) (lf 747680006884605974) (lf 2105565) (lf 2105565))) (node (node (lf 10537312403) (lf 126455380754476) (lf 10537312403) (lf 10537312403)) (node (lf 1126002723126591642) (lf 8412670162993851039802) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 138003608223824) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 891802891542118436) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 16643981398) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 981894677043822664) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941351) (lf 127554757672968) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408231) (lf 127557845844056) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1204359) (lf 85766202163211) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 6863008545114027376684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 137998775795720) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 909828289194442764) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 112159515033676) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 8264979114614571089974) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765570287405265141786) (lf 1130514567882424352) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3514795) (lf 8191102050933888303130) (lf 3514795) (lf 3514795))) (node (node (lf 100066162565254) (lf 109963645616186) (lf 100066162565254) (lf 100066162565254)) (node (lf 483359) (lf 981894675969933376) (lf 483359) (lf 483359)) (node (lf 141302345441441) (lf 693635708220506120) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211591) (lf 909828290939273254) (lf 3211591) (lf 3211591))) (node (node (lf 10625612834976808796176) (lf 774704902110019612) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128107668906183) (lf 8265123241897275113548) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117020816129425608) (lf 108857020432392) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424627) (lf 1071984269159415896) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000375941) (lf 900814488306286603) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 954857684640202796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564368595) (lf 1130488178260787212) (lf 14564368595) (lf 14564368595)) (node (lf 16712130791) (lf 6125012668180596998164) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 119853881704459) (lf 3288473613) (lf 3288473613)) (node (lf 12349489316) (lf 8265060179407863906358) (lf 12349489316) (lf 12349489316)) (node (lf 6510321693) (lf 1130514568285077542) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 1044953871141240858) (lf 3293455) (lf 3293455))) (node (node (lf 6862900449933387776138) (lf 15301640256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 119852807929920) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 101165136265224) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 828759099868315690) (lf 3244369) (lf 3244369))) (node (node (lf 6644097059) (lf 819740901202378780) (lf 6644097059) (lf 6644097059)) (node (lf 120410416439491) (lf 8265123246295321624660) (lf 120410416439491) (lf 120410416439491)) (node (lf 893029) (lf 6051198665889813790732) (lf 893029) (lf 893029)) (lf 3506557))) (node (node (node (lf 1138699) (lf 102260353220619) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 8412634126500250615852) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 1130512368053829652) (lf 53332287348821) (lf 53332287348821)) (node (lf 136904835801273) (lf 1044943975133790228) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5570224147) (lf 10469687324) (lf 5570224147) (lf 5570224147)) (node (lf 1107986675685277846) (lf 918836583665762362) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510338139) (lf 96764875636784) (lf 6510338139) (lf 6510338139)) (node (lf 3490077) (lf 1044953871543894048) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280076) (lf 123158993305676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369609349) (lf 126450951569472) (lf 15369609349) (lf 15369609349)) (node (lf 65427854647335) (lf 101166075904008) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162463) (lf 972874282441506864) (lf 3162463) (lf 3162463))) (node (node (lf 11611185315) (lf 8265042150715703230492) (lf 11611185315) (lf 11611185315)) (node (lf 13758980237) (lf 1026943867054456918) (lf 13758980237) (lf 13758980237)) (node (lf 909359) (lf 7453160222693544607756) (lf 909359) (lf 909359)) (lf 11543863340)))) (node (node (node (node (lf 155659) (lf 15033171979) (lf 155659) (lf 155659)) (node (lf 3288653861) (lf 8265123215508996046876) (lf 3288653861) (lf 3288653861)) (node (lf 16040714439) (lf 1117019159479009382) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 8191102043237306908684) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 136348770959424) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719405) (lf 1008900881645305900) (lf 3288719405) (lf 3288719405)) (node (lf 136354476007624) (lf 1130496975293464602) (lf 136354476007624) (lf 136354476007624)) (node (lf 974943) (lf 101165136740374) (lf 974943) (lf 974943))) (node (node (lf 117108525670533) (lf 12214337590) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 1026922976333447226) (lf 4362575917) (lf 4362575917)) (node (lf 53332689952801) (lf 138004280361054) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 127554355331108) (lf 3522861) (lf 3522861))) (node (node (lf 253975) (lf 136354072559706) (lf 253975) (lf 253975)) (node (lf 1035941177416278150) (lf 1117002666804592712) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870068535266394278) (lf 96762392346632) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391851) (lf 1071965570347958342) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 85771235803164) (lf 1335435) (lf 1335435)) (node (lf 783720904639398026) (lf 8043600165833586163756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 137999849668616) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 8191246158425383026700) (lf 958565) (lf 958565))) (node (node (lf 1433739) (lf 116555346771979) (lf 1433739) (lf 1433739)) (node (lf 1532083) (lf 900819985864589366) (lf 1532083) (lf 1532083)) (node (lf 120410684874907) (lf 1130494776941264932) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 765696604417376282) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 119859250413626) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362477601) (lf 981896874993221696) (lf 4362477601) (lf 4362477601)) (node (lf 1153045214564909216) (lf 792714901499052040) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457353) (lf 127555698212902) (lf 3457353) (lf 3457353))) (node (node (lf 123705863938193) (lf 774704903586414620) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829174317131) (lf 8412724216084984234060) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076604459) (lf 972888576092618760) (lf 61030076604459) (lf 61030076604459)) (lf 3424633))) (node (node (node (lf 1220741) (lf 1026915279751708683) (lf 1220741) (lf 1220741)) (node (lf 97318390292621) (lf 1026915279751872556) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564368533) (lf 1130496974353940492) (lf 14564368533) (lf 14564368533)) (node (lf 1693419988264583256) (lf 7305649324896429572116) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957257) (lf 123154362876000) (lf 5435957257) (lf 5435957257)) (node (lf 12349374612) (lf 954863183674900534) (lf 12349374612) (lf 12349374612)) (node (lf 15101305051) (lf 1130534359494672422) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 7305649331493499338784) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539877081226) (lf 112163608428616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369576643) (lf 136347495612480) (lf 15369576643) (lf 15369576643)) (node (lf 1603345246266892324) (lf 127553415331848) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3424597) (lf 1044953872214982698) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 8043618171436002656284) (lf 11476967587) (lf 11476967587)) (node (lf 981896882577490058) (lf 8412724220483030745172) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693613) (lf 828743704692031500) (lf 7315693613) (lf 7315693613)) (lf 3408255))) (node (node (node (lf 614411) (lf 1035930177937129530) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8043735273822407524396) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 1130525562193559572) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531562716496056) (lf 1044953870738587668) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 1008908577555349562) (lf 16711622839) (lf 16711622839)) (node (lf 6510338079) (lf 1130534360165761072) (lf 6510338079) (lf 6510338079)) (node (lf 3244321) (lf 828753601907441700) (lf 3244321) (lf 3244321))) (node (node (lf 121506572230805) (lf 14227783764) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026932878649868420) (lf 8265060189303468556360) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 128108608643271) (lf 999889283538255880) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408225) (lf 8781623053369664536624) (lf 3408225) (lf 3408225))) (node (node (lf 15369347237) (lf 8043699236229295472668) (lf 15369347237) (lf 15369347237)) (node (lf 1062970472097464460) (lf 126450951569494) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449927759) (lf 6125012663782550487052) (lf 7449927759) (lf 7449927759)) (lf 12482723847)))) (node (node (node (node (lf 548883) (lf 15435874315) (lf 548883) (lf 548883)) (node (lf 162730942447652) (lf 9150566931048665137180) (lf 162730942447652) (lf 162730942447652)) (node (lf 6510223439) (lf 137999850315814) (lf 6510223439) (lf 6510223439)) (node (lf 2056439) (lf 7453250294686092181516) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 109960491778120) (lf 253969) (lf 253969)) (node (lf 4362477613) (lf 1035922479409578028) (lf 4362477613) (lf 4362477613)) (node (lf 51133398212635) (lf 137999044706330) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249009888) (lf 1044957169407737878) (lf 17249009888) (lf 17249009888))) (node (node (lf 1237015) (lf 12214517814) (lf 1237015) (lf 1237015)) (node (lf 4362559543) (lf 8412724206189379584058) (lf 4362559543) (lf 4362559543)) (node (lf 12986944728738600517664) (lf 675616911396012040) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309887) (lf 828755801064947750) (lf 3309887) (lf 3309887))) (node (node (lf 10805829783) (lf 136354475212896) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 8486457149184428113996) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 1071953475719790600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 1071984267951456326) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 1008892084880637963) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 837764092986343468) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 138001997414408) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 1044946173620207628) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 126450683002891) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 981884780365217846) (lf 12282388643) (lf 12282388643)) (node (lf 9224362949183415074970) (lf 1130514568150859812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 8781415875692177211418) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 12483117114) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 1117004865827602496) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 81369229328392) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 8191246172719034187814) (lf 3244363) (lf 3244363))) (node (node (lf 1008894837821505680) (lf 8486276978811053899804) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979639883) (lf 8486529206778466173004) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164705535279146) (lf 999917870841004040) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3539321))) (node (node (node (lf 188423) (lf 100059853537291) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 7527172396562072010796) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775720983) (lf 1130514566540247052) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956300009) (lf 747678907372978196) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10805715085) (lf 1117018060974129252) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 8412697182392592056374) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 138000118448170) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 7305658338692754096160) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 123158724870216) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295867593) (lf 119853881704512) (lf 14295867593) (lf 14295867593)) (node (lf 130307766132901) (lf 101165807435784) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178841) (lf 972878686393663536) (lf 3178841) (lf 3178841))) (node (node (lf 12013854883) (lf 918820090991345692) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 1026937270387376212) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 7969660049559096819724) (lf 15906480301) (lf 15906480301)) (lf 3539327))) (node (node (node (lf 1663115) (lf 1116994971498381370) (lf 1663115) (lf 1663115)) (node (lf 385067) (lf 954857686116761644) (lf 385067) (lf 385067)) (node (lf 66526426865737) (lf 1130493676490096662) (lf 66526426865737) (lf 66526426865737)) (node (lf 893021) (lf 1044923084546768918) (lf 893021) (lf 893021))) (node (node (lf 12013723795) (lf 102266124582956) (lf 12013723795) (lf 12013723795)) (node (lf 4094124059) (lf 8043681238323460374586) (lf 4094124059) (lf 4094124059)) (node (lf 6376054815) (lf 138001997496390) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 1044926384021225508) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489084564) (lf 126458065109076) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 8043735289215570313288) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 891803990382395400) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539297) (lf 972886383511928902) (lf 3539297) (lf 3539297))) (node (node (lf 1368103) (lf 918820093004709916) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 9150593986731289870426) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 7305604284502109274124) (lf 131407076245678) (lf 131407076245678)) (lf 524299)))) (node (node (node (node (lf 1138821) (lf 16644104312) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 9150593952646429409308) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223433) (lf 137998104625160) (lf 6510223433) (lf 6510223433)) (node (lf 2056419) (lf 8781415867995595816972) (lf 2056419) (lf 2056419))) (node (node (lf 647215) (lf 981896874993221643) (lf 647215) (lf 647215)) (node (lf 401425) (lf 7527109351664846848054) (lf 401425) (lf 401425)) (node (lf 12765570287955625001034) (lf 1130493677161185312) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260675) (lf 6272631660065350516762) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532535) (lf 1035930175990972474) (lf 532535) (lf 532535)) (node (lf 141302345490649) (lf 909804095508938760) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506497) (lf 7969786164642314584102) (lf 3506497) (lf 3506497))) (node (node (lf 14966579351) (lf 15435907174) (lf 14966579351) (lf 14966579351)) (node (lf 1477229061188665352) (lf 1008918473160179788) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 136904835899593) (lf 118759604551688) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457393) (lf 127557845057616) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483101701) (lf 837764092583575559) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 8264979109117012951084) (lf 33538124898341) (lf 33538124898341)) (node (lf 102762974726248130400632852) (lf 138003608223752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974935) (lf 1044957168736649228) (lf 974935) (lf 974935))) (node (node (lf 7600842271574581133446) (lf 1008926169741606923) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606373) (lf 100062672191542) (lf 12416606373) (lf 12416606373)) (node (lf 6241869901) (lf 1130496976098770982) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 101165405175834) (lf 3162383) (lf 3162383))) (node (node (lf 120409073885339) (lf 14227767360) (lf 120409073885339) (lf 120409073885339)) (node (lf 1859779) (lf 1026937269984591936) (lf 1859779) (lf 1859779)) (node (lf 15369789603) (lf 720658405899026440) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 127554489548838) (lf 3457357) (lf 3457357))) (node (node (lf 2617548835) (lf 7822239228152575868956) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 981901273039814740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 893035) (lf 130857453862920) (lf 893035) (lf 893035)) (lf 3391869))) (node (node (node (lf 1368199) (lf 1008906378532012043) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 900814490588217388) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 1130491477332590612) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775325369) (lf 891813891221798932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1543675923) (lf 10469507100) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 1008906379203444790) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 101166881873968) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 1044931881311010848) (lf 3277083) (lf 3277083))) (node (node (lf 33537319477261) (lf 136352864600136) (lf 33537319477261) (lf 33537319477261)) (node (lf 14295834757) (lf 1117015860944044096) (lf 14295834757) (lf 14295834757)) (node (lf 1892455) (lf 127554086502408) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 891809488611885104) (lf 3391835) (lf 3391835))) (node (node (lf 8338730055520019054755) (lf 1008892084880932892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124504285601153036) (lf 1026940568519524438) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 909419) (lf 5682272791614206427148) (lf 909419) (lf 909419)) (lf 10469212171))) (node (node (node (lf 81000833945388945089052676) (lf 9060401216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 909359) (lf 1026915279752052780) (lf 909359) (lf 909359)) (node (lf 12691900407449987481672) (lf 1130512368188047382) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2105595) (lf 738672807629848598) (lf 2105595) (lf 2105595))) (node (node (lf 7748434236364146507923) (lf 116559775957036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 8412634134196832010298) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269373598) (lf 138002265931850) (lf 123160269373598) (lf 123160269373598)) (node (lf 3457321) (lf 7969786163542802956324) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 15033172054) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 981894675970048072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 127554489204744) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457381) (lf 127556906319946) (lf 3457381) (lf 3457381))) (node (node (lf 88859811120685952352403462) (lf 8265096193911231774748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1035947768177016922) (lf 7449731147) (lf 7449731147)) (node (lf 202317522370640) (lf 8781343810401557757964) (lf 202317522370640) (lf 202317522370640)) (lf 14228185172))))) (node (node (node (node (node (lf 286725) (lf 14630469639) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 981870486714236956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 1117015860944126048) (lf 14966972619) (lf 14966972619)) (node (lf 974965) (lf 828753600296828940) (lf 974965) (lf 974965))) (node (node (lf 95118293049477) (lf 125351036977159) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 981879283881033772) (lf 16040452267) (lf 16040452267)) (node (lf 123159866671304) (lf 1130491477735243802) (lf 123159866671304) (lf 123159866671304)) (node (lf 1941725) (lf 7305703369191469744150) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670547) (lf 11543593004) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575931) (lf 954865382698156090) (lf 4362575931) (lf 4362575931)) (node (lf 53332690051153) (lf 16846225488) (lf 53332690051153) (lf 53332690051153)) (node (lf 3391789) (lf 8191246171619522560036) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 123159932829786) (lf 2080595991) (lf 2080595991)) (node (lf 927851487757353094) (lf 9150566955237920948296) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143297191) (lf 101166881308680) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 130857454469230) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335431) (lf 918820090991050763) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 819749694476828716) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107603027) (lf 137999044263944) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 127555697999884) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 116554004594699) (lf 1433745) (lf 1433745)) (node (lf 11879694480) (lf 8412553067204515938358) (lf 11879694480) (lf 11879694480)) (node (lf 122610379350171) (lf 137999447359520) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 6494019610548032061466) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 112162668904506) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417493144888000542) (lf 1008916274136809536) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1153045214564942040) (lf 720657306387382280) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227975) (lf 101166210482214) (lf 3227975) (lf 3227975))) (node (node (lf 10625756950164884652048) (lf 7379472334386467536924) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15638143177) (lf 8412697194487219961932) (lf 15638143177) (lf 15638143177)) (node (lf 136355080093896) (lf 972886377069330440) (lf 136355080093896) (lf 136355080093896)) (node (lf 3252619) (lf 1071984269562069086) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 918828891043889196) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 94563771875372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832804051) (lf 1130491476795719692) (lf 14832804051) (lf 14832804051)) (node (lf 16712130743) (lf 6272586620770541846548) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 119856096428122) (lf 5435957261) (lf 5435957261)) (node (lf 12349489300) (lf 8043735279319965663286) (lf 12349489300) (lf 12349489300)) (node (lf 6241820749) (lf 137999850012710) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 8781650062872800903194) (lf 3326223) (lf 3326223))) (node (node (lf 8043492070650799079562) (lf 15435874368) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 123151745466432) (lf 15235375299) (lf 15235375299)) (node (lf 1603345246266892386) (lf 891795194289242120) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3342673) (lf 7305703380186586021930) (lf 3342673) (lf 3342673))) (node (node (lf 3422904355) (lf 837755296893321244) (lf 3422904355) (lf 3422904355)) (node (lf 8043708269824413548682) (lf 8412697198885266473044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 893005) (lf 6124985642184786214924) (lf 893005) (lf 893005)) (lf 3539325))) (node (node (node (lf 106507) (lf 981886982408585274) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 918828889097732140) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106603593) (lf 1130514567077117972) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058410315186392) (lf 972858889278717972) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3422773267) (lf 119857237147676) (lf 3422773267) (lf 3422773267)) (node (lf 9076626847213796245654) (lf 954865381221597242) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 138000521101360) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 1044957170078826528) (lf 3522845) (lf 3522845))) (node (node (lf 88521223397525) (lf 125358016593996) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369674885) (lf 136347495776320) (lf 15369674885) (lf 15369674885)) (node (lf 13208400242012121219142) (lf 891802890870751240) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3318163) (lf 127555160637488) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 900805694495195164) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871693) (lf 123152416637014) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960551) (lf 1044917586317459468) (lf 7449960551) (lf 7449960551)) (lf 12214919222)))) (node (node (node (node (lf 286731) (lf 15301927012) (lf 286731) (lf 286731)) (node (lf 2617548809) (lf 8412697168098940895260) (lf 2617548809) (lf 2617548809)) (node (lf 16040845519) (lf 16845283336) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 1044926382410612748) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 918844280247222283) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477615) (lf 9150593961442522431532) (lf 4362477615) (lf 4362477615)) (node (lf 1117015867454554312) (lf 1130500273828397082) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 909407) (lf 127555698081814) (lf 909407) (lf 909407))) (node (node (lf 14295474325) (lf 109963377180726) (lf 14295474325) (lf 14295474325)) (node (lf 4362575901) (lf 8265123232001670463546) (lf 4362575901) (lf 4362575901)) (node (lf 53332555735073) (lf 1130534363252768862) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309885) (lf 1044953871812329508) (lf 3309885) (lf 3309885))) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 8043735291414593568844) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8781695141208057757862) (lf 972874282441244680) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3441003) (lf 8191327255104513048646) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597579) (lf 981870486713761803) (lf 1597579) (lf 1597579)) (node (lf 837765199746654346) (lf 8264961094718503436332) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916739) (lf 138000118136840) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 8781541968785162420236) (lf 958549) (lf 958549))) (node (node (lf 1695883) (lf 119855827861590) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 918834384642506806) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675210) (lf 1130496975964553252) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 7969759136447480545306) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 123157785346106) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738221944865) (lf 1008918473160097856) (lf 35738221944865) (lf 35738221944865)) (node (lf 1153045214430691488) (lf 101165002031112) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3490121) (lf 1071957877524906022) (lf 3490121) (lf 3490121))) (node (node (lf 88521290514576) (lf 8043555121041219354652) (lf 88521290514576) (lf 88521290514576)) (node (lf 50032947060803) (lf 8486511192379956658252) (lf 50032947060803) (lf 50032947060803)) (node (lf 58830516477995) (lf 127556905418760) (lf 58830516477995) (lf 58830516477995)) (lf 3449251))) (node (node (node (lf 1351813) (lf 94565113888779) (lf 1351813) (lf 1351813)) (node (lf 130304007577771) (lf 1035922479140831276) (lf 130304007577771) (lf 130304007577771)) (node (lf 14832803989) (lf 792710508083281932) (lf 14832803989) (lf 14832803989)) (node (lf 206716307161204) (lf 738671708118220820) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288604689) (lf 123152416636939) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 1026920777310191670) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1130500274902138922) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 1044925284241145888) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 116561655005256) (lf 1286173) (lf 1286173)) (node (lf 14295867587) (lf 1008926169741606976) (lf 14295867587) (lf 14295867587)) (node (lf 15638241507) (lf 738678302235164680) (lf 15638241507) (lf 15638241507)) (node (lf 3473749) (lf 891813893100847152) (lf 3473749) (lf 3473749))) (node (node (lf 12013838499) (lf 8264979100320919928860) (lf 12013838499) (lf 12013838499)) (node (lf 981897982089117834) (lf 8486511196778003169364) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315497005) (lf 7305577262904345001996) (lf 7315497005) (lf 7315497005)) (lf 3441023))) (node (node (node (lf 1155211) (lf 102261695397895) (lf 1155211) (lf 1155211)) (node (lf 401455) (lf 8265096202707324796972) (lf 401455) (lf 401455)) (node (lf 66526426882121) (lf 1130534358286712852) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058409375531192) (lf 1044957169273520148) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12013707411) (lf 10469851164) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 1026922976333267002) (lf 16644513974) (lf 16644513974)) (node (lf 6376087639) (lf 16846225592) (lf 6376087639) (lf 6376087639)) (node (lf 3277089) (lf 7305658340891777351716) (lf 3277089) (lf 3277089))) (node (node (lf 88521223348365) (lf 119860995244116) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276696379524) (lf 8486421118188385828936) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 128108608643239) (lf 127554354970632) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440993) (lf 1044957171152568368) (lf 3440993) (lf 3440993))) (node (node (lf 125905692565637) (lf 8265060165114212745244) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 136347495776342) (lf 1695823) (lf 1695823)) (node (lf 16040902862) (lf 6272586616372495335436) (lf 16040902862) (lf 16040902862)) (lf 12483354682)))) (node (node (node (node (lf 548899) (lf 1106026) (lf 548899) (lf 548899)) (node (lf 162730271342600) (lf 8412724189696705167388) (lf 162730271342600) (lf 162730271342600)) (node (lf 53331750395977) (lf 138001997799494) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 765688907835981836) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 112159246434380) (lf 647185) (lf 647185)) (node (lf 401453) (lf 1116987273641803820) (lf 401453) (lf 401453)) (node (lf 52232909905995) (lf 1130525562596212762) (lf 52232909905995) (lf 52232909905995)) (node (lf 3187075) (lf 6125039693076896153626) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856606773254) (lf 119858981978166) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362559535) (lf 1008908578226700346) (lf 4362559535) (lf 4362559535)) (node (lf 12986944728738600452128) (lf 693631310173929480) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 126459138850916) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 954875278302806092) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835916005) (lf 108863999754248) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375473) (lf 999910174259544138) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7158066364012550996100) (lf 1026906483658555403) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 7527109346167288709164) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 138002265882632) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147479) (lf 8781559983183671934988) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433759) (lf 7114244107) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 1008906378532094006) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 137999715794980) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 828759098794573850) (lf 3260685) (lf 3260685))) (node (node (lf 102815008792731) (lf 136351925076026) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630403) (lf 116554004594752) (lf 1630403) (lf 1630403)) (node (lf 7181492323) (lf 972858889278226440) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 1044943976341749798) (lf 3342667) (lf 3342667))) (node (node (lf 123156108132496) (lf 774704904928591900) (lf 123156108132496) (lf 123156108132496)) (node (lf 58829979607107) (lf 1026932872340865100) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355929156955920744490) (lf 127557845057544) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3187075))) (node (node (node (lf 319495) (lf 100064886784054) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 7822320301741961707564) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 137998105182220) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956299961) (lf 1044926382947483668) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 981884781439172662) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305037) (lf 1130525563669954602) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 1044926383752790048) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 125357748158536) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609417) (lf 1117012562409111616) (lf 15369609417) (lf 15369609417)) (node (lf 15638241445) (lf 87966299193352) (lf 15638241445) (lf 15638241445)) (node (lf 3227993) (lf 127555698294832) (lf 3227993) (lf 3227993))) (node (node (lf 15235080355) (lf 954848888547180572) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140365) (lf 9150611997831264501844) (lf 51132727140365) (lf 51132727140365)) (node (lf 130307430383788) (lf 8191020978444014092300) (lf 130307430383788) (lf 130307430383788)) (lf 1105931))) (node (node (node (lf 1155085) (lf 109955995140107) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769417) (lf 1130494776001740822) (lf 66526963769417) (lf 66526963769417)) (node (lf 892989) (lf 6125057705276382412822) (lf 892989) (lf 892989))) (node (node (lf 14161207443) (lf 11543248940) (lf 14161207443) (lf 14161207443)) (node (lf 33539064422427) (lf 7822338323837052616762) (lf 33539064422427) (lf 33539064422427)) (node (lf 105784551419033653416149022) (lf 1130525565549002822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 1044928583044513828) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489084556) (lf 14227947604) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 47834058006599) (lf 8265096218100487585864) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805324288199) (lf 91264834125832) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375461) (lf 999907981276201030) (lf 3375461) (lf 3375461))) (node (node (lf 3691307043) (lf 9150503880653881835548) (lf 3691307043) (lf 3691307043)) (node (lf 7449747535) (lf 8486529214475047567450) (lf 7449747535) (lf 7449747535)) (node (lf 131407076245678) (lf 7453178237092054122508) (lf 131407076245678) (lf 131407076245678)) (lf 13422878792)))) (node (node (node (node (lf 1204357) (lf 16643981323) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 8486529180390187106332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223377) (lf 81371712356360) (lf 6510223377) (lf 6510223377)) (node (lf 2056403) (lf 7305703363693911605260) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 1008918475777507404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 7822257256844736544822) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765570287955625000986) (lf 1130494776672829472) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3318163) (lf 6493992588950267789338) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 12214681654) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959873583) (lf 918844280247222336) (lf 3959873583) (lf 3959873583)) (node (lf 123710025179297) (lf 972854491231649800) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522881) (lf 1044931881713664038) (lf 3522881) (lf 3522881))) (node (node (lf 999887088878043286) (lf 136354877866086) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1477229061658451976) (lf 1026932871938097228) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1117020816129425608) (lf 122058139484168) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3482023) (lf 127558247759952) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 837764098019508268) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 8412553061706957799468) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623764) (lf 16846225416) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974903) (lf 8781650055176219508748) (lf 974903) (lf 974903))) (node (node (lf 1187857) (lf 1026940568519524359) (lf 1187857) (lf 1187857)) (node (lf 12416606357) (lf 7527172402059630149686) (lf 12416606357) (lf 12416606357)) (node (lf 6241869853) (lf 1130500274633703462) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 127555698114586) (lf 3211535) (lf 3211535))) (node (node (lf 120407194820755) (lf 704576) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624729795) (lf 1035944469373550656) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 738672804676943880) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 1044953871946547238) (lf 3490125) (lf 3490125))) (node (node (lf 2885984291) (lf 8043600157037493141532) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 1026937269984608340) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742821) (lf 5534689831825006821388) (lf 7315742821) (lf 7315742821)) (lf 3416479))) (node (node (node (lf 1630343) (lf 100062672109579) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 7822338316140471222316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 1130494775867523092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185305) (lf 101165002522644) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1812111379) (lf 109961632350236) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 8486529194683838267446) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832738461) (lf 138001058758704) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 127555698163744) (lf 3293467) (lf 3293467))) (node (node (lf 51129505521677) (lf 116561923440716) (lf 51129505521677) (lf 51129505521677)) (node (lf 15369576581) (lf 1035953265466703936) (lf 15369576581) (lf 15369576581)) (node (lf 56631493189671) (lf 747687700647411720) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440987) (lf 7969885249331675054128) (lf 3440987) (lf 3440987))) (node (node (lf 1351717) (lf 1026906483658850332) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802504204) (lf 1035947767908483158) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 909415) (lf 6124994649384040972300) (lf 909415) (lf 909415)) (lf 10470121500))) (node (node (node (lf 81000834017446539126980612) (lf 5771886603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 94565114232876) (lf 11879702699) (lf 11879702699)) (node (lf 123709622493385) (lf 1130514567211335702) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056429) (lf 6494001593950499291158) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 11543429164) (lf 1220629) (lf 1220629)) (node (lf 137451504287914) (lf 918836585679126586) (lf 137451504287914) (lf 137451504287914)) (node (lf 1008928926708908190) (lf 999910175803162698) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 1044931881579446308) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 15301640278) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 1008916274136924232) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 1071947978161569800) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506533) (lf 118759604551760) (lf 3506533) (lf 3506533))) (node (node (lf 127005875298467) (lf 8412670146501176623132) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 9150621008329054142554) (lf 6375989319) (lf 6375989319)) (node (lf 202317522370608) (lf 6272613637970259607564) (lf 202317522370608) (lf 202317522370608)) (lf 704519))))))
set_option maxRecDepth 524288 in
private def p32471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac36186f7013e07f42ae85e90bee44ca622c0bf018243c46225133a062343a898c0e1030e01ac17d82d3025e444c83586da8e071d9c3814cb18ce632c4667905180e64142362c1c10d8a0c9c17d868f2246326a362c7110e2a1e9c3b386f50d8a07f404f855d08063f54818512da25a326a88bc1cd222d44be02d819d024144b617d8cdaa2571c5c395512984d2035c153512780de19cc126822ea24b0fbc8538ccd22470a0c2f9508ba116027a890c6bf013d1b263648100a23f03240608c9f2192312a88ec0df01ba322c81c8c76a2370bec667511980e643aa88bc67300e6092c11851158d561ad2889c0e1022d444617d821ea21f12e421584e3093d443606c910ca1b7017486d510da072188430a90f905d5442e035821ea213036487c50d98c5643620a4c0710d0219c43398281053e029406b8149220f40ac076817aa20b0c34881c2950661440613f8232a1d719cc87550ff80a603240c081a5022e41ac37650fd8e2e1aea87dc7030ece1ae287cc281054d43de64490f581ae43ce12b829ea12701bc06b8257212543b633990eca1e3095c15450ef83be0b2a876c93506322522875c1d3050a08ca86fd03921bd43a6641868f1909439e1408202a1cb193c871c67b0f561efc3de46fd8f3e1bf2870c395206f027c81b8062a1bf02e40cd8c830d1e43762f98c84a1a72af486946a58d4a1d4286dc28120594366319864ea1af1f343aec7bf0eb943564c584ef13051eb63d787aca19b1b1404f474b8f7e1d2a55ec673157a4332869c67321a529063398a4106322942869cabd15e5434664d90cf8d1e325a55ec32106322af2866c31d1555432e0388673046208bc01880b7205543260c99056a073066481c50c780e219c433980ed02d6052a82fc0d520bd43160f982ca8d931b243dc86a8a18732342d68c9289fb13f461350c1881e17ca85fc40f09fd42961ff83fb214942f61098caca06702940559032a1770b0c6105065a0ca17b602b86c30dee027c2f681fca17319c4669900319a142de0e0856303f942d63d386f4a167045c63c50b18196031460e50af841a084461546ab8f4e1aaa856c05b024942ae3388c37200630d2854c5ad1989429e33883fd0802429666290031985428e02a809f20d20472850c67108b6140c664509f81a6027a84ec0cf019630a284dccc50ac633ca84cc7b90d653f2e309867b1f961e8284bc7c90eed425667a908f1a09424e023808aa1231ee437f508f881641f2846c17f02a6027c03e908b8d7a1edc35850898ce6177458e508787fa100467946a18e56027c35086c6a10b1b0404f50838f4e1c9a840c05700b2330a83fc33508b60e0283ec6710a0541ee0188232a0f3415c65150778ce20ff4200907599c6400c670503980e240e2839d00319ed41c63688116a0df0384833506da0d2027a833d067013d41ae3d386d0a0d31b443d386c0a0cf1b0c832cff7022d418e2fc8c38a0c301a40358c8ca0bf01bc0b79032a0bb1edc366505b813e40de81b86a68dbb1e5436e5059830e045a82bc169209541561088ceca0a71ee436c5051839a08ca391c4070a051a6e3db87228d2f0fcc02c818b013e1af436086970d361d04393842109c60dea827c6e9034d413606781a5013e40dc374504b8ce619c4824c071029140d681a815300de316a823c2111999047e075811ea08b1b4c3ca86f69fcb1ee436446f980ea3f9234fc69f0df1410e3e690418f7e1e3281fc6f9013e1a7c36250398ce619c481c503d8d6a1a6c3658100a07701c481cc0f3029940de3db86bca06b053c0a8815318de316c819c045011540c633883ff07f640be67d90031a0540b60e582028f3b17fc351c6a30f3940ae3398671205301c40a650278816140a0ebc1d503ae18a2812c4832047166c33346a58d4a1eca810c2ab058d407e32382ed0cd5405615580ff202940767f58036a037073402381f2a033144c3a587bf0ed9405e26886889f1b177c1bc8f8ca02b0bb416347a58f4a184a3a6c7af0e99404e3a4875b8f961d6a3a9c7cb0ea54046339830106060ae4116500f850a08b2806c4810d26199a805c64d2013144c3b7c7ad0f5e1dba803c62f08ce109421d5005803e00cc1b54fd3867e3f4a801c075080a0cfc1e750018d2616a2182c67306093ffe05280a909fd3ff6205819d09f536ae1c98daa9ff7017c1c34ff98012001400083f30726115c1bd81190e523fde3ca86d29feb15b42bb86289fe70ab41624ff1815e02d401b4fef8c5a15347f6c67b0ef61ebc3e04feb839e07443144fe980be10141c34fe780ea30f47f2c407079d3f8e07884369fc3135c1f64fdf832e13ea7eec6450cd91d963db8764837303ac08941b3837202940d94fdb890a19ba7ecc5a90b461914335867d0c513f5e06c82a69fab0a0c2fa4fd380ea10141e344fd986e126461e44f989fa02e427c4fd183e207a401b4fcf89be1a227e6c4bd0766170424e867b0eb63f2e3e587ba9f930a1c1174fc783a608aa7e2c5c1076616d27e1c62b0c9e15247e0c7ab0ef31efc3bc4fbf897a173c7dec2450cf61c2c3cf87c29f7717547dcc4d70d113ede25e83b309453ed625c849e8f931f2c3e44fb381f6051a7d8c6230c3216442c582890405194631586390ca13ebe2178431006d3eb62e482990c093eae25c84e3085612727d4c2990b920912326c62b0c99) (ReplayFast.packedGroup 6 0x2a86338867315422a8a3d1c7bf0f46184a64fc28f033e0454310861505d6327c6548cf9814a02dc10882a719d132b60e082fb046a087a654c197014a02dc10882a71945321e64b8197190d327e169914306322a8633984ef1541317e18e8aa0988f0c748a1428f816e02e414791528def19c43398ab506422baa147c19f193e065c3478cc8833f067c62386f6833f311c0d081150636067c147817d016e014c64580e1222632a487f86d11896053c0a887a718be1c448198cad197a09d417d8326988f068408a831b033e032405b805305a6322c6548c4b19f2053c0a88c5f206632b46238c5f198219fc1618260a14b02e405b85f2995b449c1288cac99f332a4625831b191603240be80b7015619cc36682fb197a08cc89381cd195b42f465f4ca98636322c034828f019205f405b80ab0ce6054c0d286cd0dde0bec3ca8cbd0d6e08bc11a803900f5311e034817d017202dc8939093197a32b413a82fb037e1b340a88c5f206608d410f85f30dfe33343dc90a722411b360708069025e19c436c87b90dd6069c2f4c50509f10a3e18e80c9063605f405280b700a617a437b8c8b00d2444c36686d30f6e1e5435886c3188e027c1478cad007a084c65f829f225208d46548c4a851f0c6c64580690192029405b828f197e424c14f8c4b046a00e46544c47865a449465f46f78636029405b82110dee0a9c64746f782fa0844064805300d2444c36987950d861bdc89b820f188d32be2ae85f69953054c03d4c6d99b6445c65d4c4782fa02e405b8cb1038209cc04f81fd20ee15742fb8cec8bd3068418d868102ee17a462380690d02068418d817700a605f46239113041e084436887a70db603840a780b7025e31b4658821b223531b605b912721ea44c46574c47863602dc108820f21ee323a2f4c68103420c6c0bb814f019204540be80b90156014c3388c8b00d2038488986d30da21e543d386c30db604bc09885e9198a2af61f283ca8bd301a40be86210c2a0bac55e8317076a027a18dc17d017202dc05586710c42185433990390336064c2f490df0636311c175911f1992327c8a8914f197a432c1198235006200d40a583cf029e33140368c6d065a450c65f9141224e1e5462586b700f531b68a8911f034a43fc377911d0f2a317c35b90c700f6312a623d0df0326066c05c80b7223231b462e8cf9188d3176340867d00d601b465090b908b614ac66a850d1161311e88c831b21be064c0be805318ba32840648ca9013e1b0462387a7000a41c2654d119017202dc13e85f319b5311e86f8193223232840648c6d063605f405280b70156014c33886730d7a1b043db87a70d621ba436881172266036c196814b199e053c14f8c47046a01ea62ed1590636437c0be805318ba00146544c5da2b20c6c86f817d0156014c338867318ba052c06d8ca9822e1b4c3ca86c3195131760c991552272455413a814f18da0c6c86f819302fa014c04f86bd0d82311c3db87a7214a1ba4368823b023631746515155829e31b40be805322aa45646548c478636437c0c9817d00a61af436087b70f4e1ba43688117023603746238c5d89ce069a623cc47218e31728acc19322af03240668ca6a2ab053c0c990a5046a0522852c0c102fa014c03d86b30f721afc654c275013d31b688c831b21be064c0cd817d014a02dc05580530ce219cc6548cd7019201ac13a90a5013e1af436087b70f4e1ac437486d12266045c19680db000a0374674814b18da0a7c0a790c7046a01ec62c50a5833602e405b8671214a34048018cf7080217cc68750a5817202dc1fc83fd19ee343c686c5870bed0c6e18d819b059e17a4664911919ae43b405c80b7016202ac33882031a1a00d48a383cf1a1e33662d68d00863717a40c9817d017202dc05580530ce219cc66c911f193e42948a8914f197a432c1198235006200d40e6814b079e32b40a78cc500da0c6c3dc86b300f6312c8938213197d0c6e35f86eb013e0c6c0d2514f8bd243b405c80b7229e33142d691538be633328a8c0390076312c8638c5ea29f02e4055914b8ce244ee19c83cea14b19c48524cd9817202dc66c8cf9880617cc8184cd999f21c9c3d386c12232064c0be805322763284064914b19b201b48a3809f229b09f466d513b99f21c9c3d386c121da064c0be80b9016e014c0358275013e03248a585ad227533e667c914ba2320b3c0c9817d017202dc05880ab00a619c43398203006200d40a583cf029e329466980c900d609d404f86bd0f6e1ba418e81a499f3446416790df21da02dc058805319f216b41048cd90aba15ec83f8cd0a05b02dc058902c99f30b3c86f80b70162014c104855d20fe33e467d857b1a2133e62c3914719f145262ae8204a28f02e405b85750bed17a686f8193226e17a489cc0c9213a328a2f4d137227240e4310861503ea0bac8768193033605f405c80b700a608441078ce9194632c42f487950da61bbc8a09143226545162019030a28719c433983191545450637786d302fa02ac02986710ce6045c08d80db09c6052c0a781a6a27f1a3c66d513d8f2a1c4a64ecca1222e3272879c0a5016e03240608c9d21e6311a89dc5f3195544ce0be80ab00a619c43398117034a036c899513985a6437a89bc0a5016e0a9a89ac32110c1437e05b90dea267053c0a550f185a631ea2f4c2730382)) (q (ReplayFast.packedGroup 6 0x9f404f86bf0f721bfc664916719ae16b417d81c10449459e34b8cc92186343c1fe80690312014c13e809f22ce45a61088ce8a2cf01cc35f87b90d321af43db86b10d2e01a4029867304fe449c117823318b208d40dd8039075f457403d83af025704ac00c51658bb6457e1ca807500a619c48ac837f0666138c8aad0330799429e05482a699771a3c6844697a186455434b818b00d21a3c65d80cd1a1132ee13a914500a6027c35e86c10f6e1e9c3a087270ce2400c67d91451a12014c1ca80750ce213bc272837b08420ccc1e883cc8d2f455403a8671197602ec13483cb079e0f44199915f2232429c34b8cd4a2bf32ec8af827f2186458e3479161a0aa33328afd0c3227d32ee861915f1976446489f515f819603040668cd519ce449c62b4cbba18604b48aa9145031601a4029809f0d7a1edc358868f1975457601c807e997701d403486710ce6336c1178233046a00d40e683cd19760f441f2803d00fe316a8aad0c309321a3c68150c3a18645548ae9130a2ab430c8aa915d85060a248adcce9042233228aad1550be5455e1f88053066a455a8acc05322af0e541be5155a186340468290c3081a33dc1ca8335015e0fc4066806900a606243898cd704ea027c36087a70e4e0df48a9c55d0be11c4e33990eb0e25314606580c118a1453e667914d842232f28a0c2391f95430e8618289050609a405d80ad093219c4892900307960f3c1e883332282452666391438422339a8a0c697198644ce1088ce0a24b338c88ec2111989430e898911d04ea450424c818b224a01a402990c319fa038406683f5013e1af435f86c10f6e1ee43d387410db21bfc393812f0be633f41fa80cd015e02d4054840d19e60e5489c9133043d4506892911d04ea44c42f98069093233f4066818b00a60fd404f86c10f4e1c9c35f87b90dfe1b6435e87b70e82016c08a80af0152103467983952272087c899812f01b6048289cc0530376005c0e0837d22923312899c14f046a44cc024808aa26733f41fa8c5500f213942105125a24a19cc17d8cd700e643ac143871384661c4c6645131881217ca894c67300e60a1c11980350ce210241e7512585f6447288fc2870be5447624c8671222601d4204913a8d2f01a406683950d2d444e3398cd300e643ac1438233198a073487fc20f1969437e687845b1909045685290df032e045406690f79a121a3c68250f399d6340a874c45b1615437e8ab8114a1bb321407082fb026933663478cd88d8f1b1c04f4ceb8d1e340260dc4bf05f616b424c849b0636088c11283bb18361a2c1888ceaa187320c24c8c7ea17333ec3478cf6a05f19c481750a7a172126466b4cb1a0c232c409a80e121d132c689682fb1961421e6588cdaa0e711342475071994205446305035872a018a819c3d1084140c60298118822b44dc08a4cf9814a02dc14f4cf180420812675c1c9038e173c7e54cb9a1da430c64d4ca38b5a0ef2643c275229931161678202822b311405c80b7022a41dc2f98cec8d9b0c447e5431b84ea0bec00a8017026a0edc11241158636045488c9061188a333c13a817d00a6027c67586c10f4e1b4418d8c45191e045488c8ccf05f605f4029867f228e33b46438ca30d1e33a40ce8c7b01c2045c36682cf029e05440a98c6318a240b41309032990f065c638c68f19d1311605c80b70be6045488c826f190e0c6c830817d017202ac0298671188a326c655912d032a065c6428d0f01c240c404f86bf0f721b646388134988b0454643911921da32e42d680b9015619c43478c45032e44ec6524c45817202ac3388c44997332840cb8cb18d1e335a654d0031a01327e22d90a2990f0a6c08a80b9016e17cc14b911904de0c6c33f8673193e326c66d8c8704c2072c08a9119063644b464d817d016e02c4029820319e20b3c16c8327190a1c4407087a720e1327e2ee90ec993b421c67d83f91a05322635e809e990f0cb417d8a34822b02e405b85f302292a86675857319c1067e17d8b0e822b0454096c27d04f2333208ac19f022a065409680b7015619cc5508ccd1956343c6438cdb046607341078cba990f0c6c64d806902fa014c818809f0d7e1ee437f86d901720294055867105f6070410f8235206a04cc638c4992276340a550c19f025a0c6c338868f1992325c5508cd705f631c41fe840118e741cc6804c719542335c0e0831b192e01a40be80b90156014c338809f0d7e1ee437f82250b5a311689d8d00954302dc055867304661c4e0e6820f19711b161078cb08bdb322c1088c8e851f16b4589419f822a06548ab4115822a02e405b90dd022a04b43478c82825b045418d86210c2a19cc0ce82eb18e231dc108820f18f631d488b8c7905f64294642812d03f6179c555412d822a067463b821118f6429418d8c71041e31d488b8c7905f604b40348279032e31cc064817d00a6067c64286710c3a18543398225163a1bfc2ca87b920061afc63f83fd013d067e0ce8115214a1774642412d816e02ac33981bb038208cc63c41158c42185408a819f051e327c17582d304f20c6c0be80b900a60844107812d190e323c6449117188a21543628c8c825b083c10882d304f205f405c80b700a601a40968ca321e632740e082fb064e1c4438987a70f2a1bd42f681fd195e32aa096c2d3032e33e455086f7025a13944dd81ab156d) (ReplayFast.packedGroup 6 0x19c43398d0f18da114c17d8d0b1a220e9c57a50f3866a43ca1dec3f322461b043d387270d7e1ee439986bd0f6e1a9c338819f077a01d41e783330bbe45621dec39507e60dd404b80692226456484d85db0779067e33e86810a56025c33886731a1e32ac636850d033d444e0299112a0e30dd41bd837f06660cd48bc909b1a0531d62ca85630bba2ff2395c39507e60dd4034811500a60624395812d0822027c35e86bf0f6e1ee43a086d9230e31d483880b5015e19c409090fd006614148aa5071816a025c08a907098eb01a40c48053013e1afc3dc86d9017602bc04b812919621c4c88b845b18ea083c63b51878d821e9c39386bd0f6e1a9c1ca83f322f7014c8bd51138012018a395c189017602d405783f300d2045402986730e56461c04f827504f2332465e845b046631dc0188120a1fb02a40db472b8812062405d80af072a0fcc03480530ce6462404f827504f2444c65e8335224e08bc1bd8c4b046a1cac1ea90fd22b9462602986bf0d821ee43d386d90e4e46041bd5187881202ec1f991858d7e1b043dc87a70db21c9c8c0915322b1460e05a90718242062405d80af00d219cc01880db01d608cc09a813105f641c28c0c189012e01a400a8335026a0bec889517f813e41a408c517d813e1af436087b70f4e1a9c393917b80c600241bd51798ce245de03a83cea2df0844661516b8422331a34bc6c10f4e1c9c8ab85630bf232fa095c03907aa01f435987b90e8617a204bc697022a04ac06680971a19452e16985ad155534362709094957b102c67a4097825603040668c5700de032c673913305f602fc08a8671012e44e455e8d0ca273017414080bc812f1a5c20380969a1b448c67e8d090b5a3432899cc57224e335204bc12b019a030406580970d2e014c82a8cfd19ce315c19a912719aa07243dc872500c2177c1be41c98db21bfc39981c89a1b0dd430e86150ce645ac6634cb587ee306e8b8902e982b101c8919148825719c434b81150e4604aa609c075229504ae34b81150ce204ac1f785028ac30a246864495865a2bca095c12b04ea062434b8069022a014c338809f0d7e1ee436c86ff0e6612542b081c9204e33ca2b0c4950ac1304614085f28ac319c434b81150ac2140a550c5ef10e70844550468b831201a460d45618816103c67d44958d2e045433884950a05126e1ca8cfc892b04ac13a80690312014c04f86bf0f721b6437f8733196a07242b0805d0d821e9c39382fb017633f41ca9139043e08d411185f919c5088e05480bb0545072617d8275031201a4339849b092a0c6c2d683bb044a21cc11183d10b9e004c0df81c9038e08d4345812f029e0c4403c8fcb1822304c02380908ac332d42ec8375025609d4034818900a6027c35f87b90e661bfc36c82fb0c3a18542ca8561163b426c84445618bb218541ba861d0b2a0bec13a818900d219cc24d8495063616b41dd8225163a088c2e78013038207240e38561025e30543664cb58d2e44cc65a8d0319e3103c8b84cb58d2e04543388cb519e144ce899916f22491e363c687bf22eb1f3434851338d2e45d41408cf12182340a678c05d025609d4034818900a6027c36087a70e4e1afc3dc86ff0d7a1edc3a082fb0d2e045433886732266455c2f4855d07a20ecc1ea8cf110e6088c28182350152103c0478c5aa2eb1a5c8b790c31a0545be095827500d20624029809f0d7e1ee437f86bd0f6e1d0417d86972266045433885e90766089428181c1081e3332899c1150ce2140c82ac40f1a1117a633883950bd21082095c697025619c408a872282571a5c08a916f0256423c64e412ba0aa09f40c4869700d204540298671013e1b043d38727025644646698c4922e941f608a907c9893446466a85df22ad04ae82a827d03121a5c8b9812b18921a5c8999143822a19c48138cc2a267045433890272265312613e8189224a01a408a8671075e32fc6248cb58176140a624c0730ce608cc0e690bc875f014c04f86c10f4e1c9c2b19157228504ae039806900a6027c34b81150ce609fc88b9127045e08cc11a81bb0256423c67986bf0f721a6435e87b70d6201a40298cb318a600f41d7412b80d2014c04f86bf0f721a6435e87b70d62312401e820f198a312c19a812a98931afc3dc86990d7a1edc358806900a632d46248335007204ae095807aa2e709f4034818900a6027c36087a70e4e04543388cd3197a45cc8bad02719a145ce2b1915719a9415634b916f19b601cc8758ccd20aa31b666d807321d633341078c6ca2df103c8b79171851217ca8b7c40f2186447c8a7516da2da33cc1f88cf4a2db0fe41f98cfca2d309bc13c8cbea187103c8914c1b81c221b616990a28d2f430c34b8c1b22d204968b6806903120bec687812519d217e468241258ce2400c6878cf7080209dc029809f0d821e9c39386f5024a017435f87b90dfe0a04682886d22b2157410281bb0bce0892436c277002e177411241259a1e09dc67b811500a6187430a8673199216540e0856303fa21b416782d3024a320a8b4c6971836335c03a90eb199245a403a827f0e25306e34b8c1b22db0334682516b8b2a459e2b18b1ca24f09fc8934c1b8d2e340486186971a1e0ff40348053031209f404f86bf0f721b6437f873322ce446466b85ad05f6306c1128013025d459e86186971a1e0ff4034818900a6))) (q (q (ReplayFast.packedGroup 6 0x19cc34b86cd223245c4137840f081210340c48c1719e633dc668809f05f61afc58987b90b5616bc34686d90dfe1ccc18d81350772004c07480e707a6450410f46cd831201a402983bd0d2e09bc04f86bf0f721bfc36c8c1b077a1a5c36685f3050e4532366c40d22dd1a5e0928ce1081a15845508cbe877b062434b83bd2232321c0348053013e1afc3dc86ff0db2025c0928b1d18361b321dec1250d2e0ef408a86710a06219c2fc904690cf31c46764697877a45c40c4806900a61a5c13a809f0d7e1ee436c86ff183601a4029812504ea027c35f87b90db2086c04b81150ce219cc88d8867026a036c070812118f51a5e09291690d2e0ef40348053013e45348948287195e2bd234bc125199e44a41438abc877b062404b81250d2e44641de8b1d190e01a4029809f0d7e1ee436c86ff1622306e17d8c19812e01a409a8013052e087a58ec6710ce6446c6368cec9623333c366c5f919b50ef60c483bc8d8b33a422d8c7a877b102405d806900a61b342048697223202ec092806900a6333c13783bc8d2f06240928c19025a1b1410d806900a6027c1ba86150c3a165404b8c1b162208446648ccd080e0bec34b8b1c96230dd430a861d0b2a19c43398cbf223633b42b18b10983704948b146c5824a02ec60c86c50bf2458260cc125081e30640c5915a8d8b1b1465f4c19881202ec55ec12500d2014c8b483bc8d9b09d41ded185013d04961de9119050204941f7819f0d9a17cc8a28097022a343414746cd833e0fbc1fc8c1319f9067e1f783f307ee0fc460d4125831204940cf83bd0502446404b86cd0be632ec65846cd957a1b3460c868f051d306668486cd881a33d2092c3bd050244640348053024a17cc643809f19520ef4140819f024a17cc65d4125833e0ef488c806900a61b346088c87013e1afc3dc8733033e30441de9119012e01a46248125080e41546518cfc9823103c68246cd833e0ef488c809700a61b340cf8cba8d9b01a43388673081233f460c8cd5066a09d417d809f16261afc2d585af0d1a1ee436c86ff0e6604d43668132833f062462c83bd1822067c8b88cb1a232025c08a8671195b140c147c6710ce633dc66b8d0f20060bec1478d00982331641de911900d2014c0cf8c11190e027c654c6bf0f721ccc1de9119022a19c42818125812e01a46878cd7024a328c680419f995231641de82812232017404b8129022a19c4339819f01b202f4435868f2259067e270868f033d32a662c8c1198220ef2651c335194531d63388673161e139c5854c6d8bba2c4a624d11919ae101c36087a70e4e44646368c4919a51b361dc84cb002603a407386cd043d316605490f907792bd636087a70e4e1afc3dc86d9230245621dec1150ce20ef41f785030ce22bd48a28d0f08020ff465490b895eb0fbc89143bd95ea0ef483e80970ce2187430a840b081e415455e8c75198d2bd61de8af5224643da57ac3bd21ee02ec0c483bd012e01a408a80530812103467e8d05198e33d413c809f0d7e1b043dc87a70db21c9c8a9907f19023f5c8c1472b8e4a17a63dc8732877b0ef41f783f307ee0fc4891902e877b0ef408a86710bd2140a389c07304fe02f21e5c075079517a60c483bd012e01a4029840b081e101c096809f0d7a1afc3db87b90e821ccc3898cc3198a333419a8d0b0bd11c4e034818900a6027c35f87b90e661bfc36c8615081e18742058595080e02d404b871319e62bd439583b88e2701a40c48053013e1afc3dc86d9012e045433886730e260bec09a8b1101b603842b1812119091c4e034818900a6027c36087a70e4e31b48b98563222e455c87f43bd877a1c4c629c67107ea0fc463947138e260ef4891812d217232cc338900300d20624029809f0d7e1ee4399809718a632b462c8ceb031201a404b86bf0f721b6417d813501b6017c08a812121b932b61c8805f00d20624029809f0d821e9c37a86bf0f721b6404b8333002a005c1c490710269314e33890030d7e1ee439986d90312025c0348cad19620bec099814f19d60454629819e996319c48018c598d7e1ee4399809700d231646364c5381b206ba389c3ef077a025c03480530ce20624629812d013e1afc3dc87332172400c658871318b233ae6518cea98b31a3c6808cd70772449c1ea8c588e270ef4029809718a60fbc0348189025a027c85c86bf0f721b64659871307221b043d386f5016a0ccc00a8017026a0e2c838c55d064207f2658c6bf0f721bfc36c818900d240bc636831b196132ce664868f19991c4e33890030d7e1ee43998cad0e2632c635f87b90e661b640c483ef015202bc04b8069205e31b41dc82fb07a20f540998c5b029e0124046471387de02ec057809700d21a3c3898d011946335a656c6bd0f6e1a9c8894c5383120fbc05d80af00d219cc204840d19e6330c13c809f0d7a1afc3db87b90d621b6437f873315ea0ee4004831b19a2449c1178c53046a01fa57ac279015202bc03483d107aa314c893804919a232b4047472b831201a418d8cd1041e445c65943bd8e56448c096839507e6025c0348129022a014c3388189013e1afc36087b90f4e1b643939071077a036457a8075079e00a401980bd04fe04846584af58d821e9c39386bf0f721ccc1ba83f3012e01a4879915915ea426c2b183b91a17328c1ea8cbd224e312a57ac097072a) (ReplayFast.packedGroup 6 0x2af604b86a10ce219cc0388115029a036c81c805319b6343c55e806b228a1b4c3ca86c3188e027a629c097022a324464d908f219d312660b81150ce2140c0cf8c17012e04543388c4900ea0f3c019902b21a131260cf8375025a305c8768115193a21ac588827f210e01ac66c86710ce601c408a814d01b640e404b86a1190a437c66682d32146311e06480c118292c4634086710ce62c4260dc0971971306603590a2982f02a4608c0bb054d2c2e05d80af012e43b408a86710ce641542038c9519fa05342d6803104663352366c68f0d992a861f790ed00a62a84035809f0d821e9c3688abd0b5a33142088c7e957b014c642841119992a861f780bb015e014c5508cbd18f201b4169809f20d242ca18dc395019a0fbc05d80af00a6039c5508c6700d600ec81b40818ce602ec0578671022a0534018823301b640e48768081080e0c6c393c18d190a31fc191c5ad18f10c6e64380cd07de43b40298323157a01ac04f86c10f4e1b4418d80530ac63214208c2d3022d0c8e06683ef017602bc02980e71a063314550872718fd020681c861506ea18742ca8673017602bc3388115029a00c41198c8701b600cc825814f072a03341f7809721da014c3508411079a0f445858323210e01ac04f86bd0f6e1ac43a084210a0a143463a821d010230442ed8c159956415c62d4c118ce2139c5ef4b0b812e1a8464380531a1e335c6648c830e4f01ac0e082d320c90c8e6438395019a43b40298323157a01ac04f86bd0d821edc3d387410e4e10848b284e3190a21b46664abd99b6158c65e4323990e0334029913f00d60c8a435c09721a10c8e04f86bd0d821edc3d387410e4e457a0cfc2830be6067c1db8097022a19c433980af07de102420786a110d62af464a8c1119fa40e40a6806d1902036c22d8b0b06463052435c097081e1a8420683ef016a02bc1db8283022a014c338867310d6324403582752072053404f8c7d01b61b043d386d1022e30641698cc2957b025c20786a108120fbc057819f076e0a0c08a86710ce62af45508c931a0201ac13a9039029a31fc06d845b1616305619090a2957b2af488c8097081e1a841f780b5015e0edc141811500a619c43398c152072053401880db040a15748ab80e70e5209d43ca8cd718f21b4c57a4c15957a446404b840f0d420fbc1db8283191a09d41de4abd812e103c350840907de02bc1db8283022a19c43398c15198a2a846498d0104f201ac55e4c15812e103c35083ef015e0a0c08a86710ce630540a680310466305c13a82791979305e1db82830779305604b840f0d420fbc1db8283191609e41de4b1180e2412c0a6802501da305c05e419f85060edc0cf85f2876f025c08a80c9018203346538c5720ae32520cfc097081e1a84206840907de02d4057819f04ea01ac141811500a619c4339809f0d821e9c36883b71832305464a8c11207205345888c809833025c08a80530ce219cc6489039029a31f401880db022e0b3c8734c15812e045402986710ce60ef46498d012072053463f8b1181b62bd622d8118876f067c0358275012e103c35083ef00a6027c35f87b90d32103420480af05060edc5888af519f90ede035809721da045402986710ce632446618cf3029a07041db80db01da006401d8c649623025c20786a108120fbc05781150ce219cc1de8c931a02331455ed039029a31fc06d82d3193d067e1418097022a1a04338867316222af488c8cd5191a067c038904b029a03b460a9139182f035c06c817a982b025c646903918f219c43398071022a05340768c61007643b40298409081e10345508cd710d60edc1ca845b00c60dec58ec69b0d4d2af68918b110506025c0578409081e103455e886b15421a8413c8af496230304066913295eb01b41f78283012e014c04f86c10f4e1c9c1de8c951822454c81c907f190121ae04b81150ce219cc648886b19a12af604b81150ce219cc645886b19792a8604b81150ce219cc6498cd310d741ec0a646a1831a06446419039192d0ef68a980e780a601b43509156812f039c06680c10196339c89982fb012e19c4339892c81cf039c1de4125865a2baa073c12501ce0454338886b19ea400c67e83fb212921ae09283ef22e2039c1fc83ff19fa305468246f7988e1bda366c67118e51a5e66d807321d6411a1dec12501ce19c4684840107fa33d48018cfc851f41dc6764125851e0494073809705f619cc3388b130bba3422147c28f2232039c66a412581ce06240348053024a0a3c137809f0d7e1ee437f86d9077a039c04b80690ce219cc17d886b026a04cc00980df029e087c11a823b046e31ac62b8cb722e2012c054808a877b446466a431ba1523332147c12501ce45aa092c0e7024a339a073c125022a039c1f783f307e2314c65a80e9211e0fcc8b740e98ce241d2073c0e7077a025c08a8671051e0c6c88c80e90d1e32b2074c0e706364464643806900a603a40c4809f0d7e1ee437f86d902521a5a18dc0e9077a0c6c34782112286332218dc0e7208e03a2147c0e901ce1b3488c8c87031201a4029809f0d7e1ee437f86d92232039c1de809702520c6c205828e8d9b03a41de80e70636102c1088cb2851f0a3c347869799b644b460c431b8bf233ea074c12501ce0ef46708ced01d241f463840e9824a102c63840e7877a025c03480530ce2)) (q (ReplayFast.packedGroup 6 0x34c1f882fb0382027c35f87b90db21bfc10f8235047608dc60e8c2b00de011c096905f01aa308404580df029e04ba096c2fb0ce20f3c207850281d30c6c0408c37082204b407486810c42185419282eb075e065c1479117224e05dc03480810ce230b46128c41185230ac60e805705a60ff402081530186271484683b3137d0a3e3108615064a0bac1478411a14a03a21e7c67d0d0214ac04086710ce613f461e8c391852143458743bd8ce219cc5558aa307662a721d7c0e90172448c1d7428f81020a3c61743b781023102192c0e90172448c0ce83ae81d303a418dc081184d03a6034831b0ce603a4039827f045e08d489391170312020461b808118820ff4616805706490ebe0408c41070f1a3c61e431b8102309c0748387081a0c6a1c3c27f0be50c6e034831b01d201cc13f8673045e08d48939117210245b40408c37064b02046168c391856307413c804107aa031c191d08b00fd0c6e0c490c30d410a3e17d80810ce630b4612914b1881067e34682f305f22c42074c11501d232e404086710c3a18543398c2d186e310417d85ad162613f4847859522ce30d2074c0e9224504ae0408c2901a230e208ac081185d03a6054809785060a9a040c19f012e0454338812b0102017488c8c5301d20a3c39186a0851f19c480180750756025c08a8673051e40bc648814d00660f3c20386cc851f19c403a811500a619cc147831b029a314401980db01da0f3c1f7840710ce0c8c192809f00d6019c63c8cd7189a415c62e432580a61b043d386d10bf2320457a8d048647014c66d8c6f1a1201ac01d90e086370c6c609428f822a40e418d917900660482074c40922e102060cf86710256400c1d5808122de03a2040c19f02560a3c3388075022a19cc1db814d00660f3c040840721ed0c6e203886a851f025c08a840922f200cc81585ec825743b418d828f2232306c81c872706360a3c88c8c1b0ce219cc0388115029a03b406d80330062067c628903921da321c0958053064640bc6798c7f18ce334c01d806b064a17ac04f432580ba014c35e86c10f6e1e9c35386d100c6045c1c882cf06490c8e18d828f2232306c338867300e204540a680ed01b600cc018819f18a240e4643812b00a601b4191809f07fa0fc46844323a1da446402e80530d7a1b043db87a70d4e1b4419185ad19a23184859803b059e018c1c88325840602ec1c343238d7a1edc353805d00a631bc67d803b00c60e44688857b07150a3e095819f012e045433883b720720a3c0c686a1204e31f2147c19f02560a3c88e80e8851f0c6c096819f076e01c481c8c510ce219cc08a814d0062036c1d7832304360c9414783fd0d2d0c96865823500da19c43398071022a053406d904b029e314481c8053013e1af436087b70f4e1ac436883250422454403d8c4b04a242f2192c05318f6104465f43238da641f455e412b8636067c87683252232306c81c8c51077a1c9c60d86710ce601c408a814d01da321c1ba8c9d00a60c8c0958cd318ce01ac01d809f0d7a1edc353849b00c504ae33881150a06321c029806d013e1af43db86e90d4e43b4338867300e204540a680ed2096053c5858c47025616b460a832d03490c8e60d86710ce601c408a814d01b640e41ba8c9d21da014c362806d013e1b043d386d1064621cc2d690df023121ce0298af519ad0c8e1918c848d8b014c6698c7f1a0201ac22d917e877b338c66785ad19d90c9618d819f012e04b419283bd0d42315c0408b0a877b067c18d812d064a19c43398071022a053406d8031207231441d78503063604b40cf832500e240e462886710ce604540a6803101b60ebc1ba8c9d00a61b1404f86c10f4e1b44622831b033e04b419290390ce219cc0388115029a036c6288375193a08441de46c58c2a0dd430e859500da340c63f8d012136116c45a43bd99c643c463d86c500da428a1d7c673017608cc550432586ea185430e8595193a025c64d8c931916158c1d7832521110ebe0368097191e032c1d7431b863645c418d83bd10e6330c2f78573199521ce0cf831b077a0edc03881150ce219cc0a68025006608440cf8ce110e60e3a588c49709263f2a1dec31b22e20c6c1de8c57033e31442f982871622449262bc097022a19c428186a098a3045406480cb20f23142588c33507f201b48b486710ce601c408a814d01b640e4029809f0d7e1b043dc87a70d321b448a78b11188b31dc8508118962319c43398071022a053407680db00a6070400c803b0422318a1dec31b22e2067c1dbc0970bd90c6e0cf8097022a014c3388673015e02d405d83ef081e10341db86a1162240e40a6803101b608cc629831b19c233cc63e806d013e1b043d386d10422045c6228cc28637067c33980bb015e19c408a8b11029a00c41198c5301da025c20786a1016a0ef4102855d0aea0c6a629c27504de333a18dc31b1a0d311e1db805318c2335401d9034877b067c8a4912507de067c8b48097081e1a841db80bb07792c4604b840f0d420edc20683ef0176323c6498c95192209bc1de419f833e04543388c17188e44641408b111836312603a913a988f31240cf812d182e04543388c531622140c13f80970d422af436686d38ce219cc0388115029a036c81c90ed00a601b41fe85ad197a31e416981170da61e54361809f0192030465090571899) (q (ReplayFast.packedGroup 6 0xcec31447b7808e09741f5808e8f5f062c398438f8cca169a174c16f071d0b86170861b05d11e9e380913d064d0c8e033832281cf0fe407347a580d644423d0c4e118b91e7e0368ca28d1709e4345479580b242da095c18102551e460c090308f170fcc8ac478980ce45723c3c3991b551e0e3388fe680c7014c031454b8c5a152a097c069025d01fe033807e8107019c041422180d60882098c069026104d6034813486fb01641be407b80ce01ea1ddc06d07750dee02c837a870301641c0437f80b20dfa099c069026507f602b81fc823b015408e411980aa046208dc0550235045e02a8116877301b41dc407d80ce01f221fc62f087d110e3178442888318bc220443d8c5e10f2112c06b0449193e315864e8ca718ac329443b8c5e10ea3bec30d1f511536316854c8a8f18b42a345498c5a15223bdc7af0f491dce3d787868ee31ebc3bd470f8f7e1c3a39dc7bf0e751c1e3df87068eaf1e9c3ab46f38f4e1bca365c7a70d951cc63db8c888e431edc398471f8e421c7a386c7210e191b9e39086e68ed31dcc3b847638ee61d8a3a8c7730ea11cfe3b9873e8e5f1dcc39746e58ee61b923b3c79f0f211d663cf87888e7b1e7c39e472d8f3e1cb23a3c79f0ef9184e3e586128e6f1f2c3c547338f961e0a38bc7170ed11c9e38b874686271d9c18947238f2a1d62377c7950ddd1a663dc86988cf71f1c33d47158f8a19ea387c7bd0cf51c2e3dd867a8dff1f0c33d469d8f8219ea309c7a10c250c4e387831280331a7400c46998d32006237bc0e10deb015482c449582fe125236cc05d21cd1b5e32290248da701cc80743c780ea0f1a048c06f0121023e037808e8407017410143c980ea0f221e6c0750799082e02e820a840f0174103420580ba0812104c05d041108ce0398232845701cc115422d80e608b2117c073045d1b460398fc6846301cc11843018ce60c02258c671096112ce33884b2896b19c425a44af8ce212ba1c4c05f0711049e02d8126811b01bc046408b80de022a090c05b02410c0e339830285ff19cc17f46cd80e23eca0a3c071028d05160388144829701c40a5438b80be0e2a1c6c05f071904b6039812c8d43062435046c5810242aa361c33f1fd11b060408c3a8d7f020461c46bd810230d2359c08118591a5e0408c2a8d1b020461245af810230822d5c0811839148e2e88688823f065402d811e89fb03ac091c05b0245125603480df02a204ba1dac79f0e150e3e06a81ae870f1754130421f8aae0db20e4c5230a4a1a220cfc51f0365053602f838e82931d9c38a412589ce29e208ac7170e6d03a63db86d6813f06ec08a80e90102027c61b806d0326412c0b3814f20ae40e40408c31184a42c460e8c2104de01540c6803f024a01ec35987b90d7e087c61c4125810208d411d90cb185d027e0408c37022a049488c8c5301d201b481c8081186242746128c2900aa06341968149184203740a6819b187a0fec04f86bd0d821edc3d386e90da206a408b8119059e138c37b414d810240e4612805500da19c4825814f034a1bbc3ca86c3013e0fbc1fd8503187905260408c2f1862303c338867f0ce6431c0768c1d04c640ac11d8a411492066c51a85ab0b5e067c61e4125810230dc07490390c42185417581150dee434c1da806d22d240e40928081185a30c484e8c2505a6063404f86c1215e1e9c36890bb0257037408b4115822a017407480710ce219cc0958193029a00c488690e6825704540748081186e07246208081223230bc2d683fd04ea40e461280551852060c0368281187204ac04f86bf0f721bfc3998149046a088400b81bf077630ac1ea90f5183907260e485ea825b19cc880411581d2045481c86210c2a0bac0c9905721a640e409641bb810230ca096c6f701021a0433f8c2d186e309416983b307da04b208ac0e92072188430a82eb022904b60968aae824b015402b8c76822b434c81c8071010219cc6168c371852309413c818305a6045462085ad185e09fc11980312056066c1c3411580da015c0408673050630e409583f1013e1b043d386f5022a07f40dd81c1046630ba08ac28322a503a60749119022a32e414485f10aea326208ac11505f604940749119010219c433f86731862125427e8aeb052a28ec619826103961a3227ec08119e213f2346c0810ac230d4144805d0ce219cc10182d92182309427e90e918790456074911902290496092910901d117b614082a2875f065405e41c9850215d42f84125839203a488c8673024a338c6528cd3065a0bec57983af19e21774681412581d207240924411839607ca1e7c0a50152140a092d119010230c40928cf1082107260e48081186d0726074911920c20f3c0c49119190e02043388673188230bc1fe85ad05f62c4c43781c90f721afc095809e879f0f3c0748281218117ae0408c3e879f03a488c83ce8ac310342b043cf810230bc17d83ce893701cc7e440e981d20c6a1dec2870bed04b618c83bc81d303a40968495876e0c940409062882302043398c41185e30a42d682fb092904b6074812d064a19cc14380730466073404090af185904b68528081025a30da1d7c6710ce62bac68084ef15d10c960408c30851f1b0c04f4125810219c43398c2f186230a427e82fb024904b6074812c843f0fc484f412da2d206240348081185a30e46178c3100ae) (ReplayFast.packedGroup 6 0x2c4886c0a3036d442688687e7a22244243f3511180ba016c170510da2120bb43f35109863a1fca880c4d3027a05d2876d0ed06dd43fe05980a3054d43f6125829ea1f7134c34450f79b663cf41078f0ca1e7204c3fb837910013be6108820f1df143c61078db2a1db017c02e90eb8a721642780c05f1b2e083c7804f4f80be365c1088f4ea1d31ab4394839522f5439e311862703b943961598300a1c706640904389881a0e22870cedd04223b5a686c0b921f917de05480a70bed1e961f283ca8dbf075c101400785f608ec003812f000a004c68640078dbe1b7438186b70f4a001c03d50df893204d2686c26b1a1943761a38628a1af09cc0fe50d38ece1d82868c12105d5433e02e8205005a02f2863c7ab0ef2151a861c6730d114306217836ca17b14d42a350bb89b214aa85cc5bd09ca42e4308860f0f1a16c285cc4e50b7a33c48594cbf8ab6013c65f473d8dfe1cf41ef4cc98b8a177429a8cc90b6142de1588109059542ce25c84e5093942c62ed85370b61098e2ea808904c542ae1a6835f006d42a62e6830d03c20a5412450a18092024284fcf151e4a16b4797509d8ee21e6a84dcf4b1c4e08ec7ab44618ea6118284ac55b0c4a0b12847c1e10a99423620c85fca11701d403884d30965422601682029a13342428a50878ea210ea840c4df07d941b63198e469c8301bc03985d320d937fe6ff82fb1c8141fe3d5864ea0fb01bc03884dd021e05e283dc46918e1390603780711c813bae05780ab00ea01c428084b29c9318e4723c62b21c937fe0398e471bfe054c0aa8e489bff391c03780731b9205446ff4e7983c239e2642c4c119093a5e34e87ad0ca5321631584730e2a1a743a88c849cf301cc74b82fb1cf20b4c77550798766127274fc427087939c603a8071099e39c274ec02b003a044a74bc06f00e601c46f58e9d04763a7a738c42d0969391634381769c8339141698e411ce2055c6ee456b8ad618a2722c06f00e23a5c72281571bd91e763ce86fea0ef1bfc3a385469c8f01bc03980711bde3a640ab8e46a0eb098c838c0ad01420a9a836c1ed04c941a663f85b2a0cb139424f50638072018c88a8788a0c31a9421e505f8d461bfa647cc8f0d3932ee65d843aa0b318ac6385057850a074c1025055850240da827c049011d117e306861108bd412e0ec81db0c51411e035826b219940de0e58204a06b147c2804c2b866e30aa818c56306fd40be26b83e30d11409e06c9025832e02f2807c40d07193fa60198d011f5e044a7f3c5c519b53f2e29a8fc29f933f043274fc78a6a15227d9c04f16151946328830d21c53ea62ff8de38d461ec2623cc4706f536ae86b849e9a2300e41ea807c9a1b08ec6864d0f8ac6378a686c07b21f6442a685c18701c204ba684c7690e29341e06e80e11b81341602a917e9a07013c01b4d018a7e33f6324862899f706640798126999710146654cf7830241b408d4cf58b6633ce10d82fe99e31d8c3e987610ece17742d88ced8c1a1a42154c0d7011d0a8615480a7054133ae26f808902f533a62078fd499cf177c2ff4ce38f921a42670c9cb061e2b9a66dc5330a9133662128465087933562b48cd18e661dda667c0ed0289333630a868899970cfc1c44cc98a8e331e3b8878e86e745e4344436986d2008c1b94cc58dfe1a8c3024cc380920f9465fc33906d532f633386170ab532ee3a8871499731a4c3444cb7899e10b42284cb58f564362630c5bf18c132ce09e830299631d2c3bc85470c2210ea252c4ef094916d62de85b4995f07b41654cad855a0b2a655c13d02f132a637f87670b6d329e15582c8994b1cdc3824ca38f5a43622dac5dd0b6932662698c9899431cdc39c4c9f8e96139c64ec76d0a25326609e84b0992f14f401b4c9589ca1282647c74d087932263d5864c990b1eb421e860f0c99320e20d83db8b8e0f6a640c53d0a7600da0b2c4c502c931fe39b870a98fb10b42574c7b80da01ac2de85b498bb12ec62e4c7783be31d608782ca98e70a641234c71a1c61932637c2ad05fd31b60e6822c98cf01b40338c6698c301b40358c6098d71eb43c74c6788360f6a0b2c06900ce0c3c0d1816498cb443c3af8c638f5a1932630c5350b6d317621384a298b71cf43714c5980de035405e4c5789a212d2629c33707423fea628c049011904ae01f805501863144095905d0d6131460ab807a829309bc19690cd02920c9a625c4d902f5311e58e8062988b066407981448a5b02a405385f28a5314b43428528988306341698116987f03b40c98167028930f60f982af058d160e0a2904901f612ba2bec57d0b0618a261dc0eb024130e62488502986f150c3144c3580de05e2619c4dd0d1130c6075912e86870d0c1a08628985f0cf41b54c2d85560b12615c3a3071130a61fa8730984f155c2d44c25a22a01f2610c65f0b510ebe02d83ae983b02dc0d74c1b89b61a2260ac2fb031204ba609c11301de0b12607c51108412c460d3807d21321baa585c33d06dd2bd6263867a957b102c1c64aab8d961ad2550c40b1ff5290626d8450947714440d349c587463fea45ac2bd0c5121ce2ab86650b51097612e868890df00d41b6486b8cca1232433cfeb03e51f2e22d811c8f8f1cc482747c5866e05323e1c5c50e1d1f0619b83a306dd1efe3a084208f7b155c1b747bb866e0dba19ec33d0f73))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae2698c41d106534be725805f1e3234b61078efa873b0e744004d2982ae34a2695c0a300360944045469980d6070434c4d29818601f21cec0e300be016c6a38d97072234a46d2839d1b4e1e1c22a846f1b5234ac291805f0d7a03fc05a80b10d1207160e28c1e9a57198440e45238052006c26a8d88873b118c694852309020e72555c4190ff50e7640e86370739148e02f86bd0722122c555869309ae148a588c15716212aae1c8802900360daa397c03f01862aaa1cec64d0e5e0e72694c05f072241146d388d5a212123222fc26d08bd157e3298de30bf9117e1398d8080ff090c03f40e388be0e44014801b01c60dac226855e8f4b116c40040e381c6117c1c880290036157c2268d3906de0b0c3d2855b0cca122a3d2c44d0c3a1e9245dcdc70422372a2afc55f1a6a22ec87f8e58917701741088e548abf157c1ca8d3b1176155c694805d1a56083487f8d2c9177157c1ca80e31a76117c33286128abf038c22f88bb00be34c4732866500ba394c1c8855f0b5122ee02f86bd01c6117c1c88029003611341b587a58f4a198c24548af8bbe159a352c6a50ca512663448663091d038e22f805f01c611346978e5d072a397a071c39100ba038c6cd8f271f021ef41078f0281c7038c4578391093206ec22f84e1072a368469788d5117614ac32f848a917706ec60f88bb0d1122be02f88af1ee52356014801b06d61e9429288bb8cbe123a457c05f11aa365a24cc1bb0722117c02f8685089622bc24c88bb1cb922be0dd844b0d0a22ec697449983761a1c1c880290036117c225836b0d0a134489183e101c6016c1ca8e8d1ef63af422d8499115d393631b864c88bf038c02e90ff1ada393c22f8e4d1b1e35e4161820d1ad5393672684531001393602f805b1b4e39846a3445f80be117c2c98e4d07323c161088f5c9c9b017c72685929d3f08447434e6784223d52731cf4f1e45398622a88009c9f017c7278e671cc60e647304e67872e0e547334e4f80be393c6984d6d80be35b474f83971e030e547bf4e9f9eea39a61cc8f729aef0e5c1ca8f9c88bf0e5c1ca805d1e7208447b240e388be35dc0714e4d84223d7a725c28b04223c626bbcd771b1a017c87f8e439eba0e647af4d8d872a0e5c87f8f649aef01746b48395072e084479c4d698422164a071c45f01c6017c6b68d690b260b0c6b390ff1ac135a66b68d69058635ac02e8d7921fe08346c74d699ada01741c98d77058635a487f820d1b1922ee014801b1175362626b836a9adb017c6cb8d9d0726366a6b0c20d1b1121f611d82431ac1212643e829910911e962268e4a88bf1e94071845f1b3e0b0c87f8d6c88bf038c22f83910a3614747214e4b9a723e22721cd371a73113460f4d378d1234ce05a80291a4f45e404f4d25827a4392691c6650722122a671c4bb1d3d31a61078f0491ab0e4402f805d072a3de479187bd1e011e96071845f0f4a147446a4c1f8052006c1b785d106d5235604083910052006c22688bb86de0dac2e88f888f4b017c02e87a51eee3cd4161820f1e0d1e961c883950f49148e014801b06de148c1b547a580ba3cec7cf844d0f7a083c78547538c9a338c3d44613872216a22c9c05f00ba3ccc78d8f308acb3e2c1cc8f9088bf164c40540e381c6017c6988e6107320e442b2805f1a62398c7328e5d0cca0174729881d09160d84400880f0c6e19343d587a90ef21d4c22f820f0a95159602f8d311cca017472983910052006c1b6855f8aae083c72640e381c60e5473585931016038c1cb83951cd2397c73386650a3e392c0648c6900ba395472f805b1c86014440087d7103a0de422c845d06ee19343d480e504f2070a0e2ccb70a05038e69c839101c64424822848d1a6d038e02e8d2b00b6348c69780b500a244ec6938181227e34dc69a8d3b07e6034433280e306f2116422e81c50abe070c033806d00d2344c6998d2509561e922afc05d1a5602cc051826d054e34b20e1c181219a1a7c0e141c59a6e34bc332805d1a56307c0de81c501ca34a43bb87a90aae152c32688d4838707f416782ee81cb07140e1861281c70174695805b1a46307c02887d9117609e416990852146420c00a80e301ca0e042b2855f0c9a184c3d4513f88ae200289dc51f1c9f34dc1c98d348b27141420e85931c9e34d2899c72921063fdc842800d0231393e2828e4ea24f14d42df85489c9f164c72750738a72156a7c4c02500363f3c089439f8ca60e7c397c72f0f65393e20e910920e6449c6d845938b2641cc7274f098a66151a727ce4f072e164c899841d00ba3ce4161820f1e11393e8849127083a017c7c44593883a393c735458f8b26185c2c74e4f883a0e4488485a900ba39542ab820f1c9d44ce20e8e5f20e610747bf805f083a0e5c7b950738722442483947bd8052006c3de4aab82ae2aaa74dd1331d360554700513382ae05446fa512f8aa61a22896c6330d21449e23b881c89ff12ac27f5125866a0ee2891c0b1004a3f3c0a34d6d80ba35ec6b6820d1b212aae03e8aab0205353602d8d4ca11f1734847511d872a36ea88dc5d30d113e3e02f8db5072a3e3a88bc4250875445614d83309cef115c73b4f1980be01746ba8eef9dde084c78c4f1b80be01741c983991ae93bc602e8d771de2084c78d5113841a083c6c7504590161fdc2358800823b07f4822811ca223) (ReplayFast.packedGroup 6 0x6603d8335072a01746be80e30302034420e80e51a421f5c06e80b300a2364c87a8d6f037a00647fb8c4081cb00fc58840b1838a087c33283910162038c01381c5043e199440e862b083a202c3eb80d100f60fcc1ca846301ba0144407880106f2116c22e84590c9a1eac3d48779020603940d881c304f2216a0e1c05d184106c61c8852300ba08343598d191af60fac2c940e580ba01446af90ff01ca358c13681c28207077c2e2854c804f01ec1ca8391038a087c013911110d63572013c02700f60e541c881c5043e148c0d88d330a4a096422f8d2107d6040a22fc6651a6e0f862a985a884b3071429283910a4601ec1ca802900360db41f082591a410f8669980a30036023c2e9810284b30e44014801b06da34cc89741b187220e5402e8029003635446ae90ff1aa606c41b68557041a353a0d8c3950722357433285a901630d84245402780f60e541c881c501c6037410f803f016206c412c8481004e35741f083610b510f8602e8d51072200a400d836d0aae31a2013c44b072200a400d8d330a4a147c013836d225e0e546d7911d07aa116c44b40278a3e031c03b806707e60e541c880b300ba01440138fe10baa08b41f08d7d1b5e361488e833504e61a640c7912087c3019c059805d00a221cc7eb83e11ae236446c58d8108be063c19a86ca87c321f43f04259a22209621b9cd7d1b2608346b74259872a0e44014801b1aba199412c836d0aa60dca12cc361091d06c60e2807b043e02c422580b5005245e40d8825907c20d8434486632222123e1ca86131ab90f860d887a486e7006c1c8802906da01dc6ae855721fe353c1338d530486212c20b884684b302d401483e3079106c603d81c5072a02d401481b11aba123c1e441b1838a01ec10f80b108960e440d88525091e00a405a917904b106c60e2807b043e02c4014844b00ee0e541c8801b07c20db42a9855706e6147487f81b11ab50dce01480b506e50f860588029016a45e41c88361200240ba0d8c2671aa6116c42440b180ee0e541c880b500ba00a400d836b183e02c48bc83e1036212643de848f1aa231a66a790ff041a354a247c029016a45e4247449987220e5460f8029016a01dc058917900360dac1f081b11aba123e292902e83630e4424c40b18722307c014801b06d602c40518c691fc2137c24781b10cca3572634c02900360dac60f83ec984343fc6b8437781a2060406e805106ee227e14d81a890b703440c083f305a6419a3ecc49109f51e9620c841d113d1b3e25581468d971a6489046bda2161c0c82343778dda1ba4835873106ee046235cc74b0875164e28e8688873b10dc31441c580f607141ca839700ba3ce403d82111b1907160e2913f00f5071603d81c506ee20020e2c0e3038a356402e8d7905a61f5c0c080dd00a20e7483380d11b61104e12682a2873b01746bc826d21fe363a0e2c07b01c60e446d883f30d721af41ce81c501ba014408b90670d9e019c03680031fca347c6d683e508250e7605980d30b2507161c88db12222148c07180ff016a02c40c78f8f038a0e7235ec05d05a635e235cc05d1af202cc13685939fae363a290c5d11f9d0e7603d8db107e601746bc86c101c6037434490ff0a42363c6da826d01a6063c22d87d910d9096600d912f06d9087e10f805b1a8a01ec3d28259043e366c6b6805d00b6367c28f841d073a0b8442d439d80b6351402e82d31ae5096610f8d9b00f60fcc071805b1a8a037402e8d731aaa1f5c068825920d6310212cc05b1a8a060402e8d7300a209e4842421f80f60e540dd839100ba006c0138d6d1e4e3e0410782111e063d4c3de8557089607cc12c8c210d1107de0c7845b023101ee03d90ff0b2501ee03d839d00be07dc10f8e43043e35a41ce4413814600a400d808d06d6053c35e421f87220e7403d81f7043e21cc697421f83ee017c02e8f3704223d820fbc0b31fad040e0e4911080f70e74071805f00ba07dc76a84131db601ec35c8257041e3b3203dc05f00763804060821f02061ad403d82350d7302cc051829e8207087c02f805b1ce6037402e8ed500760e44365820f02063b3421c87bd1dc1087e02f8e0100ba3b5405980b1014600940a78e9b028a0bc41078ecd053e08d41258ed900ba017c76a81c104e603041c880290036442c38186b9041e1e2476683d1043e3b82209c39d03ee017c02e82111da907de1ce805f00ba016c0fb90ff0826060474f8e8288270e7402f805d08260e7407180c900760e4402f805d00b610740d386ed0d9634bc69582111d0631a479b4d2b80be016c7b08e8718d31ef406e86bd8872040a2c9c05f00ba398a0fbc39d01c6017c02e814f02ae07dc7988e2b0b26424c634459380be0174209cf051e6107de1ce805f00ba016c0fb8e8321fe3a7a0fbc025029e02c4071839d1a6a051c0ab805f0722028c02e801b03ee164c7048f37011a022c87f83e507d6104c6958d2e8827017c35e84130d1243fc05a80b104c21ef42ab84452002140425741f781c6053c1ce8d3502ae017c0fb90ff0422387a209c02900361344225836a83ef0e7407190ff03ee028c00d83e5011907de13c80b1004a0514178805f1a72104c0fb4d3980da08447ad41f78146006c045823503020374064805f00a244848339091042234bc0fb8d2b22163d1a69ac15100be017475190ff0422)) (q (ReplayFast.packedGroup 6 0x1dfc85e4f4f99e21dfe843877e9e73132479c4f478976131c5d34f3b897613045f94f39897613045064f378ce63f3a79ac04f06dd3cce2f3863b0d213cc62138cba9e3707847e14f1988e63c2e3198f07861a31c2782c30d0e293c0e25d84c709822e92778c12906053bbe2e18a4c9db7139c3484ed9898e1bfa76acc6b0b61270626089c08e671ccc3d44ecd8a6618d47e14c978ab60d9464b4eb98ea2445a173c64905cd32ee3178cba9d470a1c17f4e9b94be29cc2e08e9a9717134c5c54e9f868a437274dc6ff0ece42c25f2c46908e62f92746c5bf1d193a4674885cd0b96299a748ca910b9e2eda746c5c30b822992744c4090b293a1e7438e8913d2130c4fe4e89898a132c5c84e87898e130426489ee9d0b2cac26589d69d070c745644e7d8ce60acc6804e73867e10141e44e63863a2b1a5f3c46917cd398629a85bf1cbf3fb42a44e5d88de255a72cc6450b2939560d1898e9ca7068c4774e4f806645da725c4e717b9390e3c78771217938ae23b846f17cd34a631b8d289c3f09fc1194e09806200cc11980bb22ed367e05b80b91b3d32763ae8c9c9c03171474b4ca98b7a32a26dac12902ed36ce20e85fc8f4714dc31a87a320fd36c62208daf8ea21dfa6d6c409050e367a610cc210c12182c2db90d3094530863858ca90eb630826d4c03f064536960ed81cd0ab5367e119803522ed36466c08ca399461f3a6c6c47308ea2e226c5c19901e6051a6c4c129060135ee2cb85391af5361629985c520ed360631d85df0d2135f67f385ff041a15a26bdc6450b1535de2ef8b649ae3177c5ec4d6d89ca139c5de4d699fc618a26b1c42718ba357e809843a8ed71d6c3b54d5b816e06da3b7c5190ede194a2dcc5370bce16e26acc5dd073d35562ca858d0b363fea6a6c4850a4d35260c980bc996b1c3c65a4cf780aa33da6a2c5c50cf534f666385489a7311c42398b8c98ff16d42de8c7e9a6f09fc1534d3598d616d2695c62d1a5534c60e98285046534be238846512a134b6236896c836b064c0da4d2b8b7e14d46544d2988da31c2003c26f000d22be31d88ae9a4703348744d1f8192069a073c0cd01cd01fe020807e9a33177485c4d158316437a678c5bf217933862de8cf099b310048184cd5832e40d2252c42b0949325625c8c9498cf171c633479f87f21e7a3cac2770f29307e2698c1e90d7133c43547bd83aa1ef224cc04f0931070e0cd81c29937066c36740e381ae038a649c03f1a5132460ca8120991b03cc8714c8b8b7a42c23c4c4c119b11e0e0608788810302043c14c698d263f6a555c0690ce201b46499003192201ac6469119191644a464d861d0c2a2aaa620c6710ce6052c0199049017245dc04f46d1850a1b42611c021004608b405d83c8984318442514c1f827a12ca5c5c13d0962189c1824b11881e0a1c05e4aab8ac6165440a48d58816314a44bc41b0a2521f603688b71f562312435c13d08bd216e0e5820290970acc1714849890219aa423c7990bfd20ce0f085cd19b5202e14082088faf45f40018011188d1ef616a82068f4b072c10347878c0a378c3294753855a0c02369c1c121ad1b2e67083070616275a346c4bb0d191ae62de85c70b8a2eda34cc5c914e91a3626484c713d9184e26a84508bf725bc25f88e28be319241c545ef8b8a3f9c2a485351771164e2ef85dd1715159632485390b15148e2918db30f0e36da291cd770ac913fe84e85fe8933092c2ab848f839a07ca22fc42d0961117606383f706451166314833d07c3150401b439f8c661d4a1c4c57307110dde0e986d284b303ec2569028843f3bbc1088d2c838b1a0c7eb82a104fe09920e1c40709fd06f62f780bb0be105662998fe70bbe3352072c2810409038e126807b8092022a014c5cb0a8d006e31a8533218e193a00cc05b00f6006400d8029072e0e54748402980b6352c1c98d488037016c00c821f00f6039400d8029222234f2014c391072a016c02e8e851d2621cc87f8e7d041a3a2200dc05b003201ec02e801b072a3a1487f82111d11006e0d080e50032038c07f839100b600a400d81591a2a055c0de8d4906d634c4225817a837b038c00c805b02b234540ab81a101ca03fc0de8d311a9106f626f817a82b3006402d8c2301ca118c10f80e31a92353420e866521fe23446a181c3037a20cc0ac815b0ca61eac2fd870e8387353402d805d1a820e44014801b06da155c1068d3e837b006402d80e51a9243fc6a1841d01120a5c42540e58032087c1c880e51a9a19941f080e3043e0064072805b1a9a19941c885230d1a03fc344900105de06c62ab810385560b2a072c01900f6016c1ca80e521fe3a22072c01900b601ec1ca805d04223a12028c0510ca5009e0b4808c80330714231821f0032009c332881d073e071410f80270cca207400c846300f60394400845d0c9a1ec435183910cca16a41b085570ff6171c302828b04223bc2072c1c5043e348c01340b18976109c21d4027838a0e44013850511a9009e0e2821f00f60e44014801b1016009c32e848121da43ca013c027103901463d584bb084e1ae2013c1c508c601ec1c8805f00ba200401390f2808717142fe402788b611742c785d90ea5006655580e3004e10743eb80d1030201ec1ca80b300ba0f4407280b11a4235f41f28daf00a2364c00c804321ea35ba028c26d06ed) (q (ReplayFast.packedGroup 6 0x2c9e82090f294b318bc5c38a591e322c923cec30d20611d4614c879c8e9b1d44156874d2172198455fc55705891d363a88597037a44343a68abf17a217745bb4abf8e9a299c8868f030c5e2afc5c18a83169e2e94186841922b92afe3a689650e9a44343a981291e06327252dcb89164e2db452d876b861a31fa3a6c751221a0ab41508597037a1d343b58b3916ea2e3c8ce8bc9082e17747b4476b94ce25dc27285dd19ea43d48cf474da21a1d4c0948f03055a1d442cb862f0e9a299c74d8bd88e9b44343a885971e061d4c094874d0ed62cb41868a608ed744343a88597055a3c0c3a981290c5e1d343b5841717be29e23b5cb8514b22c941868e9a8e9b299c15684270ed611c480c90650ebe1d843b1874d0d461f4c21e9015157d297617690208ed7419453387610ece1a8c3b590f321ea2dba3b5ca5d23322ca23a8c75109be0d942e8915b06a217446d28c6e8ea31d448868f030ed645c45c88a63174a2cbc156862f084e0c341808b9d0e1604a45b5c4ef0eb6127a3b5d10d0ea2257c8868f030ea218bc3b58b2d21c629845b5830d08e21c5475c8b9a8ed71d44886894d09f2121c23884e51f451d4688682ad060204a43b5897107a245c48868f03193a2e0c5418bf3169e327c1868750993b18bc1e89171084e327464f8d6319760ecc5ad830d1519327e233897c993b2e245938b7f14b613bc1868fcc8ed70f4488682ad060204a47818c9f197e3e6420b916f0ed632741d98bc08ed745bc6b6876aa2df11ac4b64f99a1ea2de265fcc9f221a0f447819019197e17042e78a5c997f44341e88f03055a0c040948c9f203218bc8039145232644248b78cbf14ba0c345944cbf890e34bc27c84e507a20ecc8c087610ece43cc8d18f990d0632fa8d1c4870cce19144ac5153855a45148a98c6ea03313940584c9f993e254a803c10b03e20b2a64fc4170542327c524829b1ecd327e14b8f6697bf11c464f900694f32d141868a788ea318bc15691450ce61c2c38a8cbb0e6e1d442118425088603fc16581f1003245bc314864521e62f7a058c41708e2406405851a18ebe1d3405851938e161d6c832516b89ce360255fd19322d62dac55f84e52315467e2ee8db316d1464e5b891931771467614c8a6ca337460c8cac04902f145ee1bb82fe97b3411438787150f321f343b18bd920ca2d548cc8a869d37299c38a87630e1e1e6474d917b23353a6e8ca8e9b14be0ecc536519b898241948b58a58a3330a647d685ff083a164a8bdc4c10e161cdc38a87630e1e1e64832917b0bba46428cbc29b0bfd465638587370e1e1e6487985dd23222cfa8c9c5df1b65464614a85fe96ef0a845378b9116ee0a5c20c8f68a31f072c2c84cf58f321e5c82087c90d22183467a518d8f32410467985b4a317177431f8690a2eb1c3c8ba5189880e0f228bdd0f316a541ee31b907a9e073c0c8bd5187a30e173c2e08a74a30f2e5c2e18a5ea30b109c7da518382ea05e406a808ea303109c7db517f8bba17f28bec021006a0daa8bdd17b098612e45c7517b972212f45e24cfd8a7233f28b9cb6909862dda871d0e30b82170c5305065884e41928b8d1710b82170c53151719762173c546516f8a7a14ec8a546998b7a1a628b6c30d1e6145ae2ee8db2a2d30a5c86e46a58d4a10fa8b3c4c109762fd28b2cbf5084e2f4a8b1c4c109762d3a8b0c0ab2021457e2038500a2bb0a64662515b80de01d41f647f780321fda6b1c4bb1ac536966d291529dcb3e74772850d1f4545668a182fea2af12e45e55153a2a6452a8a2c0710601399e7948e671b39443626e836106a60d9c156810f186a0b2c0f48301228a452c09b910c993b443c2718c9ca2ab14dc2ed85b28ed712e4289876b0941454e059822ca2a30c0418180732285453e038807306054536236847712a1452e8a1803702720c028a4c95508de25f28a2cc3502f605d48278139014600da8a1c2b9057600da61ac071186945060db8176a27f0ecc4b0513b82ea05e406a81b6a25f0ecc521512986720f22891c5dd2259444633982b90a7a18a287ac3b31a31299e2de8a66a0df015483750f38a6e179c67a50ed8b7a172454350e98d06199a872c60f0b663ed4778c21b1de119b62cb866ca1c72a1c2e78ba8a1bf139c5a24c7f876612f46798c7ea1bb3ea486c50d78bbe17f2868c5910b1a431e2068ffaa02302dc80850b98ba23cda859c4b90e161d6c37f8767192a42cc09486110b6e086c181439f89ce11b41cf50b199c212727c6c4191f19421e32382b320ff0bfc1808377026e04e4868471b8e121c6c19881a105fe05ec10d8077048d41de384904799e61df2818c4771d2d2f665e4903117b1411626084b91791410e26284c313e940d619c83cc94cf171c2e48a66a06313946c04a918b921714548502f808a022a809c4c309722ea2804c4c50972284a725c4e51c95400626184b9174d2b6656c831d16ad3f6e32485410c513f2627784e517d13e4631186191f213f0e56d84b915a93eae5d684bd17e13e460ff85949f1f3f043264f8b809a0db27c4c62b1d2d3dee11482649ddf16fc7774f779eee130c26289f09eef2eb42658a169ee71d7c6c48c949ecb19cc15986470c513d7e53684b914dd27f67af84b9097e27f27afcbc5098a27ea7aed0090ca53d6e2df8fc921793cce85890431e653d562e6870e9ea7) (ReplayFast.packedGroup 6 0xab402880b114b630145b18bd718162a4c2e184c1061a2d3c5fd85dd0481296e0588a5b180e2a3c5f18a6322ce3192080c4c10eb60402632c5dd0471296e5f180b1121202c453189a1098202c43168c6514b61d8c080898c98cb02c44a54c638b9a16fc54b4be3816225e25efd0610ca508e62e6862d04721c3c3858e610f321cdc2ff823d846e2e7211cc239047a1e625ddce4317391af613586bc972317342df8a7496d319347e08fc6964b11a44be49078c9a1eac3bc874b1f8e241c21e4a7985de0b1a3c4c4c108e619343d5874b0f1210f42138a7919092a461778ff294670bb451940b1952202c4570c051131d2a4654880b113252b7e176859b1fb92b4e2df829b09fe3f1a568c7cd0ef2449a548c2ad01622a440588943210e2b4418e8a2e95a302c45c8894318de086c5688ad309763a0a569c31d15a52b4618685bf0c5a1bfc3b385dd17392a4608782cb03be240c4a185bf16ed1f4e15d83008c03177434890971f8d02c60288b910fa62d1c30084f9152226241568e4b12ce02c44cc867307663ccc67f83cd068a0d1c3148f65063a191456f40b18c021f4c5c8805101622a465b08b3121ea2d42519c10f058d241e07f90ee8c0318b402887d3172228cc058c0510fa62d1c5c88601097202c44838d19076623ea058c0b115a118064808a910986404c5e28b9b0c7a1802548cbc516d128ce5a38bbb128225245198d19225e0ab45a385dd19ea08e23e9c0510faa1f4a120c4e50c5e1c3c12087cd19d928ce25c862d0e1e1c2c3e6875b0e6e139429a85dd21ca1a42120c4b90e161d6c39b90651de216ca11cc5350bfe08e41208d3d17391f562de8a908fa71f540288b910ea604a47258b25131212e45198ad10c0e182c7da87630fa60c7434885dd210e2b82592ce4b16922f7c5a847d58ea604a45c887d5164a28ce092890111fe18f488787630fa60c7434885dd210e28ca592c125148e2f7c52447d58c5a1d4c0948b91164a2b4425c897b178a18f425c898b0c030ab414c830d0bba33d434886010faa143c38f910295a30c34385875b0e1e1f345e2831d16d2443c7da860f0d2217748438ad096d30c3438787cd12f6318c4c54b2597762da426084b916722d5463285dd0fa21a8c1aa8db316492da65dd862d16d21c3c38587cd0eb631945ef8fb51696183c5f14c65968a2d54631c63d17c717743484b69855a2eec4a08bdf16962f8c1768b69058e043c59b4be38bba2eec559918b0f9a08f63bc9041173a08f48934bdf8c7a443c3b187d30d2217744a44bd989823d7a092c4e502492f1627284e712f52eee27290de9757404489d4b9d8a6a16ca5c8cb870c4e2d3a5c3c4d3027a326425a916122bd2e167f690bc96f7130425c8bc696ef41dc3b88fc696eb2fe4543854d0ee241da321c5370c86176c0fd856889f7101c27d4b7396a20c345424b6fa1a616c25b4c4270c5e3ed43b1871516d2119447f830d127d2da68d09184969f04f41804b479d1a3a42594c34302992c7e14486de94f745bc4a74a6f993e2552028c05114c704f43a94a5b8b863c1252cc62f09823a5a3afc63718c91cb633d870d048a0eb610d8c6e80a301441d644298b921d7a1d6c72d22e210a41d68bf307b22a0a1d6c72d13261cb48b882ad12ca0ecc1d689028e5b1cb4028c35700a11d7e2ef91688e5b10a4886872d13160e6c4bb472da21a10a4533872d0bba25bc239916914c2106c2af472da21a10a41cd875e88531cb42148c0716b60c746378a5915b910a6396898b221a25dc214846513051cb63968a5b17ea2d3c18e8c6f14b22b4a52dc05106ae1cb48868f03055a438c52d8a6d171e0a5c20d85dd0c0235b467a4a5b94b6106c4b14a5b8c5e24042ee82ad21c60a5c300879919ea1c3c2738a788e5b01441ab872c8f3b17fc59387988e5b1cb48868f030f3a2ecc8b283b31f9242c23ced171221a0ab43ce8a6f17220ecc1d6479d8f3a2cbc18e8c6f158a29661bb864705da212a3cec4270c5e0ab48868f03076631fc85884ef14f60c345a3472d80a20d5c396476b876625aa396d10d0e5a1d7e87a895e8e9b101c1e5472d8852119489f8d1888530ab425c8301025246848324417852e17fa1efc5dd21b90f662ee9168876305ac16543ad8bba0a5c8c685fe80a31d34028869521710e6e260863308e6318c3af8101a0ca02c6094875280a31d34156910d016201445e98a6f17a22f1459d8b910c561daa028c0b122e24434781874d020201446038b5b151a36348b641018c5e2e0c5418b4f07362fd2028c62f016245c48868f030e9a0ab408083ad0c5e0ec423a805087632a3c3b58b5c875b2ecc5978a63073718cc23a8f06820318bc52d40b1a21a3c0c3a680b1230e25bc0808a7516f22d043ce8bda82032ca468c83b316d102c68868f030e9a0ab431781011a7202c460090e316aa3c2c54340b19a7213945b787ab0ca62e340588bba82034434781874d163e438c31782ad14b211c40808b2d17563c2c530410188e2053c20b8bdf17c6194c3d587b10e761d2c820872d07b20f7c21d844321e60e6c1d883ad085200fc1c081011fca1c9258fd10d1e061d3415684e5163e11c40588b6f0f56194c4b54b6f8eba36248324b1fa1ea2dcc58f8a550c6611cc2e1830d20b12da65958b9914be1e76315879c96532c845b48a5716f60ecc186862b2165)))) (q (q (ReplayFast.packedGroup 6 0x5ca570c41915c12cd66728cc4964310d42584ae18b8e331256ac5c71c8d2b46651912c959f24f4234893e92df25bc234897a952f326460f843307912a363198f5a9513102c1d44a8792ee11a44c143bf9fc231241df86f8950b23f423a88f892db11d44b64a7f91fa11a447f4a7794ee11d42348b8094ef2de42378bc0920f2c842378b36876325e44ae8467130909060d08463055a014426c89070a5e14a43418241060204f428180bb080e29dc1d88fe0920f0ab402884d90356241c18082cb027a05a453b80bb0a06149c3418c4907d929de6368c6e94d313bc8914a31827a12d2483c16706011dde19b838a8b6314d42d8474f861a391a11ccf3f1ed608446db41a1855a08e408781a10faa0b2c0ef865309271eac3bc854c83430ab411c810f00a2124c53b81a10a3a28c20d0ca7700a208e4156810f05960c042498a33027a04a40ef89a1120e1d3c3098423224e1ddc3c087710eb61c7c29481a114fe3edc5349105166929fe5ab907715111d3e156810f0596014426c852502f6011c3a74a319462184a53bc67300a2136434485d7120f08e41b189069463186483f4907855a08e408782cb0e9f1d3c0f9449380a2124c34982ad021e29e2249c2ad021e0b2c02884d90ce61a242eb84930c2610bc1b191530e9f073417f4493855a043c163805109020bba11cc2ad0471109e324858c84731f5411c8b4f0926109c25d890709761d3c53b8a86920f2d543a7c5dd0ca61eac5b182fe884f241c518874f150e109c3298b7709de29fa518c62d1461241e4838b550ca6109c5bb84ef1695241e6328a490c66109c4834a75884e10945a2449389262d0453a8a778ca61eac38382ff04361d22249c53514ee2a045368d590bba194c2498ed4950318cc5a64a7d8bba3ea43294a778c5a31945228a318bba3a5c19490dc8e9f0c343168e008e9307843be4239855a08e21ecc5dd15a508f60f08ad2847308f411c4241826e458211ccc630c5a08e45ed8a9717de2d9c1868241169e3002120c4bb048108e663183d9169e1d2425d85dd047218f4518423984722a023a4c5dd1512318c56c82ff043641fc5ce86490f1e2ffc3b888328e370bbc16243d9978629dc31e8b4f179613bc0f0871a847b0f643ea874f097625dc25d85dd14fa17fc11e8a6b0c7a13bc34887490f9908f611e8299166d29f62ee8cf50926463211ec5dd0c7a13bc3488cf50f9a2b442ff904104791d3e53187d514fa2f845438b551792109454280ff087e1d3c3a3908e950b1f548778b7494fb17746798bba94b317742ff87990e931de485e47158c8a29621ecc3d90faa1c543168a7d084e0c040948749150a29fa3a4c4271e6210ec186874916d62d2a53ecb4114ea29f45e04a8589de2a1238ac7d50e2a0f62542cd5f093d29f618682408e2b1c542138f5294b31a4c2429022946313bc328869102521f345b183048e2b0c0409485dd0ca208e453546518c7a13bc2158dab0d210f668438a6307b2194418e8ad68ca3298c3288c651459194618e83d996aa3194524439b89ba1142120c4ef0e290146120805115c102c62e183d880a3090402880b113310406236897e81630ab4058824100a204041cd86750972194452c8bdd0c6611b432687ab208243cc5fb864920fd19461208051169e2dea1cdc0b1048201441cd8a590ca2170c53e8a85024a18cc2368b908ca30e6c52c84dd228a02c41208051021e2eac0948a8d16d225fa1cdc0b1048201445f28b4f0736170c5388a7d150a10943198125170d0e6e3158e9717122dcc186839b14e104061208051020229643288fc309720c745a8465182022964058824100a20c040948a8d0ca23bbc2e1831d146119465b48b49063a2b3a080c24100a204042608b3d063a2b2a080c051048202c408085c314e20e6c5a78a848203014412080b117ca18ac5a78b8915aa18e43268c710ca21ea45b9810114e12f965f2846d177d2b56565839b15a92e2659e839b16a12da63158d28951b2dcc3af8b49061a29f2058c241016201444cd4241855a09023c4c623085e43421f0c53f07c11c6e2ee8ad10d211c5621587150ec62da2120c789048218cc5f38be9151a0c0409e8bf316b6043c16581df0b9a0c3438d8e2b17120d545d884bd1fdd1c6e186810f09ba19343d6871a97eb3f6c01b4be78f122fa454685cd17a209043168be7151a2d6c1868bd11d2e2d3c79d4be9848218cc3c48a8f12052f8e2778b768c0300d40f942418482043c1658301027a02c43c481df17ea301c6318be90c7a3f243004b9188562e1e3268b778f561d745b4cd89093d2d8e10d904117392d362df81e116d12a3e29a85bf1e35118623087a894b310b45c3478994b209043c48a8e94b3296408782cb060204a45a6863303be1d7c47f875f130617347e54b4d94b2043c16584dd060204f45a6863303be2d8c54385bf16d12d8e319864d0f5a17345b18b55061a1c6e14a871a96c717343198b688ebf11b43af4b4d88da25ea52ccb4d0162043c16589a1097202c463183010252077c31685350a9239843bb875b221e29625a6c10f05960c0409e81df016230045448b5718c62dda549c04f10cd29665a6830d15011e262398b4f07361e245438b550b9a0c3452c478988e62d3c31985bf16d2077c16580ff0f112a3e4bb8b91048223f431981e11f95296e7318b388483) (ReplayFast.packedGroup 6 0x133425a50df863a214a86bc153034d434e226836e992f174464b50bd8c360b1285cc5c109961c3a4e7d0b9139e13044e550b9898a13245814c57806610cc62b8f69095d287659d84c513ad281650284c1143942ce26284c113fd42c685884bf0976272a858c9cd09922c02664c3ed07563322853d0a704524562853c0370286454284bc6730ce22c4a844c26501ae0232804d009143612fc5f950878b7a416283fc5c50bfd07d60fa8568a0f312ac7ef449f85ea127a58ecb1d1af92e162df8b84a0ef11cc4c850678c920baa832cf2d05a63a3a3a3c28b0e8d331620c8cc499630784893424586120912644ccb119114186114830490df008443750318ba607b48394f1f8ba6156a715c40f1c553bd60cd830086e70dcc77a8211041e3bfa77acef504263c7a6a3c0531a8d355e06580cf01a6355a6a3c05500b2351a80cc053019609ac147500b8c6e138c80550179a4e0ce404f5015885641e2759c06b00d23aca578caf106422aea809c18301a21b1a808c28704653fbe31784c90e1d232e46586049fdb422405e4fe98422383a7f2c03d00c5075e104820505b6075a7e6c02f06d935be01c80411add3f2e07081189f93101c25583ca9ccb39ac1ca8e649f8f12440a34fc3866e3fea7e0c56f0c510c6e620831a9f6b0cd41fc837c9f3300e40314f53803e3d4a7b4c19b02893d5603580691bdd3d4e019836c9e7f054c020807c9e731a4c2974a3b81a228ea799c1d3050a080a1ebc405067e0532124c3d704913cc649f81a311c93c8614190a71fa9303e1c98c0e871f0e9c1c74f1b896a3c662588f0b86724622289c40307ee144a275c5e309d61a42684c289041132d62628d0897bf10942348bde98f7188c25884b5068e4622519c407078d23260878cb69107240c23988fc8f4f29fc48447a3855628ca24bc1f505c50be6185870e838f1774319862b0a6e436456890dd0fae1eac3d8819105360a4414e90410eb21a8c63d8c8b0b66159c2b490d707f6016419a81fb0d8e220c0e3811505e61e8c65a849707a60ee20e3c2f9038e1e9c88547478a6a1d1c3b388c90a913c1e33890169e0b013c65d4ef98d2612143334ef180b6454407980369ddf17541504de383ae081a6d2c03b01be054406481311b4a018a6cac7bd029a2ca401a82db040d35fe0c78455194535f61fc833506f5353628581851a3d2da60798c9a8f97063c3e5445f899e117a468c4c30e1d225e2618896919b139c40048cb9bc6193a464c9fd03be086c1304019803202d405985f2912714e402f805d16d11f3e29985c50f9a1f3c3e887790ee61a8c6be48838bbe18d42de8c8b0a6e16cc86b90dd07f615a40e086028faf0a5c2e490dc8c07034c35e41f9842608346bf401991060a6c0fc805d00be163c00c88930b3223242e2859b11a243742ee88cc83f3220c14d80a301660a9c4658d4d1dde07e488488d10b4e18d41c8864f0f621ea435187c900be016c6c085df1ec63a2c6ca8603031a116c1ff87d69ddf232c441829b014602cc153805d0bbe3c826a6c05f00ba3dc47b085631e3d34be26b8d4c82b318ec0ac4d2387e6348a5cec4d31a5d16c62df85b09463134c51849fd8b7e2e72062cf3913f901fe062807e98cf130c6334b2189a62c826c3c5d31b0d3b560758c90993f19cc64f4eb9a006027a74dc0351fd13a5e02a90668293060c0a44c4780aa44ca3c8cd23072a3fdc3c88015000a311a748c62d1ea93a36316870e9d0712f434e4e61809a40140894e4b809a0daa721c1df0a9938ae14190269c03068c26285149abf01c40378d5e968b01c403780a101562d126d9c6190c3603f2003c0c5000d36ae2ad853b06d5369682986a88b0b1614314490b8632242a6c6d1730982131c5b64d898c9216425fdc36717f5361e29e81e70ab5356e0538d5a9adb064c8144d659e1e36dc1078f3e98e307c46384d6382ce1d4a5d9c17b02ee04145d94b2385563402483c2dd0c51091610e824488eb241c234847516452ece038803697332ecc5e984c317312ece26084c71765357e05080ab228132ee03a8cba9ab304e40828178944b0c7418c8a249a7b29142608a4a9a7313042618b2a853f0284056829e9a6703640db4d2f820a04ec0bc4d298c324342590c13b164133fe13f822e99eb1a24883817699db07341184ce5855a0b1a65fcd3302ee05ec0388c9f01da013404f8cbb867200da651c0dd023108862d68220993f00d40188671205202e46934345868a0f1a642c4d3086a04ec6428c9da31212d2642c4d3169a12c41e4813b1fe131c67e88c0118e131fe3248be90c5131c608282c695370c6454d4c638076018a5c0cb811aca3be47764c5fa29a452260fcf93223a3e7a605c55b0c4a14ec29e82cb180f041401b4c01855e0ac401b4bfb86a62fea5f4c2b518012e065f48b8098030adc01b4bff851208125fdc10f17ed05d60ba913a97ef42dc16582af006d2fa6109820d1ae52b3e567894a97cf36847ab8be584223cb25f0c4dd1f5e00dc0838450978b0b3416582ab05dd2f0e0f68266975702248404b918c4e0b8a5c4c31918bd2e1e5e2898709de25f253dcd2f14f52e0678b8ef91b0d1f5e06680590fad05c60b8868896f32b9c1908ab096eb136465c4b6b81de03c43144b698b2e19142c84b67856e0b8a5b1c1970a0105d60cb8174969b134c2574b45836e)) (q (ReplayFast.packedGroup 6 0x1548909053029204bc6e1814f033d1b763808dcf044a36fc034818701b6161485184571baa116c6eb80552242414c60a82fb029e05240cf8dc2826b1c046e78ddb080208946df818700d201542c280db006600c400882cf0dba372c08d82031e66448405d8dc920a60bec09a849122ee374468a91468e0308946df870111760b4c6e348bb917615ec6ec48bb806605341128dbf0b0a036c1f7840b080a375c6e88dd3031e01b40be8d05044a36fc2058dd7006611541c583a11ba91c06380840b1bae08946df83ef031e374c0be80db0b0a10146e8806d1d2d1c0601990551ff51b76140803122dd15ae1678206844b15ac1128ddb0512371c1418d06844b1b742b580f31b8201a407b80f50b0a310c3808dcb0502089445d8dd91f823fd46e74fc19b8e015c200915b224122ee2b587011b960a046e380f31b8209fc6e482fb01ea0c1445d8dcf0ac624ca45dc56b017600cc0a6422581e637042b587011b9609fc6e482fb0502371c0e086dd0176161406d80332122414c11281350b5a12448bb8dd08e0344346e3803101ea03dc6218dd91b9a0b6410385791f811b7607981891b8115c645d8d128ad703cc6e080f501b600c42b8911d0dba15ac20784091bae374468a82fb0e0115ae2b880f701ea310c8b6856b1bb145b62fa8570a2bb45dc1e484d1096144762b8915b01e637040c4911d1b8e015c03480f701ea1614621828f1ba60fcc1f88dcf1ba215f41eb45718ae2456e0be8dd28e0345246e445719bb603cc6e08189223a371c02b806901ea161406d8033006245246e481c105f61c0411285ad1ba2158414786dd026a124437c85708e0301a42c280db0e02424436e9121026a10041fe84911b9e400c6e85149860208ca88ed11d229116262c085890c5145360188204a29300c410145858b0a09f46ed5141872a344a2c2d14104d200c48ae82048aff15fc2c251478a06375a8a0c2791b8d442e01a838b20ab0e8c6ec4f91856a3e447ed456187ee374a006c18d00aa05f482a91450d4e1aac34d905d022e003400a91411bb615846e783f30f1645442ae910aa28b05f4621833d00c60e441ca8dcf1bb215ec1c55055831a01540be80030012001401e81171b8a1b548359055225615743c58dcf0b0e376c8a0c3f704fa421287cc18d1b7e06248a050e180220482483c2b701ee241a683d10d1b9533de06480628d3f06441ca817d0802016413b806b051e1b1c7fb912b19ee1a7c2b18dc710160b3c8b68dbf08b642a43e5469f80d609dc2008cf700b205f4866869f0d8e44ac1ca801122e236fc8b68dc721c242b267bc05902fa433434f86c722560e54008855d0f1645c400b8dbf215a0b3c0fe9148844309dc1104cd999b233a687c8dc699b315742b18ce91bb500460088dd88d171c9c21040118022373c05c8337138905f60668d1280231a2c6df819d1bae05f400884531baa0e9c6ec487380c600241be40118022371c6898cf7041e37146e688731bb105f60088dc70d1636fc13c817d033237040348dd3032a370c06880571a260e541f99085210602e405b8cd899ef374c3458dbf032a370c0ce8dd70a1a3754294839312a933661bf8cd90aba4512345cdd307e600446e3817d0d16370c068914708b6375c0cd8dc11a0e09e41698cf6a28f374c3458dc307e60344623c7911a251a2e6e983f30022371c0c981971a2637046eb80cd08b61a2a1c0d04b0465046e0658d1280c315ec102401182fa02dc6898011206e415c1048dc5228e3724167914d1bb601ac13b8dbf188e374c6e1915b019a064c6838e96802337642ba8ddb22e637642ba8ddb0af6373c2008d13023600446eb819700c1046e68980a5016e080c0e58dc504264612030cc471b8500466e7845b1bb615740be82cf02361b54895917107020184008801504fa3a5a8c2c2a71b95451e8a38dd8a2e736fc0ce8570a2e3116c1bf4c479bb2344c064817d016e014c62382cf10b63ccc1048dc51b9215ec2ba8dcf1bb610048a886ab1fca0e546e94c479bb2344c06480b9188637348a38ddb188e373c2bd8d94988f05f413e8401188e116c6eb819b1b82341c67bc0691d2d311e6238cf700d600446e483810aba415a8b7c2cf040545b61409055041245346e2516981b20eba8b2c68f1bb545866e982811b960a24899411d831a0154169800f210a428c85a801303f9003e006800f023945762ba8dd8a2b70fc41f98dd107ae373a8a9c18304de1cc28a8c06b04ea42128a6c20f2293373416c8dc69a070cf468151458bea376a8a0cc8d1b8144fe0938dbea26717e46ed512f8bf2374a88ec2d91b9944361088d12a217415c6e451079a2640dc787c2131b8915c63478dd68ad715c42b5438987460e22578c2131e1d2a9e5538ab906422bba553c31d06322a9a554caf1063a0c645544a25944a289c1908a349107220c48450638182418a870c2cf0f2942a600a837a9fd3388c7f48d209217242c4864e5ba1c2357272bce5b1a76084472b4a9b863a2a6a0afc15f215120b626484cb17290ed61da82468a33106c28c48299ce220a4234882c887b1094234843c96df11fc309449d876617045b7849ca1bf1a146af4853a1be214a881c671099a1a2287ac5d51f9d437e86f832110ad43be30d86250b15437e18c90de82e701bc0388173015602840db84d9186943962e8915aa1c7) (q (ReplayFast.packedGroup 6 0x22d645a866895673004693862894632e245594a059f1e15324bac0350461242e2399058917722ec4858d53041e3b42485c213041a354245dcecb1a9e084476448338062007c0f944ff8b92177c27f883290db106c2fe480b9e863c4c1078dbc8f971f2c7678f110a1a3c323e5c79f0f96083c76b850d1e811f2e6ae850d1b751e7e8788f3c8e07042c381479598020b2a389c1eb02160b2a17dcf4b05f63afa381c1eb19591c06187830713991b7683b89748db301d42039024802f005c7118e05046e386a369cf9f0bf23dba34fc5df0ca116162c2899512f211944c245858b0a2c944b8458588e634b22bdc0b7040915e664682e489430ecc67084a08ae30ac40828cae8ad716f48aa426d856609b22b0c23500a1140e2158be28933118c464443b875617742d843899c860b2a142c6951f9d09ce21284c7087509b664c8a311dea457a11fc355091908861868e90841704440278cac83fb07947bd41d583d6044416541c1940a13242628bd2831b1754028417da2ce455c5e941358ce630ca097c5d51755046e312861705c504561fa81910e6102761f29034807b242c18e83211245005e00b8f49047e3bfa00bc24304763bda009c68502f500460688c28801f012465d400d801e344c0068dc704da09cc1078dcb1b92025c6e2400d801e0274689826f1b96374c006803c801f004c00780171b9e004405485611bb637642b98fd48027003c2b88dd3002e373c68983f507ee375c6ed85870235003e09a8dbf002202fc0548d1300a606340978dcb1ba6003c6e382d3041e37640098dc4801f04bc6e5800f007b344c86d8dc5007a004408a81351b7e374c0c680bf00a61b647998dd903aa37242bc91510d564512097c00f1a26084c108812f1b8a072c6e3412f8022029c68982110406371a007c12f001e371a0a4c51f0291003e6e98d130022028c050800f188605f46e58dcd05aa0b6c78781cb1a0505f60068d12825f0b3c09a8dbf031a004405f80a91a26014c10782111b8a37646e58dd3002704bc39890851d2e1a9c85a80050026018c0fe83950aba30ac6e7412f80d612646e4409784960a82008c011012e04ba0a6c4a7028d025e0088097051244bc6ed411d857a340a04bcdd31bb2004404b85752265025e88380119b96376404b80111b8e0a042bd811c8023374c6e5809700be00440a6817d07ee0fc46ed8dd1050601d405e417d9b9608841058dc904e6374c0be8d1300a643e40359085216a1b4c167800f00220e220a6c20b1b9207041398d131ba605f46e5809700a602ec1f7840b080a10346eb8dd11bb6064403590cd0e060532105cd13041e082a04bcc11012e0a146e44097812e37446e78dd319d20884689827321f2039a04bcdcf1ba60fcc689817d1822014c007801100ea44e46e382851b92025c6ed90f922a242d43ca82cf07130b4c89f42858022089687f87128443376404b8ddb0442371c2b18dcf0aba304461542219ba6157482b8dc9037a376c1108dcf1a261a7c66c8dd684430a0408e420b9b9637140cfc27f21f905361518235044104d600790e0823b37648858060823704542058dcb029a00d45ff9132822b202c6e9800d9b9a0b3c16c82db05aa00346df40e58306227a012c3370711003e3808dcf001e005e1f98dd2801f456c00787011b9e08946df8dd3002e311c6e14017802e067c7eb8dca802f003c08a8dc70e02373c1128dbf0b0a456c00b8ddb0ac6047200bc00f022a371c1128dbf0b0a036c1438dc9031a0b4c60c400fa2b61c046e782251b7e115c6ea81151b8e003c6eb80250056005c0c08dc30a3e344c07282111b96343481340e58176335200bc2251b7e04546e3858501b60b4c08d80171bb604d474b4017823604546e387011b9e08946df80550b0a158c0729085210642d40fe801706fa45046e940e5801e375c0728dc1004a00ac008806d1ba2101c25583cf0179046e08d8dcb033f0454097411b822a371c3808dcf044a36fc02a8585050609fc6ed8dc90ac601ac81f86d2822b003c6eb819f050a37241448ddb00d616141408dcb023608946df8055031a1b1c08a820b01760044281420b81ca37043808dcf092212ac3cf8dd0833f03946e080fb0066007c012802b0062310c101820518fe15bc6ec4149880e41e2007d15b0e02373c06d82251b7e05243e5906b001e371c0c7845b00aa161485191511b920a1409a91648293003c6e382cf00624584101400f844a36fc16987011b9e05246ed8563044a36fc0c7845b0b0a036c8ad800f214505268868dcb0506052409ac0e51b8200cc018806b00da372409a8dd08293456c1128dbf031e1c046e7845b0b0a036c4364135881208cc0a1917681cb03946e382251b7e061c03487011b9e161406d915b1ba60fcc1698e96825f44346e340e5806204bc09a811b01ca372a09ac129025e04d40188149050a0a046e48dcb0ad61b720a4c12f229904d63808dcf044a0094015803100220fbc20083ff1bb6375c144820b017a0adc07e8435079d04be8ad8dd90ade15d409a87011b9e376c2008225025236cc6df818700d2161406d8033003e009401580311886428c22b8dd5025e372c36c82b718fe0b947d78665074e122a097cdd90aea376c09a87011b9e100436e8dc9025e0bc4698412f8e02373c1128dbf00d2061c06d85852146115c6ea845b1bae) (ReplayFast.packedGroup 6 0x645fd4be980322fa262cc0192285301e00c8c9688b3006422c4b8b803242aa017c019005d2c7e00c9026919b006462c489380323f4205ec019017900de00c8036903b00647d7481780323ec23bfcd070481183e2c184b28beb131c2fa860d0c1e1dfc0144245848a449a3c0c5d5011209923a3c6a30b8a1d1c2ff4245848a1e02409c1df11f9203e1d98cc690130c1c58f4091812201140238cac9003077c07f8cac8ffb08a419d87fb8032452a3fbc019171632641148dd68fe735b40bd47ef8326059c0d747e78032042c60347e181b234da213c1ff084d1f6e6878dde8efb07b42e9909484db043c63a862708a102ce05982ca816b18d472340b38c4e184a051c29b20fd017e1078e7e80bb403424086190c25016e72d81571fd1006688487e7103a006440790d90f56410417782ab0fe60c6480d87ef1026205c2df90f28033017c00c87e70fe6017402d9109103a0bbc1558801119a336423683190f661fbc3b482eb0ea6380430c81290fb61d7c136880880bf1fcc05980a30efa0a9c14d80b50ff61f9c3fb805f103a0bbc4b687e10fae17642ef8fcb102502d644980b48ff71fcc3f387f70efa0a6c05980a3054e017416183730b3202d640980b510011df63fb8463090a11fc400881d0ffa18dc32687ab0e961df407f843d098e0d5c3fd477d8fee121440e84630fe6200431b864d0f561c1c4b687e106321fbc6568c6f03be086c3be503f87e60dea81dc6350b7a176c6894e8b81121754133476f8ba62dd204ac09500c517d62e5876e816b02d4059805f00b6177c2fa8e8a9edb06140d34f63889a122a745ce8b1ec6115c7b6502589aa149a80ec5bd0bb617f217cc4bf05f1406e02e805b05de0aac8334f97842635e26c2c04d23292c7e3168d848c43189430d86210c4e164458f90ee9ea3171c8464e6f96d611246e84e6b8a7a072c2ad4e3987aa1e0a663ccf1198e16c26a4c5ad1ea11c360388d4882573b8c71c812b1cd5091638682449c7b3a547738e3d025639ba201cee70a223e7a1fec3f708060ff47cb501986de0dac2e890729bef019c0368df6895301a483743458952101c1a2440188020dfa80ac06b00ce01b470a4fe388562ce27edc6710c52375e21a8433006d27de31b8e4693d327a44fb89eb0d1a375a7eac52f032e149a7e7c4491fc5127625e85370bb6127211bc64f0f56410468982370b650fa61f48c509aa702a46a94fcd8da20b8a7e5c5990ac93f0620483c8962301cc58847af80d21eba73ac185031e39d2285c50b1dc61424772450b8a163b922cfc59f1f093e36265895e920b241447f8f8d11f53ea6489892108d224527c7c42d086a044a7bdc06b04d642127aacc5f12b93d2603580671c251cae74d872b1af93d0e0cd8407205600cc8bc407b80f60fb279fc40907953cf62e3870a8b2b310c2ca4f378c5a171417c4b858c5a2e12789c5c51a093c4620d86049e1f00747e64f0d8b3241ca783cd8721551f0602785570f81001e0aa80069dff0a9c12f49cf943a0c644e74ef78c4a0b9265ac1a31969287650e84c90982277276dc5bd172d3b5e15b90aa84f317142de899884eb09e413a8f14991332244c94ed18c4a186c3108627209634c4808858c8297052c25a4dcf82fe373a767c5c9232136960bf8da49d9718f476d4c578786315a122c5c304893b2625e90149d7301ac80c40c381863cfa642c031190934a63118d28997f19cc65f42418a8a09020d0c5450341001e0c480069d370fe48924d2d89aa34b2748c5d51e0d394e128901a9c4703047cc4e1b8812447a697c6931a5d31f62678c7c975705bc5d54bd382ce2f4a702c0671ea9376e0cc903a9bb319c475c402f805e3a6a6ebc62f20f535563228d54990b007c6424d29886634a21d8c94f0761320e2618c8297b314145ec4bbb8b7e2eea5c1c2b51fb52df65be84e71705375636183ec9ba70354628402781aa009a6e8c04b2039373e06190d69b9b061c7e54dcb80920ce41f2836c829b066c076816d0299372625586f8850f0a1c6364daf89aa12043498526820f043408383e09913394c4a4476f898611cc644432f865e1dba28cc4c30a3109ce29982731b5e00a26e3c0510baa3cda6e2c1cd2021370e3228d7b21d641cc144885a9b8318dc23984c10c9a1eac3a591169b7f17e41984db38f8a0ea26a9c0a50a01354682b82fe90db171c4364d4f83fe0772647c62f191d34b624084509a2b1de4298854688c311843264d139f52193a683c5d521853416187869c981b19c42168a9294fb16f453e4a738bba177c60644ff852e13fa4b6c1ed1789253e4a7846f12d9253e4a7846912a129be53d8a6f12e129ae02690d2894312f42504a579e6631ba47ec2ed1859220e2a985a288e30b1430d866a88cb1194441847114ae16742cd8a7114e618ec2ef87cf1db629aa232c46511fd220e282888288e311c447e4ce98236163266cc46d1c991e362ee878c84e71194139479187e61e42623c181034d271e4e389a5060e268a4e3c30d0612271a0a5c1450296066c2574c4386863fea619c0210062044a60ec0a7183930ae018803522fa325c1b74c29821604141f04c19809a2c2a60ac5dd13f93046025804702f12ffe10e856a97eb0ef417f4b2385562c8c5fa4bf783da2fda5f1c0ed028d2f4e0768193028d2eae06a808d808a0232592c3430715)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ce4f989ec97ef39041a98d8706ce2fda3fbc8eb1caa2512140c28119d117d684587f688e711cc2fa477f89be1dfa615c02d1855454e311915c9cff11b473f4c0f81a2303a3c8c0c90f21071e2de81c6980f0d446034adda0fa2b72892d07d2249109e2a084269957134c655426d89ba09b27e7c33b1f9d315e2688c56990b00cc6424cbf8d0232fa6fbc0691bed04b633f8267025a0992197c679065d242e260890a9b87165c6e14c2b804230aa067c0cf22a500460c28010a2bb0d1c8ae4c0f87e6303a778d14f1de133668a78cd8998f453c6634c7198e24512609c04d1825463e186830711e946368c68a4506122b9a8c6c30d060e28e28c3d187061e0c1c46d4a47a30a237418888f693b3291c18889d8a3172a6418589baa30f2374185892297f741f45fd5185861a0c3c46b5179948a0c444eb5177a2ee27541888a42a2ef0c3418789a8936f26dc528831113c126de186830f136d45c64948469125543068608ae506162752579d17115e60c2c4f051738c3216528b8c30f060e274a86bc46f130543061878307139140064b484cb11dd3eae8008faa999f43041e480b9199e435a8b7c64b1f520c74567516d867a01341b85167a1b22b8c3d851658c520cf42248e4aa2c311bc49f5045a0fa2b2463a4bbd97a213145014ac79fd243624fcc9f9097e2ef24dec9bd099212ec4df49bd958e12fc4de4adb869e457a565cacb09822b6a79dcf3b2089457e1b18c00a2b72a0c8ad8f3b043a2c3a8add045043a456658084b916052f365bd8bcca08b41145e84fe38bba3b3a59bcfe3166d44be8978a13097a27d2897c4bf09962ea2821d043225e132c5d84b6f86ba0d2c837881d16dd455e3258a7f15770c3456749c395760c3c4e15155844a0bfa59ed15513a20c3c577443d969210f459e5155860e0c2c4ef41018202263a8a6c5dd1d95452e50484cb173d0aa612b82a8a22f03ec4498817806a0d0440b510d87c242aa885d1170996442a5e7c22903b9286626388e093d31a344f484cb097e2e3a500ca010982132450c4a01979e131450049f3897227ba416d10d105a27ca85ad0b51406131c4fa50b58992132c5cb49e98cf21a3485a89e8a1b727fc21e8a08a1a723ac26589669e8f246c5e3c31d12892e4e7a38b93097a2f1a80dcb5909822cf24f8c9f121b52eb680d90d31759436e86d89fea21b20b450050efa1de44344ef47d382861f4a56ec10f058e2b261ae834b18012b162638aae95832b0456284c715912b3656e84c115992b0626184c11581451e18488f6a28b0b14166810b1801450e3f382caa2831f9c60082c69b8337045744e859d0a132426389d4a27f26ec2648ab09383270456484c5137927c626484c713e144e66e089d89c570abc7155133a31e205a897d043143542ce59884cb13bd285e8598a1717992ed650f84cb1769449626e810f06a609b4228843111252dc62658b70a243430465b4c1b8baa306a88ec353055e41ba88bca0f097a27c2886c3111499442e25f8ba6938313244e04f5f87c216325dbc551176d2f66782852895072f647af84bb1505081682b8204a2132dac0894edb8b8e3b6a883c047009605ea87fc53921d60cdc86850f986a643e25d7cdd7095d2e565ca8baf098e2f3a5e1c5d3178543f61508372840b08141408260a1f314e41b390a6a1e308042f94bf7a0de2fda6d5c0ed060126462ad8dab0c4a013465748ed91da068c4c84bb7888a18a2532c12105c916ce5a38bb514ca2edc2f3853721e616cc10e8afca0b341644bf50ef861a0c3c4d949f3898e27ca5cac4c109862e5283cc34b17c123462e588d0938f271c83c830b062228d2870c035004607ca86dc4cb1725435e22f84072181434e2638bcca18310b4267814b829603b425a50b5897a27ea76bc1d51dad42ae338842d0c51429e40e8c7ea1470134656402f804600ba84acc8d0ea54246311853f211b1144837c11120dd41ee19b90c6820f1374311810708a115e61598579060141e618789c6961f12ec2608b0ea0ef01342284cb5861e32d2837c109006d4166234897299d319241418ce8a0ab0acc1808c8d05d5409e0ff8d88a037130c2608b92a01b375c591500b9b120e142f94a17a166132450b4fed861e3fba7f4c7ab20820eb460a4a5581da044a4d3c9a7099629527edc31d12713f460f5803696ff135c2974b7d96fa13942778b7e9f97022426f817694f329e42284ae38bba1d1a556c5c520d92a6e54d8aad15360c845714fb1a09608c25b6c4c51c8d2796027881c93c7278c26584c516d9278e4f284c313c53ebe7a98d029e0f15d41714f05815202e40d747f38fe605e276bc1e51039184e26e810f04da184c02790c09cff12e48054e6f83fe16a48684a79821e29e22cac6230c4e165253cc62714f138ae61982ca9c03051c5f188331959006600c8e6e96230064588470d80321c326efc0191fb5375e00c8dd69ba300646e84d6d80323c1a69bc0191dad041e00c810697ef00645fb479580321e5236cc0190db130ae00c8c2a87c300641f04c29803230a2559c01915652c8e00c8b22801f00640074d038032340a08ec0190239343e00c8f0499b300648534c7f803231fa640c0191901331e00c9158997700647f64c99803238aa605c0191815325e00c8cba976700645d94c71803231c25f0c01917c1300600c8c0097f7) (ReplayFast.packedGroup 6 0x12fc5364a3f8b8a172451f490b92162caa0a5c42d099e043c0a54b1580922e224d5c9ab097626ba576c4c116292b9e57684c115cd2c0e2638b029ccb17242e28a4c9a77399469d4ccb99962af463e51a786022f8c116c0b7045a0bfa8bcc5c90e1e0c6485850fb9fde1c626d8cdb10051422e67d83008ea30c343a8414d829a0c027d3c34b20dd1b4e3698fa6a11311347844ff18bba26827eac34f20dd1e2622886190f113c268698d489ae33f540d7852e95cb12ec2648a06955f33c4784899c953b2a74190831d15c92a7654e8319155d2ca61a18ff1165133468458dd709612e263f9808f014a40a22b3c5330ace33442a44ae98bba35c2518c67121f526e6518832117122ba24d6c9ad061a0c3c4dc4bbfa112098259bcb37177d2de65bc8319063a2a7a72ace5522f125ce316862f12e52e962628ba49cbf18b472f519991da251a2fdc5fb099212ec4735145a28a07940f59140a13f16a42f545ad8b5a427a6dec5570b49366e7ca8d9b1b79464e2d38be69ed7164c7a6c1bd10153b1665781ed0c4a3c7a736c44d1cc138ee77183951dc1001e7b58ec51e9a39b40038e3a80b7016c72b518b80660dba8c2c20906e527968b783691e1e21bc087826d13ca11428b7c4dd09be0da203dc0a900f54586188906ca267253420d8954a227081c1b94f9b8c4e10bc83782ca85c332341704efd89f210745c38f9a9b2f365c77e441d883a10644b24f9792ae256427f88f89de73bcc6b94f55930a13bc4c64f1d809e0db2235c46b1ea9304e6008c129e0316a45f3446b98be11aa77ecf751e023672779cf23072a3c9a6b5cef3222635ac1088efc9de73c747cb8ef2a23b01348844d49809a0dba5f7c25106092f6e2ab86008b5b2f6c10885ac97b73d146a48f58971b29dc5f78bdb08ce2e32300c60106dd434e0198023022542e61568cad20eb0c040268a548d3319d422186988aef15dc621504d89160ec4733501da29e0ab46ef4fa586863fc4621400d807600e40064fa1819206a2734c04d009e0b326dbc6230c3244ca578cdb715e23daa6cdc3951f4111ae4ca846b1309365e7348d9b0726365a734c3971cd13e767d28f6b0bf23e727d4cda11f020e547bc4e498c4a14fc2a08c13a0de0b1a122c1e104892f3616282c7009606e2402c1ed18260b323fcc80508de1fe2399c7330c9d27ae5cd84bf13d5283626184bd0996283252fc9ab0996297a57cc46f12fd273657c84cb097a273257ccaf9097e272257ecbcd165a12fc4ea49d195fa132c4e84bbf93ae12fc59c48c3977e132450448399ce220e425f88c29a0310b431c8339096927be25f84bd13dd2ef668083e118fd2c86745878104fe0e0211fc23f196d28be7458263025e0734039804f0672343c3fd8b211c1128ae51584c1145d286e5de84c10992286a5d8d01d098e13045d84da380e63666037907490db1de43a585470c221102289c41b0b8e21b428c88970c0a144c13881852099360e039806f04c92fc61a881ed1c820d943ca4b3789922cda5e6c4cb097a276a4d6c30f061a395423489ac93d319d44f44b7b979a2dec25d8bf08b5b36646d185ad1b0532760668062978f130c57b4b378976276a1a6c1ed1c820b141a6835f180129d653a8b36953307943ca4a279c8232bc42bc35306ce300215cc2b904520bfa059cb6f03ca02ca31cc42d193a117a17cc2f9123e215c17cc2f90c72289c3258fa8944f289c31c82f9122a11bc1ad890e944f18e4546891a91f716f483646399532289c17c88fb178e392431c864f0f564614315835b18ae42e41b0913e9c9323ec17c916106b624e25e3d19911f526ee231912491f718e417c918b144e26ec523863911f6170c7248355158b3d6c86948fb8c72193c3d5862b11ae42e41aa88fa93770be4231864b1375289e18e8ac5178e447431c864b11ba24f451384c9230e16f4723511d863a4472571c5d515c544765628bc70c7224f44a285bf11ba13243278e471fd2461a5e3c2f908c6192c8b7911d178d462e7ad8e5d9cba25fa5e3cbc70c723d6a8b7c64b22de07b4720835306ce300438d516f8c720be47ad8100a2bf23a423688e4a23b07b472080b3223a1c6a89fc96108de253262bc8e508de237a562c64b05f2118c4dd8a99a2de0be253cc64b1521289e0f68a90937713740878a7885f30be448f82f910af0c744a442f9a34e0be48c980b1144d0be68d38ac52326192c177862b10ae26ec32985bd0f561de48d48ff3058a462c54c8f8921720be45578ab518ae457c89f51a983be07b48938ab8958b2b148d3c29b14f92b168c9864b05de215c32991a70f562ae43a5919512da31c455880ff06a22b1422151a78ca61eac8d2c77919e1464e8c9831d2349468e60082c4a327468c8c9864b05de46a432591a6a35307b4609896ca34f39040f6896d223a0b128d1c31d2346469605888f6a347464c31c864d0f621a8c32582ef1c8207b46388ff306a20d342ee832115363d4457251a183d21c6a8cfcceb233b3a2c3f08780a333192c1779195a0fa0d4c6385193978e18e432687ab0ef2449c0ef864b05de3fcc01e4e1f84ca387c133519195ee106c581515d992e04ba80ecb9709862f42645ca45167e2ffc573490b92162cba1e9cc8b07a64072605ce410ba6156c3128c0a9433132450c4e55861e0c344d54c0ba00e302a674c36114cd)) (q (ReplayFast.packedGroup 6 0x8de2e18236934f1924783495f9c0241224a7c5412121184e89286128953061c254450b89c2142a15ac2b51a6d140677a85009173140c5e04895806604143ca48059cbe391a3fec5df1ea112ce038807509651df63388e71085a31fa38dcc97175d1b762e485c714851a9645c846f1129081602282048d33133c0a18d008b2b16f41ef453da24232dc19c8cce821b137400f810d0fe514ae28083c918f9141e78c90e288bb0ad46a744438c920ddc117849b1f6202ec2ca443f89f23e0c7ba8f7f1b3a0e545be438f92be11a44b04367874e149a13dc5c90b8e28a2130c5070bf907764dc8a9b06f22aa20e2c27b08b904b626583dc816b192c0ee812d05f2071405a8bfb1769071615590071c8214ec2b88c0b17f619cc0e285990c922c8c61787fd0f0107162d38d51179e2e2a05ac1dd05f20aac09690070c9615c46058bfb06ce02d42cc864922fa26ac61740b58c96077409682f906ce30b432987b10d461eac820874b05560b2c07f8c0b17f6174c1c786c1038a1a5488d84b708863b6c13080b4838b192c09681dd18160be4616838f0d822fec15582cb01fe0d9c2e984d90d1210fc270852902de07145e1443f8ca61eac3a58ad115d2110c35284c7084a36445d043678556401c720853b0ae2137c0448e8b1aea1e048ce8cbf02ee09fc1538b23025e029412c4205977e02340538232825b192c0ee8bc5025a19cc1568a7920ea39048d991ad08922e0a096c64b03ba2f1402685d3025a189430b8539236214f407582f9040a0baa096c64b03ba2f147208f1f06ce1664096836110ae0d4c2248ccf05f240d404f8cfc825b2f144028e2b0c9246ec0968cc3013d0d9e0ee8f1f0c962f1402685d31aea169c8d9877d177e0e9c7158a55057e415c5da86dd1ad507761b381dd229e14ec65682ad0ce62fec21f852b14f2192419e87e7129e166434c452b83ba0d9c21f914f0a7632b408282ad0a5616645c58a790d33109c0ff8ea3201514ae325836703ba10fc8a78cad055a19cc5fd871b0542192419e87e703fe122c6b5443f8c960d9c0ee914f0a7632b45fd843f1aea0144533852b08d243643d58a850c56455c387452b88c62ba456884e10ea6059c294443f86ce077465680ff229e14ec3258d75134e194c3d5874b0d3214ac2218ce3087e131c2128d25173514ae1b3805109b2194c3d487c9229e14ec6568bfb15d218cc34884e10ea6059c29585290d060e9c2ad49a794f20772482cb3306322bfa0eec36717f6269c53b89a7120a11a41b382f905560b2c08280ff200e0774324853917f62914786867f19fa108c86c87ab0e961104542c4c712c129de1ab894f94ee02c4542490586ce2fec4d38a7f129e2412522d16522fa26ae64b809e934f0d9c17c82ab0596041407f81dd0542401c5fd89a70d4a108c67e809f064a325c85781ff0d65269e482894f063229124a7c31901622d02482ca3901622c1a29dc6250a7614f48a141dd86ce2fec5da869906ae077433882dba06a027a0eec36705f20aac16580ff185a194c3d5874b17f6253c21f84230d32401c08282a1120a18a416d81dc929f194c3d886a30f5641048d48c8a920b153c8df8c8083bb07745c580ab219e0e3c6b541dd83ba0e9c1b9469986ce2fec4824367934e14e417c864906ce0aac34c8bb11e191a6617c82a10c960d9c155869909160ec48bd8d6a8d330d9c4a782f906ce269c4e386490c56194c3d5874b207603fc8dd86990ce226ac7c449a786ce42e41b38bb5134e0d9c1ab89c71712299c7c441dd9ad633fc0ee49a786ce241632582a10b4e122c1d88af086cf0be4325835b06a60d9c4828673229e3fcc65691ad089214f48888c7f05b60a842d38372920b0be41ad83610556192c48286490a723ef481a809f17a124164e3835b06c2428432582a119d2169c0de906d06e6366482b8ccb002e24144d3503b8c962f126ccd1ab13992f468b28bc497630d7c33f910905952e2641681c721692cfe0398d5f0d0e3662485d1b90fe6011c5c44787895a04ba05ac0b517622e541e9903b0c6a0a6c48542619db61e1c145826120ae35aa3c3c7870bfe2f448c885db060e2cfa05ac0b51f1146fe05590cf814202b405790cf06e530de19e8c3688c318dc23051bd9902377a36ec27f229102d605a86dca37714e488e4eff80e601bc05080ad1dfd35d62e891bb0ab523fe47f89088ed71dac4c64d61843e35846ba4a538536294a8ddc3570b4d30de7f58c36a37330448c151a1855e46828dbd07d021e0d741a59181953200da17bc75d20821c3c17b91808553011c1544fc5906642da17bc2f71f892f465e8841b172d46d65fd9195224a0af45db477d869a169c3be4a53852e294a8d9c35b0b4e2fda812c5992061399e73382bd1ad53ef6738853910ae42aa402c2ef1009304e0ea82c503ca304a47fc90308da23fa6ffc62f1f792c563f98b1523351d462e4875095132a246d943cf89aa0f3c81247df8fd61f7c6ff87f0a363390464051af975614ba899c2bf22c9107620e9132a35b0d4c837439d867a0e726b4c5431ad10b861708300a3570c6457e49d9892e05624d6c64b1caa26b423489d8976b192c8b88319159d16ce5da85b321e6132c51043cf879e35c272fc60d1cbd45e629985689357271c59b91791355322e6458b40a3532ba47678b2b863228e24d5c9ab0992) (ReplayFast.packedGroup 6 0x46fc33081410b450f3e05080ab035e00ac091801d02261f7a02ec3cf05de168c20e877700ba013c12d860103e619047cb425b857a013c0f2825b0cc6197487a8fae84b7279452f90f50cae2c2a02ec41d079e45bc3bb85a305de164c44182cb0f7a237c8cf836913ca0174331868906e6096c4a9c17b176205e246fc5a30eee220c16587bd21f9220e15f810f12a630622c9c5a30b260b2c3de8f6a8b2745bc2d182ef057e043c60c83691856195c666820711bd10761e785a305de1ddc2c9841d009e0af44418b0b12a719742914883883a0af402783cf0b261ddc2d182ef12a6079440e88830a45254e177804f03e619060e885230cc6197422288b4883b0f3c2c985a305de190420e83691856081c1b982a110de29bc2438d6490df1a4c7dd480b803e462a20ec5a305de01741658adb0f7a107487b46418eee168c84485228b270f3c177880b06d2164c0278f35057a180419e85d50cae33347dd84b70c81164e2d18c2b0b25202e1e785a305de202c161804f057a01747cb81e5103a21bc441c65d186d21be65b8a4112a5202e1e785a305de202c02e82cb15b6278c320480b879e168c177844913de220c32b8c1b10de164e0de8593040e202a4f7c3cf1f2d220e6f1888292a727bc32048df9dde0dca320c64111be0c3c49c48838b463daa1e7c2ef079e220c33286630cba28a429091b5054245f48028207023a0dca441c953079e4494177888303da174c514876f17e232b43308a6f14623bf454d488392a60f3c3bb82ef0542220c65e855916ea01446674cbd8a760b2c2ad861b21d1220e89282ef1106155c5ba82cb14de1ef47334953879e449417782c30a9e28a44a9454f809a0afc32d86610a4230ba1e7c2ef079e1994331849d1d8a0f3c17786630cba1994150854f090e254c0f882bd129a30ba4a9c2a11979153e42b8445176e254a24ec44d1cda253424343cf879e127465782ad007912761e782ef054212742a787a503d2155c2ac82bd04721ddc5378693129a440c8028cc5199f148c54d4cc5845a051c1804cbd9856444a2a7c3cf0a5732b401e449d8eee215c1b08cb70596155c02e852309390f3e0de877705de0b0c295854f1866081c1e7880b0a46164a1e7c04d079d153e5fb844f0cc2446a295c2a105860bbc29586830cc2195c2ad862312a514ae02682c305de050473085d1197a0f3e32d854f22110506150877706a60d84224844f0d12220c2918141199e0f3c24e4141998a127478d81410a5602ec8c24cc59ae2029c8c24b7d9fb6243a4a9cde306e512765be849c929b17447dc449d92b625644a88953093a2532645cd611df532064a29179128d223600f82b7161519064ab864112b121d6446831910e9302e7718ee90bf23b725f4c1ed185915ee32382ab204215ec0f48c2c97c30aac32382c9204204245998c2c8c2f185c77b4bd184ca1f841334bcf8ba6387a5dacd87006e07bc603412b82563a4a5d8c1931a652cd620c8b34975f191c34986689093191c4244ba18b92177c5d04ba58b922e8682f8416972b137c2e88cf497230d441b28be8805f00bc8374b5f8b42294c1508b5d837a29cc7b84b4389963312468c62d11a12126349884893eb191c4fa4b3b98522ba60f28dde94cb07fc53242c985560b24810857b03ca30b23dcc6470cd219f481082ab18521ee48a242c985562bfc57482c910662cce171903705ca02dc0904aff855630b4810810b08220b8a578c8f709fe251a574cc330af70b94171857b18752a6674f83cc94cb191c5c8464192a2255431685c50c81297e1a7836317c1288e520836c941b2d0c2608b5c88cf10942338f4e8c8319042ef84e722e927be50689ee93e70acc28149ef93e627bc5d244b9a2c612e250fcb4109822d6a50cc671201927de2968f5e93eb0aac01580ab14c9275632482ab13a32f34172411b8ade046a4e5c4c7167520e64ec8b948b671e143e68a5e89732ce425c8b3a887b393c81443d3a26204ba11bc6330bba08da0a5c0b50296259c105c20b016a052c2e38679167a43bc33982ad229e32b431980ff05f2193c3d5874b208210f41878a091442436c28190f3216e075450783d3143d10f6319864f0f5641043a582f9195a03fc8a782ad0ce62d245b0843d0a0643cc85b81d516a22d7c1e9cf8f1645082e05a814b0b8e272c17c82ab139227c48858839099610b43388a2121b21eac3d890410d46082c0ea90b716460f4c50f420ba21619c44f8842d10720aac18c89d10ea6082c0a18b230b65272e05a814b0b8e42cc4fb8b489393171c836414b829627244e58ac71291272e8c3814a93930c3c8c38ac711dd08161028e1e8297052c4e5843ba1b23fa44b4414b8b8a272417c82ab1396436483687ab20820b2c47084bf12c6052c21d90009393272c51189c9143243648368fe9216927264fa89d521b23fa44e44a23816a1ae250cd06d1d0a132418c8af693ab0c644ea49cb85f2272c50c82ab1532132c2e58a229397272c50c8ac72169272e50c84cb098e3a1418c89ca95332a348974a2380362a3451190d90c921eac68a90aa9433172c83648e394323e34471449d8856127252fcd8108a622ba4d4ca5f098e13244d44a8581fe21b253cc4d319a127ce50689f294ef133c6804639899e18e2522c021153111762a0845c93df12e44f74a2983da302a4d5c40922a5))) (q (q (ReplayFast.packedGroup 6 0x12dc77580c511fa0aac17683d303be20e21efc3df16062bea1efc4c1178d0f4e32388fd14ba0aac0258b3a876f031456083af94c60e06190831d15cd0c6e2c68591081a447a141ca83018a3c0c0e98b7b0112175425b8cc91e750996132828307a509967458dc504c5097e587915883eb0bb40dd41c59472130451e41c184be13f2062ca1d018a0c744e040c5943a03140e0867505360f7c50d40c585da031450b89d50c8e28044e7863b0a6619d40fa8a1a818b12dc0628e8721ca071416a82ed04c90b562e886470ce20d5c29c8365172218a46ef8e6b1a51099650e829b1402177c7c38f211ead071625b80c50ce23a1c2e886890c8e197c33089cf056615d4425418b8c8e0bb4164409d8c8a199a040cf05183a1c341d780fc8083187402081ed1e3d01062ab8673013a34c40e9867107a208d41a8831b0d2e1acc02b82650b56027c0208dad01021afc1db818b038909963398d310d6609341068324813b19c42e981ed04ca027404f427f822a1efa0e9c0890ae2074c87a8b950172405a0e9c8110ae233ac7e580ed00e20b542b88ceb1f9603b40388e8b03a60d941a880370452205a0e9ce8b04fe15c47e581d30cfa04f43c3838083a715c46758fcb01da01c44098c070caa074a40bd1372051204e2b88ceb1f9603b403882d586a20b52408c3650ae233ac7e580ed0f02079c8ae457183da467229dc6731b3e40aa0e9c08903da2fc42b88a2917861e0429d810b06ae0d442d38037233a305c8d081d3223e32fc8b98c7e8e5b172439647f38ce60a123f5c703055a04e46ac8bef11291f960f689908fbf0d5c89447898aae0da202fc05f1ad51dee2558a328d8b12145448d2e8cdb11141b740e18dd6414c07081310c83124427c44a7894e13e2124c679049118861a88c70882f172420b460186a21fea2f3c34f19b1164e33586450b4515fe24086128aeb19b46a8454f83da02d22a1c20f22f114fe176805c83eb0acc2f390f30f1e212c3b981f48a5741043cc919689fb173420b449d8556192429c82ed054230b466f81e903e233f46ef8fcf14b91196324867321f20acc61744378bba204c569442f872a003220ec29b052e29321ffcd1b1c260e5470b42d583de079c01b400d801a018a144ce3b1ab9075e14481d70afe15d416a862080f70bb403d43cf8d060a8489b822504c90cae54581a314990b4626e8cb7073610c458a422f80a208ba139cba709de2e7a12fd09d1961096e0ef8bc4843f18bc76c42038ef2423a023c04704ba07ca0e5c573201d06be82e869b08b60ffc85481f682e70a5c14d88f680bf017c0b981af041a358422b8d40835f359c22b8d3e82e7087c10982111ced053648c831d128501ee01e84fd05860afc33286610cb601742ce859b14ae01ec0a68105021605cc6e38c6f1ad601440d782291652017c14d8f47128624f449d8273128d053652b90d31866072c4b981b31866434c0d78d6b11761fdc0a6854316d618a48848437008a3a4412f8e870436080a0a6c14d15e213fc47642038fee171431e8543191218a460a85350bba108c3c7904120d21dcc3bd85b313860cac1688c8083970a848b68e911ad101ee01e866500f613646b18f3880f7196c02e859d0b3601ea0d7c915063a24fa03dcc3321a601ea02fcc8b08ae39ec02f8d4282e70a8487a916c829b1194481410d9e6225f203dc5432239017602e867300790176177805d0c8a053403d8173021a46d429c8597035e0af41e7841d0c521a14349902d222e44ea0d7c597039632f2086c14d05de01ec0b9805d040606bc12d8cad0219096e0d781730c8a0af4027825b03e610440e8841c821b31d413690b7055e188419b88d5006e1b0c63e8049021906be26e81730cc21994344826d073623242178431009e096c1b6848f07d631bc3f9407b85de0174322807b0cca198c0d783cf0c4614e429f8203009e0db460d8866879f0af432288b5083a36dc42d80bb1885080e0d782bd05de01743228fb28397191487f8c2b04060a2405d8c531af501ee0a682ef00ba19140d782bd079e199c342807b0f1211440e5804f1b6e10c47d2407b85de017432283cf0cce1a1434181af057a05347d982bd0c8a3b146e181f1185e1b0c03d8c42879f06bc15e82ef00ba19841e785970c8a013c19e836d1836123c637803c879f0bbc02e8597035e0af41e790e11e690f3e2cb864503d62c2a0d7c52b029b0bbc02e82bf058606bc0a686650216043c32283cf093a18a440b90188a5330fc85d449d8c4630a405686de879f10741e78c28883b18a440b90d0829b06bc08782c3057e0bbc02e8645029a199c34190731831077652b803c829b06bc087814c835f13f4161805d05de06bc8a781dc879f41c41b941dd805a02b410180a11dfe0a9c1b985970fd61fc44088e790fc906be17781af0cc6127484441af857e0bbc02e864503ba199c34283cf129e06ba1e7c2c300ba0bbc32286670d0641cc15f8c1883bb0bbc02e82c3057e19140a690b702220f840d7c4490c510536177805d0b2e0afc3228c18828313340a6852917a61d4a02ec05d0ce6027c1d581dd0d89017602e814102e60b0c83891bf00ba0bbc0a0817320fa153c2d1414180ba02ac8a7802b024600b410380a1035e1f7c177805d058605043329071237d0506161805d05de453c0168207079e02b405082a71dfe) (ReplayFast.packedGroup 6 0x3c92099c0671e4e0fcc02c80bf0a0a3ffc24881cb07aa3c942558ea102a605fc0d28133062e1cc20e5c0bf014a324c03e8e9b06d5021616a80bf01ae35cc02481cb1702018c01d8f2d1ca20e9c2268789010a2f6a0e5c6a700aa035476980d71e2e3c9c79183f300b20b5479683a7065a21dc06740e781ae2f9a02accc10152004402a8f2c81b314146a94055874a15dc55e40119e4e02a46608f2b002214342848ed31e5203646b98f1700aa3c8c5f283a503960e348b98ff480ab3c9c795850d1da635cc06c8f170a123ca402a8f2501ce0f4419c8be51702155c1d38f1c81cf029405380a91e4e143476988cd1c0e036478b80e7046a090c11d8eed1e2a0a1c13540e7814a029c0548f270a1a3b4c4668e071ae600e402980d91e2e142479483f505aa02fc3c186b521062f945c08291064613a41bf855d0aae0e9c2d140559e4e143476980d91e2e029405380a9119a381c6b983f505aa0cd41ea82971c721ad435890830e4235f427183b880233cac02a8f2301ce0044703428d9daa3a02008cd7300223c9c1fa82d5017e08f43a2842107a20f5479283391f8108f616a86ab1c450046797828d1e2e036402c85e51da6019c79382d500221a9c11e428d8bf23c9a073c0551e463cac79380d71e2e0a34073826b8bf23cba073cf2b1e4a0354769818501ae3c5c6b98f2707023c54135833301cd0e0602480d717020944247855717cd0a3679383f505aa02fc146842107a202a489443338aba17da146c0d51da635cc79382d5017e1d14841838101ae3c5c6b98f27015209c41358f2f1e2a0a341e48035066640443c5855d17e90a3606b8f1704d63c54138855b1e5d0156795805507be3c9419f828d1c0e035c78b827104d63cbc78a8fc10ab702141438b80851b0b5414686b50d5608f2146cf2b00aa35cc1ef8f25051a3c5c06c855a851b0cfc1388f2f1f820f4414687828ab70f7c7928f2707ea0b5405f80a919823b4c2ad86ad0d5e1bbc393842107a23f4c2f283d718a63cbc2be8f29095a35342b8c1531d41156e16a8e2287bf3c9c1fa82d509721d1435583df1e2e035c260c23d1c0d12e616a8f27017e10841ea8e0701ae3c5c1efc2710971015602a818f9c0e035c0c78f168703014c3a287410d5600440018062831f3c9c2fc8f2f1e5a15cc2fb40559e4e3cac1fa82d5017e02a403383811d0201540c787310d8e1d0438b842107a20f547928fd3092213dc22a8c531e510e0605480a701420e0476991691ae60f7c78b44b99e5e009479643df9e4e17e45f280251e5d0e060338f271e560e0400883d380a635ca1d7c235048608ec7768c6d1e290e0616a80bf0d4e3e646b942d59e4e02a41c882d51e520e4c7e18f2286d73944182c2831e490b5677980a918a50aee1cb8f2d004a3c8a141c14f02a63a8407686ce84c3418c03f823504763bb41438f14847b388c6b9421d9d42323474041ef8c5a171438540cb8dd2032c288889e838b0fcc06684210e8a420c355887282fb022466440c582fa03140e2823500a20e020bec17d018a071411a805106d60c64182817d838a08d415081ef038a12e414a8235018a014479d915b0b2a13040be41ef83de03140e2823500a20a8410e8ae7075e0a542ca85dd050608f41308597037a0bb47ac421d818a071411a805105420a5c18c8a1f043a16542608a0c83df071411a82a105760ebc0e280c503de08d40288ae7052a12dc77585950bba0a0c11e826105aa06f47b842bb87be0aec1e944fd85da3d5a15dc1c5052a03140f7823500a219c4150821d09821a5429081c5048a165415d44c18c8e0aac1768fcd1e890f7e25b8eeb03de07140628297143e16541228a0d20360bb431043d3875e0f4c260831916810f4e1d7831916b50ede2cb82d483df07bc78180c507a62b0418c83b687a70c740f742078c8e0bb41558c2d2042012c10343b79a4a0f7a1d7c0c5038a08d40288b0709822c5a1b5ca9f09822a92122c29704890a161e187e684c32bb4582425f8cea1774130912283cf06f47c341c5818a071478181e71a4a07140f7831907bd079e0e281e705f22e620e2c1e7038a0dac12f828509710dae2ea87f30189097e0f381c50632097c142c6710baa0a1406243158baa0a1215dcbd709823012141cb0909822c620e2c0c500a2071418c8d3c83cf079c69e828314560314028831503890a0e14180c5096e191c6af88fd14ba0aac176810b020a081e59982ed055619c45de8a651431079e14181e7075e03120f3c0c503ce12dc77582bb03a62b2c10383059562130455b4207818a079c25b8eeb05760a6c1038acc857702245ce86710c8e23f415581e51a05081e33a8a5883df34e44e58b2e83cf079c56083b7175a15c433884b7018a446c77582bb060a2e2c0f7833b067a0ce432a86450cae12d467d820720c90c1664280c48577079c560830505760e02182c3b7175a15c433884b7018a446c7758b8b1b1a0c140f7c36b1c96021c65581ee860b189419b81ed0609079e1db8bad096e031477582ab03cd0c162e9855b0cc2197c6cb41ef810e07bc5e741e78c8e0c142b884fd0276079c1e991bc8ae3361c2ce917c83cf079c0f791bc89fb191c27e81e7182231ec6ef44fd8c8e0c1433884fd185e16746c38dd71e3513f601083d3810e2f3a182c13d05660c1464282291b0a46f21dbc3b70c8e)) (q (ReplayFast.packedGroup 6 0x388c03fc3991e4d011600280c3008a01fc026844d066e1eec72584d70ba2375203fc0d901850116226807f0072011406183370742073c3bb80cf203101fe002800f0072023426b902f1ae63304849825101ce097478b8f151e5614946ab8f2700fe3b4a061c0051ae614146608f2301ae3c9c77983f3019a113406183d1038a10842ae87450d563cb47118fe51c0e3bb41f584d70aae32e42d240e78a36147412e40c3819a00e40028505001e31447258e070672388c79286af07aa1a2a01cc0391c0e05bc769816b1d4205fc034814f000a141479380d1034e1bb437886ab0e4e030c791805907e61f1c6b98ef31fca03841488eed05523c5a061cd730072381c0b78ed302d63a840bf80050a0a053c79380d1034e1bc439386ed0d5613640078cc101863f9477687b7197203841548be70746309a070c3d107ca090c21040c3866e00e4703816f1da605ac750817f000a14140a78f2701a2069c377804500de0e4407383991e5a3ca4226851d1c961f040678fcb018600da01cc005029e14146b980e11da603bc75080711e4e00e41c88ef307320cdc7948c7114d500e60608e2300721ab479586ef1ed903be0708077000a13646da40e789b214bc85d88d51de503860a781671d420a346b980c100a6019c7938f2d01c2032c1f983f11e463c941d186c281c33c9c6b980c10d621a9c6888e231e4a0e443618ef28197061c82e80e90e621bdc18f8d0a80fb388c0608c2480ab33e411240059e4e08ec79480050a223b4c76a8e811e4e08ec79480050a223b4c0a98f2b01de0e440708f2308ae35cc02a8d2309223fdc6e68ea109563c9439580e707a2063a002cf2701de001476a8e8100fa0fcc1f88f231e4a0e8c03a808517cd01f60a98f2b000a08ec794807d08ae3c8c2058b6280fb001400780e11e4601f40c380ca834b0f5470340e1850e03ba065cea102ce06d203ec23b1e523c9c07783911ff200543538c9d1ae5005634d905d06f6005408c40059e4e3b4c026823b1e5203bc1c88d73000a01f41358e0680fb0344007808d07a20f94792806d07e210843a286ab1fca3bb484980cb1e2d00166b98f271da6054c795823b1e5203bc1c8814f0072381c0b58ea102fe28ec00280e11d0100e606880391c461aa435690990dde01f46888dcf07a20692002c14f1ae6054c795823b1e523c9c077839102d63a840bf8a3b0dda1bac37786ab20a633dc002813109223ff479181cb1a45054e11d8f291e4e03bc1c8850907ea054c0a78d73019a06e47698d4d05061bb437884530d561c9c7918e231fca10841d18e071dda0f441548be6837306e414642839a9a1bbc691823d850e3c8a0dcc23b1e52115411e8f2682a73c9c11d8f290a1201340a981b905050a1e1d18f2c85073a0422a897c84d7054c52a857111d108f6284897c8477035c07741d9854e3c5a077c0ef02a629bc79440ef82a6121a067c0f101de0cdc66080ce839f3a7402681cf0f75030e35b80c900a601a41e8800f1dda30ac0618213004a381c78b8f2f19860a8c1fe8269051d073e19b8c0111260b120a9cf27089a3ca40a981d9039e2552115c4550455073e0e78f23066e3c9c2268f2902a61424115caa11e5507661cc8d7280ab348c02a8ff71da637345e98ea0839f11347948f270726054c0e5895082a73cb41c8844d1e523c9c21c835506960e8c6b98f230266381c5d58ed30a22072c4be41339c461ab435786ef0e4e04cc22984571e563a0476a8ed30a22373c6078ea107aa1dec79241339c461ab439186a720ba054c23c8f250a2214247698f2b1daa1dec0998e808397114c22b8f2b18623a020c7cbab1c0d054e1cb80e68267373475040e7963a388a072c525036503661d28f2c81af0e9c79640cf9fea0e2a052c195204242b2042c3f707ea3cbc64c8f2a80ff061428683f51d721bbc44f400f801e3cac347852d1e5d003e6b9807f1da63c9c05480a500a6054c7408181001e3ca428880551e460cdc7fd83a301ce1a9c35686af0dde1c9c68f80cf1e4a03940ab8084819f3c9c05f806d07e212e4398405588ae1e42008cda51d41003e03f8ed302a63a040c0805300223c9c05f88d51e460fcc09980d71e2e01543558f7b1e2a0764067806d00d23c9475080f9001d015600882d5017e018c5c0803b00a9033e03f8ed311aa3c8c09980d71e2e3c9c1f981531d020604029832d019e1ba406c8fa082a7004405280f50556049a03fc0a10152029c58f8f17014a23347038d731e4e01fc1e881ca80ff0b5471186a921320044053906300fe08d411d8eed1e2a073c156822a81cf35cc16a8e2301cb039c703405585823942008cf2702a63c8c1f980111c0e01547948d7301aa3b4c06b8f1705aa039467b80030197014c0c180cf0195039679380111c0e015479480d51da6144406b8f17017e1ab437780e482a7063c008c23d014202a400880a702a63b4c58f8f171ae60b541d7906284870fc4792423d87a2004479381cb87aa3c2c79241539ae600e402a8f2900220b54793851119ee1aa435686af21321bbc3938dcf1d42072c1e883d502a5072e16a8f27017e0294649807d084239441f88304810b0a0c7284055810a01547918011015204cc66a8ed28267381c6b980391e4e0fcc16a80bf047a1ad436d86ed0e6a1d1471186a7026610846e783d107aa069675081539f92) (q (ReplayFast.packedGroup 6 0x1bec24b8214807f0bb401dc299061a08d47f982a103be3374396402787461dda012c18922a1004663f86de801f02d45398f4c801b142c2018ee4800b00341438004801b001419b8ffb218e00142058f2b0d1e3cba002c00f1da6003400280a4801b3a04791800d1e4a00147288d730076004477980251af900466b980111d023c8c22d84571e563ca4779800f1da6147c0cb80051ca200ec0068f251e460cd41fc8f27019a018c353869b0e423ed474d83bb0bb6124485f8f2e80233a040088f26804b1ca48958ff70d5e02546514015872e115c03180150d4d00461e8800d1e4a003c76983d51c0e01246e98027029e3a8400880cd1ae500460028e51001a3c9479183f900b201b46b98ef30076018c06586a6801f0f4c0088f270a1a03440068f2507f6061403680051ca2009484287c720d6053c0a88ea1010200fc703800f07d20124793800d002213840028e51066e01147408d7f00ea3ca47978c530bf202e478b858301c6331a022c00f007e381c024808b1b1633646224025808a0094740807f010241ec797827100fa3c5a040cef30d563c9c06880051ca2318c6b9407f807e381c024806f00223c9c28680d1030a138400680051ca2003c37681a70352053c0a8829301160fa47508f17049a095c0798d8b0e36439c257402584d2003c01281d880eb001472880dd008a01d4008407d84d200fc703800f04ee104c78a40259e4e17e40128f2e80eb07dc83d8f22804b001472880dd00223c9c28680d1030a0a4c79681a9004a1bb4791906b03ed011611e8391007e381c0088f270a1a03440c2800d1e4a003c19a80d71e52114c81f872921061bbc3a28075147500460068f2500220fc4793401180223ca403f8f2f008a0aec6b9404580fe3cbc0c180111e523cac0068f2500da0014728800f1ae600ec0648cf700fa1ab413a86ef162201142888f2680fb014c03e407f80223ca4040807f1ae5020613e8183001a3c9403680051ca235cc029803b019201f682d8cf680eb053c0708c5080233cac46a8ef3000a39447958d730076032403186a701d241740068f2511aa3c8c1fc805900da00fc70380751d0203740c081170e6200440cd8ea1063e125203acf2b007e381c46a8f23000a39446b9803b0192018c353819d03060046037800d1e4a0fe419a869b06fa0164036800f0e6209a405e840f002100fe00280751ca100462f08f2e801b00440028e51019e381c06c8f231e4e00fc063815702aa3b4c7508d731de60034353807d1d0206bc0a48f2a80fb03cc64840118022033c7034011800a39440088ed300eb055c01f4011800a39440088ea102aa00fa008c3ab00223cac2558d731e5201d47918397080e03040028e511e4e00fc0a7816102c62da47ef807d1d0101d61d580111e56065c0078d7300ea00140468ea1095600fc0a786cd028e03e4040408d867e001472881550186023203ec50500fa3cac2558c9b00661be203ec45707e606bc3a087550842272423d40119ae603047948f25000a39446b9803b1e4e0e6403186a700221a6c792840508123c8c79784530bbe1002008cf291e4e14246b9839907ea0014728803b00c61abc393842107a21a9c82e8d7f1d021ab4391807500a6003c1e58491196e004405e82690f5e3a84079807d06d245f43618d0f1e4602d4229847a80fb35cc7948f2707320014728803b00c61a9c3b2850907ea0a1c7918453032213da008c0051ca206540cc80111da500fe0028e5101be3c9c0028e51007e039c794807d01de35cc3648e2281df0e4c0618f2280fb039c7948f27000a394401f8f2507aa35cc1cc807c81cf3c9c06380051ca200fc6b980e71e4a40f468840e79ae63c9c06380051ca200fc03b80d91e461b2421740df81ba037c10e408d800a394401f8e2300fa0f447e9877b0922023475040d987421b0a067c00f07ca314403a8339228a413a061c3910d8502360028e5102aa037c35380e9031204c2042c023079101160028e51033a065c0cd8e811da63a840a88c4680730b3c17c40098226012c7f940059e4e002479180451e5200e40078393000a1d1435580c31e4a13041f2808c800b0024791808501ce0114794839307e6013401c80050a0a35cc06680cf01b210847038f2507a2388c72583710d5a0ea437787230aae052c23d845308ae3cac740877b1daa3a846e78ed281cf00e486940d9800a141406680cf034a1082061c0451e520e4c84181cb1af9021601c800f018600cc19c834f1e4a314470383d5010a35ca061c4391e460114794839300720014282800f1ae6033406187450d561d5c7968e231fca11f47038eed0c9602342ab83550b51030e06680451e520e4c1f980050a0a033c2108e0707a204ca004cd731e4e002470380c3066e02141ea8f25080a27147964085808a3ca41cc8e230d5e1c9c35686ef0d5242640608039000a141421083f507ee0fc47958f2f1e4a326c03a82611d423c5c6e780851da500260228f290072003c817808d07ca0f447938f2507e235cc0668399019e1d143a186ab0bd23f940318eed0012424c12883bb17ce00942d640c3866e011479480db01d603b47408ea1030e030c70382870456046436a87271ae6033e01c8f27001e02340228f29000a1414066839901c1030e19b828701d63a040768ea1030e036c0228f29045604647fb86ad1ae6) (ReplayFast.packedGroup 6 0x7140df81c508c6192c23580c5085a32dc738867106aa0d2c1ad818b2086052c34c8f771ba218c47ad41c5818a118c4648c5f018a07140628987097a0d544b241c5898611dc236895106aa25820dfcb8715a2177480441b9853625120dac297053629420d7c0ed187e059c00441a983da0b120d2c57b02a9017e45d805f0219067646b88f70346240a0afc30d0b9a1c1c0af8e8c800f01c4039806f053e001a0cdc6452045061631687c281c724d449180e3125e0a6c2ee85bd0bfe1e5c3e48ecb1255038e0ca86930336248c0718195230e463c49a867909021214494817f125614fc23381bb0ede24c2071c19501c61214349819a81c706540718931030a249c49a8b85098e132c494857f11b506160ca81850a7e06ea0c2c0e31262248c0ca86931f7623d40f0818481c7248c0bf819d032a1a4c3f8829b01c624a40cf892709ae17440d281a7223623d43a885df007a127449941a7864a010415041a5832a12ec264892d11b619c45ba419f898e2b82071c923053605fc0ce819501c6236c1b089270b8e2d0a0cec1950d2618bc49484810337407c01e419980fe41e20cac199126206543d487c90f621a8c3d590410ef224ac49b87ed126a14d42ee9123224e305483f804309e613d411b81bf0c05066649b8199126a06543d886a30bba105a0ccc54f11e9065686c8936831f172c3bc84c7150a0e2207cc29b01f1062e1aa853c83130794133418587b224d20c0c97b097e23920bfc95b16fa17740c088f9052e05fc20b87990ef232c44ab818512b2165c15084fc830b060447c84170f3241045ff856b075a24920c0c17f127206144ab85dd030106160c28939053616f40bf859712b2176c2ff879b0ee6190c487818783da23f20c2c939053616f40bf818512b2176c0f385ff0f361dcc32182ed121d061649c817f030a1764818895703032b4c0ef88fd030106162ee817f1f0e0bb40c0c31d121d05fe0bf895c81c316f486c86330bba165483687b116da2b4413784cb0d4603842fe417f927205f614d859480930bb402441638a7e19aa0b0c35b09021a4c26a907d021e02cc16885d7218505768228add021e0af41c441578ef221b4400854c82ab0bb45f040138d062f44009415385560bfc3a98ce51fe6073482b814300962862059c47f0165054601587ea829319c429d41478e2a1b12099c0c71a2104c619d866c81eb131c22040ef861a03ba052c0f50149048e2a09026823300b45224117899a141a07cc5c71e2103be2e48c7281d3131c6d840e78cd20bb438a805c81c714fc8ca40e181a60fd413f40df8c8e0bb457f40dd85da21244ea818a81b3338476440d7a1b21eac3ae849f20d900be0118c271959008e156802f169e013401182f91296029e18e8920804700bc7c787d3014e0b0c01182ad229e19cc59185a71aa22f9a053c2ad229e19cc06b8bbd152100be15680a701b20bbc324802f0b5203743398cfd01e214e41ce40dd814e00bc2d480d90ce60bbc156844919f900be06c80a705860bbc01182ad229e19cc1b981ff01ba31d401740dd81b2008c05382c306e60ab417782ff06ee40c432486731831036605382c301af008c15685a71aa20dca053c0d7014e3fcc63781cd055a03640f691a681b3295c0118f0081af037401182ad01ae0b9c8c940d7855a035a053c023021e029c06c80dd81ba0ab417040dd85be15e206cc2ad209a035e6a880cf8c920b92053c10f14ae4134011c2a100463fcc1258c6e80470ab417f82ef05420ab48a78673049608a4656830101da008c2d485a721f2013423286010225008e150824f049632b4156830101da453c1778229019e008c1b482a1182e453c156913722aa093c1258229195a03b40678023014e17cc63a8f9b20de2f8c0a58e7d199629cc6cd895c804732b48a78fd51a92008c8ae90d2819f2fdc3f283511769032e2cb903081930bb432382ab037639a458540c38bbe437203fc47f090601fc4ca8463018603241aa896b0b8e225c3b6877906b64114721899a819301fc241898508fe139c4ca40c380fe120c4c2847f132a139c03f848308c611fc478835b133626542e2862d196a252a05ec3d1041501fe23f807f1326118c4be8e4d0f521f243d5904114d2448c2ee898709c231f41d585b1018501fe1ad8463019602f43ff89830c6619343d487c909d61ec435187ab20821de4893807f182a448c53e825f18ca421c20f81bf05e613b435e40bd88c618cc32687a90f92032423f8483229a45ac05e86711ce210b44b4899d05f208fc1a48b8320dd02f623186330c9a1ea43e4839f0bca45343d5875d05f20b3c05e898a8197118c319864d0f521f244bf914d1331032623f84630836130c2e386330c9a3e247ae87ab0f621ecc2708b8709ce1cec351876918fa200c3ff8f110a320eac19783db02ba144a061c47f06b6263a060c7790b6502762cb809c817b11b473f910f09c610ac20a841f09521182052c2d7024502563b589a0811b383c1078d208117137c2ea817c810311fc059811116de00d40f291a280ff16f42ee855e80ab088c02a407d89de2d4203ac6350e6615a2031c19f18dd01263238be912e207d403180490591018e5f48be12042018c32382ab0b361ee44e84063967e3a72024cc2d03d6079481089d5020a2cfc50c8b2322820d0453d8487087d011614d85c51d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x42ea001c693000600540238521041e1dfc02a409399da08c415782ca80ab297401e404780062dd42dd84d90d26019c03580550902024c29f8ce5059a0b1c313861b055e0ac4334890b0aaa30f402391070a3e2d343618c2307fd01565ba861300a9026626c81691e71015604c8368802b000c26c86930e2a121400a919b013601540b4852e80ab1364036806700d605ec0d68e151a3a415c02a8e0b0422388204dc4850d263f2429340158e2a2dd477781bd00da019c1f183eb1c6238dc2fc8e2080072dd4349809b090a000c00a8b7f07c6059c6fb409b821e042c5ba869300da019c035809906d20dbc1f183eb041e38543bf897481331a4c2a985590a7e42f4334409380ce01ac43b88451122223c1868295076a087a00ac4d902de14ba001c693090a407c26c91af0006059c29740038126000c04d809900d2019c0bb8df71bf2345c08f8ddd1ce600546fa420f80da019c035884d1112234c0778ca50b69082e430831d10a105267048148841331045554203898a130c41341f780da019c0358c83194216d20f8c02b0066304c41941e783ce267c32382ed0556354417141e7928e07c40f3817d1529079e4a381e7016a077c86c87ab0e0e0aac82341f18a9e079e4a381e7158e26720f3c17d181106060f385cd0c96060486c87ab0ef2043c7218bc4830318cc0f8818103ee2a3c4f041f78c66060418c8a8f13a507c60f38181046a1514325856121b21eac05e915f11c207c411081f7150240220fbc23f06aa008a0f8ca8113c1079e0c0823503ce0c3418481f10ac224bc6e0918c83e3277489c89d683cf03140ecc5cd20d906060f083110b9a201426290d90f561ed43bc871f224e2d6c0afc15f220902f605e8181024b436410187aa817b02f40ef818105f2192c2e58ecd03b226c44da863321b2130c23986491c8e1ecc72a8769181a067409288ff0a2907662e580bd03be132c402830f11ed06061e890ef1eee06044d98a4d065610741e8862b06621c645a3870e8303173c1e88f770301073e6cb817e838b00dc62c9060831716942f5413f80de01cc03882fb213620fa08bc2b900a103d610480bb1b2900a6014861101e9041e2ab8fb282031ddc29140d7961a0c645a4401b8036118c325811701ae04fc0838101224a153c8af88ff0b864582083c1c508c6045c0c580b509aa041c892854f03d207c40e7845106b61fe440e41cf8582469c4e341c5827e006c47d418b827e006c47d80d715f205fc08b84d5027e041c00d846305f243643d5875d03160d5408782ab038a0d74228918305a22dcc211812916ee3edc13941c584da41f40f28b6e83172cf4877914f05722dba09fc11721ae05fc06b835b1331035e00d8aad151a435c0bf810713160be408b801b0cee04fc31b842b21aa193c06b89f3126904fe33b90d90f561de45a5830f02ba282a08bc01b150e045c82c85bf20da062c5434117950e02c42a78a7e820f04fc08b8107071e170400d906d0317192c2ca8329159d04fe08b810708c639c465b8a7701da04fc0bf86331eb62be405a8353112504fe2318cb7020e29dc076804d1ce2006c1a5835b006e04fc24c814b03ca1f540c0d0ef20d904fe5468117820e118c54390d702fe0d6c4cc90d90f561de44648cb7009a39c41a58a7701da00dc1ad814b03ca1f547214107820e045c32583b1027e0d5c82c413f827e006c2df90d920da1ec457189ac827f18cc86c87b10d4604fc7ad9058827f192c56781d31fc61e9a08bc35506c205fc5468af8820f2a1c86b835502fd006e083801b022e192c17c8acf1a4a0c648b841078036118c46481168037006c0e28181097a25a40c589608037118c08b813f038a0d540bf846f05f21fe452f834f0a8a19d4325801b1302041c3248e6e838b04fc2318117038a0d548928e5c838b04fc2318117224a060425e896683030604319864f0f561de4678898a830304fc08b89bb131104fe4b784bd071e04fc325905906ae0ec209fca8d150d045e09f811703020714477817d11b9071625f898b097e18dc32787ab208211bc33c8c61100e03820c0c117030106fe2ea9166827f045c09f81bf038a281c50484bd06c227aa0e2c1bf099612fc5cd836117b906fe57289f8827f04fc08b846f037e12fc4b784bf0cf207141b088bf0397230407041c5897e132c4b141bf91ce17ec25e88e106c223aa09fc117131612fc47741178c96045c09f8b8d037e07142378beb14160d842658ba2838b255c4f3836116e106fe17c84630c96045c09f8b8d196e013421686a50ce219d486c87ab0ef2151c2a6853103be052c1a78c7f155d04fe5468117027e05f423a413f98ae132c89f83611cb9045e08b8637027e0d541ad8ac5200104fe08b8469037e07140e589f10bba0be486c813f15a21ec441684530eb214dc457413f8a7212dc3248ad109c212cc09f8031003e0adc6ef41cb88d207141c8867906ae22ac4ff88a901c107165ea8357216906fe08b8a87031718dc7ad411788c6062c08b88c3151a282c2648bc0827f04fc2cc8b88827f04fc85a4117837e118c0c584b706ae052c85a85570bba045c09f88290996226a09fcd6d016226a208bc357086a045c0a1813f15a213843078bd92251062e3388e71196e10b41aa818b009a0d2c1ad814b0d3200dc6e881d10c62452c33a82f91eb61df400d8bec837f) (ReplayFast.packedGroup 6 0x21e2de806d00ce04b2019c203010e16f40fb8033104d021e41d88a302ca316c633403380da01ac18781650dc61b9c3b38032810b004c44588790006209426585c100da019c03585b50f261cfc1ee4013903e000c104806d00d613442ea8cb90026221444585b50ece1f448a6887e8027207c26880030412175465c8013086610b40628085119e22dc273863d01250216062806d00d616d42ee87670fa2021418788351d9620aa042c06d00d616d439b85bd1a561c2c3178cd906ca22aa009c81f09a2000c10485d5197201b403587d30026181c306863b0c7e20540428087069e39f40628ca910bd021e3e980130c7e18ec40a80850c621834303881f09a2000c10485d519720194036806b010e0314654808e8027004c270881f09a2000c10485d519720264062834f06c6336204cc003012701b403580930f1a16d2049c83b119e0c3c0d181650dc21b9c37287c90eea1c743488dbf0a2d023e40f800300ca20ec467885f02ca0edc3738d4511a5021e1b18c592219021640f800304120194187882114ba23f40258b228027134425783c319b20d8c1ac83651e6a428a001c81f0006004a00ac31d10b1004e0098051010e0bb4043801500d201b40338e25010a3aea043c087011d005600a808f002a021e18c820a802b021c00a81c30c8e2aac032806900ce297408282ed055623f46f98e9f1126394a043c015038601a40358087011e0bb4754408f838a2182043c31901c50156033806b01de222a01ac5b5111500ce2db86090cf50056019801500aa00d4023808582d6297201ac055006a011a02ac31d2269011e42a831910a100d6033806b05da3842019c0150026019c86586d1093608bc02380b7027612b47d886470c8a049c1eb8815006601543478e2f1bd2116c4dc4033802605ac04940158026005424d8013002a1b44034822f046202ec01a81db1aaa20541eb8033043a139c08c40339d8e3a942b18ec0802b005403580691d6a004c1508ead0bf23a9a00ac06900d63ac400a8ead00d201ac10e85091d5e197c7594015802610247028aab00d201ac756821d0a1a3a6406a817107ce0214047401380da00cc03380870026047c71b4013810e019c0368033002637dc08580151bb6379404c8e330232116c714814900ce01b403583bd1c290526033806d0ae638d208fc0990291042e00a8013010e00cc04c806700da37dc6ed8de51c66042c206811f1c51042e036806702d100ce0098015006610240b7810a806702640098015010e05e4702818d0356098c89b8032835701ac0338e051bb6378470c8fd3023e3d22019d029006603b47eb8ceb078d063605b843c8217021c04c810a82f3004c00a8dad02df011c04c808700d2019c0bc8dfa8133005427c4013802a021c04c816f031a13ec009418d826e1d4a009c087013205bc034806700d6004c6f78dfb1c3605e63478dfc80270ae409c80870132371c8ae804f009a004a0b7c18d2101042e033806b1c3a1a3c70c40998132042a0b4ce3702931a3c719410b810e0054036806709f22e1c71940998ce61d4c00a809902d1005604384d3002a04f40bb8d0d00ca04f46fb806900d6019c6f7822902162a5c2698b6302ed042e1428caa802b0054043810b09a601947e581791bee46741e18148821701943388265173a43d408584ad0786451432b8b211fd63f42085c06d00ce38dc2ee809a802b06ac10a810b002905261619144810f021c0448149117a083c27788b0829301b40b7889d1a32228a043c149010e298c0d58089040e106c00a420780d201ac756825514623af43308ec28357019443081ab038b0c8442a41ab94ba0414103408789a605240438089110a06ac10e85f518f60d147b2831d10b906ae4428065096a10d421981c5042905260d5813d029208764428215863224ba0a4c13d01120522107c0691142233c25088bc8357022403481ab1142233c45e85dd097a194445841ab8112026604c816f80da019c64181f70e721d6c43e4169910a0c6418e892f10ba04f432382b31531052604c810b83ee026e43883191115026603688791146346444e813d002b0c64431400380d201b4035869309b2000c00a8b750136097412a810b1d5605ac04c84850a7e0b32085c0150d2643d481a8693002a43d47858693002a136412e808700ca042c0d582e902d229e401a879482171a4c85d409b8d26005487a806700d6026c70290151ce63d24085813d095638646468de1023f116c08cc87f06322192085d0352029026e033806d013600545ba82531c06093c710806700da084c68e409b802a2dd4129824f09b201a4033809b1be205dc6f5810b1a6208346f6410b835a00545ba825309b21a4c11386d90a4e121429f8ff2813700545ba82530d2643d426c809b027a0bf43a683cb153202a429390bb0cba1fbc166409b8d26011c25684ab191a14a4349801521ea386c698876f1a5a026c05d83c5023208ca04dce7300ce0f241a38e59102a015404d810b0fb637a2085c06708b61a3c717409b90fe22cc4328899114e131c40440559c1a38fc2b18e2c808f367c7049028802b01b4033806b0ce619c45558015189a052462a40159556327c33886730112432400a8233013e02ec1e54015955640e4036806b18f2334c3d08f4319ad000e349806d00ce01ac0018aab2196313466990c91e86)) (q (ReplayFast.packedGroup 6 0x24c00c8022812707a42a8804f05560d4c1759037015a02ec40e8ab2811f004400f82ed0316013c6de808f0822219c0988b5f0542006c11c408f8556062c7d98061005707940248c368023013c00f82ed055600ac008909f16150046001802b003e013c16182ed0032351c15582cf08720184049823503ca01240478d0f1b960ce406d8f5301fa288c1e885d51b9212348338201012a00440eb81c90ade38f4144812b1a76366c73a872f07ea034413e8e971bcd02562d78d270b561afc88c83ef08121a8464380c71b51024e02782ed03e616a4091408f803e00ac030804f05860aac0f2808f1ea6027c681408f855601241768a41091a0d3c00c82ab20ce027c10080111836075c2b780878a3a307c3478d9a80c3013c0168f0f03e617546d1402b803e0b0c1768019055615440f4855703da162c01590ab06c23cfc04f90f9176e453c43a87f9000d00ae00c8557003e0bb4011c48b0a45007e15580cf00320aac1728647217a36f47d440198046006400f83371bb217c41558fa5009e021a00fc3371bb217c4155802b003e3f0c3bb90c7017602a417582e50b02018417690a706de0ec424590310bda3e7200cc3370be20aac00c808f01ee1b0c018c09f0c51006630e85310c46008c00c83370be20aac7e18777191a023c05d856d0b1214e48a4801f01d62d9c4058f5314460bb4231848d182e3f142ea8263070e07240ef80310ca61eac3bc854b167a024c13c8f888127396c72b815b11d500c61768032804700c4011808f9f8602e4090408b85da122a011c3370be20aac17581ff0715006633983370be20aac0118019011608b418087d301f603b409c862914ba2f142a8895e803300647e1840d066e109c1c54019866e453c33985f1005e23f452e81d100321f02011cc6f066e453c33985f1055608a4045801f011e18a401182ed2282304c5e6861680470cdc2f882290116008c00f8337178a25b4729804710160db426d8dd4811f453c33982ab009203c44468a5d12d9022e8a78673055600dc6818087809a040a020c04105b502167f9806d812e31ba035c9410346261a034c1170ff5015614b829b149101260ea881c808f094c247403f807e011c580403f967201540628049007e29b202ac693090a407a023c319167100ce0198046806b18bc57a4033806a25ac019805511e2132c4d0899b0b8a18b467887711a0a252a01ac033133626847f881c112121714316808b0baa23c43a380350dfe0c3c4a54035934200cc4cd8ff10382242404588f1055a132425f8979131a07542f340339296029c156806913423fc44a5829b0f3a267c01a896b0ce633f4324806b12120c3401989790c5e131c5d24033885a00ca035c539055a19cc0d48caf204a44ca032c643164e1e1201ac94b006a01ac1868908806b252c035890905360c74490806d00ca00d46928979131a18bc25d872c80db3fc44a5806b121223c4036836112f101b631784c90ea101ae034829b03a63fc41b088f112f23fb442340698b7a2682033c1570f3203e2032c9a100ca266c02a896b01160904484824501c501960878bfb232a449451382bd05de155c2228a53054217ac67e8b5c80ab266c7f889a1008e203c5dd898d043632ca00ad04515ba0af400a404781c60c644a5403583be24240f0899b055a32b40118357169e00ce4c289a112d6263404a8f5501b100560ea8c7503ca0662009c05700a60862001c0150006004c40c40158006005446990d90f561c1c02a854f109d0056001806d00d634d486c4013a1b231ac6304003800601b403580130e0a1cdc01a40138006005400988430622019c03585c9052e091a001c00300261f8a001c003063a1fa2001c013103e000c03280690c8e0a6415082ed05563adc17282e3188a054c6c5401580061f72009c015101a207c3498047002601a4036806b00661e4c3b1808f010a021c25f84a510fe0c3c2de8c20810f004c036806b1102230418783191a5621a425b84cb1a0e2272042c013008e207c34980330f261d8c047873f000608240428087129a2272042c5d30026011c40f869300661e4c3b1808f20821e6439b801500d201b425f8c5d094a128c305809309aa12041ad90c3013a254404287fd1029024e43d830f0b7a1c2a019c01300da01ac01985b5011f01a403688c5094a22da019c06d00d61d6c01985b50026222c46288d3061e12fc0f740338eb6207c3498013000608242e98033111623141878319097e21c4861894d09aa228c456862f1e7900ce40f806d00d616e40194047800601b403580470ec21d9c2da883a808f004c001882f00d201b4252882a802b004c001806900da0054412882f192a0c743b088210ece207c0018187106e318441d4015802601a40368015061e220464a87610ece222c40f806d00d631842dc88890067032c40a40158fea1314009881f00d201b403581650dc21d6c64a8015030e230469588c48027004c019808f00da01ac262804702ca1b8c3b385b5063221c2023c81f00da01ac430888b061634ac1908047030e2222019c01300da01ac01985b50f261cfc0428087011f000c411831910490216042881f0006082443c886f1109021640f800304120c64497886f10c500ce04d8013903e000c1048013010a00cc04788cf0d26133488d80dd063a217a047c06d00d616f42da85dd0a55) (q (ReplayFast.packedGroup 6 0x15401d835b00ca00d441889af13f618bc18e8ba1137e127450840358b8e0d6c04780350e3e02462ce831d0662068c48b82ed175e261a047c03f1cc501e63468b8f099627ea01dc03b011e01e457e408f80760a840bf806500aa01e436e8b35165901e602a803b0542003c0bf8065063a0c644df8a2d158609ec551807916860244627403b928200ec0078361063a26f201dc941001e01ac56c800f063a0c645168aa30a7e00ea035c08f00ca01ac876906c80d7024c03582f9001e0d5404a90b0812701ac6cc809300ca41b2049c08f00ca19d43198ad50b922982047c0930b8a023a049c2f9001e01ac032906d012627341aa90b081270194836808f21b21eac3bc8093012f052c0ef9127225d024e17c806520da024c04ac319166d024e1aa800e811f153c4c4406b80d643647f4898a80d70194038839100d622fc50781cb17f101ae2a780710c960194876906d06ae0d6c4f44065811e01ac1878b510126019404b4093a1b201ac18780931fd22d52035c9db00ca28540be8a1280cb01944ed806b05da0262035c08f00ca283c4ed80931fe6077c1ec8a1280cb0194047809505da003c06e859b036601ac76f4095811e0c3c5a88093055a19dc52b8b550bba01843b8912703be32b417f821b13fa41043a9879917c617fc85281f880cb0194508830f16a5019603289db012a026618e89be812b023c0328a0f01260ab404a406581260ab40478677061e2d44032809585da23f432381df13b101961568ab500ca2d52047c08f01271c04575830b13b5023e0478a13061e2d52047c093011e02540658097942a0c3c5ab4095811e024c33b8095061e2d5c156818716a6019455a4095811e024c1568677142228540c38065137d023e04789af061a276a049c54f011e02c44d7408f86222402045c0bd22ed021e56f800e80fb02242ea812f077e312460b8a2e80eb13643398cb880e3003c17c40618f1e33cc60a4059897e1c3a026ca75191d007e06983f5003d01062ef85330b8a01d4061820d1d99001e003835b001d001e02085390c92192c05a800f0556153c0f4835f0b32006416184890b0a001c6ef84f9170e3e8a020c00f0b3217ac2a780b5009a003c1ab835f03d20aac29c864921b21ea43e487ab0c56010402c84cd1bbe407425989c709c21c3c891900080b30aac32589e920da00c44e3404d801e0d5c5334041855633f4007801905860d5c1af81e90a72192426c91b9186a03ec6ef839c806345ec82a400380060382017c003022900ae0019012804b000c147402380061cc200fc003219900662cc801f1ef2048c0118018803f166400c8587070a2f9c14085f2803300642cc8565074216647ee80328033007c00c859902463de4011c5991b423e040118f7d08121f7a011c0cd07e6166402c83910aba3ed419a87250e52420c2f490991fee008c15982b51da201c47a580251d7d008e1ad859919de14e43248cfd00462e2c1ce806f0922389c1dc8e3900f204ca011c2cf01b603dc07d8e8f0dea3afa00cc5990031007e2cc85650033006c1d08f84801f003c0bf40118c923624878858a801f004400c82ab001e192400f853900460bb416c90eb0062155c67e833d016a00bc0159165089244740e988750fce110c22e402b803e003c00c86490022008c16c81b121d5008e29c8649055606ec67e902105560cf45f48449223a30b46388557229e0a7c09f401f801e192400c82ab003e008c01581bb194e3064224811b0c5100ae015801e8063187480b8e89013d008e011802b85da16a2011c04f0c920aac0dd833d020e269c0f88f9100c200da00fc0190a46003c00c80110556048c0118649213e0cf401582d90b1e3624298862308c629ac00f808b03be013c7d9806108b20db4778844b01e6099460d85d5091a039428e845f183e26ac144803307da194c12b87ab0ef2152c06b807d065a3d840478d92803f188c155801e80573de46d083971f0a29ac16340238c920aac17680c91fba06ec4fa84451c9218a2007c00f02aa0aac01182cb0556003c2d185eb002200c416e80191f660184015804f0b4617ac43381310a4500c68108023801e168c00c80231ef236841cb8f630b3d008e008800f0b4617ac00c82ab05ba0cf45358522801f0044011803100820b6402682c3001d013601180110062010416c896d054201342a88372809b008c02082ab059600442f5890705ba07a408e80ab0241010615582c70032008c0188f791b420e5c7b18f84806300641768fa88047169c2ab88fc803f2a4c1654011803e0bb404385a7010e004400f82ed055619240118bc520ce07fc2b7804d055616a477f91ad1bbe01045b5839c8047008c00c801f0022021c0498105055631d4026864905da00c419e8c19016a00bc43a87e71f22126c22e40318556187c01890668127013432482ed01263c247308113016a14e45b58a53034d024e02686490556042422482eb0063192415581ff0ade325c018408f872a3d9a045c33d20622f1460c8f8b20de17546c1408780220aac043808b089a0b2a045c0870116007a043c0190a45008e0818011803e0bb40ef80110c6219240118033003609e450289970372030a011c023002219240de40238ab2007c17680110c9236f400c8523003e0bb400886491b7a0064245844b091a021c6664011811e007c00882ed1b7a) (ReplayFast.packedGroup 6 0xbd43af893e8083004c601817d16b1007e00c80710d7208d486c87a90f921ec435187ad0026053c31584d900820bc40a891b717261a740218b61110e0c4c891859522fe13c4148801e8087004c5c9801905f24364155850302fa2faa020c01900e21ae486c87ad002618ac0498b930d3a1ae486c87ab002618ac017830716c22cc449e85dd05ed00be0098b1b02fa2bba015c7ad0026140c7b98b9f07662faa014c595008a448a009c0130b9600a401590d90f561de4038815d0131004e2e280290056004c017804105f2052c86090d903be1eac40287790a92449c29885ef012e229432482ab03aa2ba2020c2f9055643643d58779005200bc015890518ee449a017c02b087500a617c802b005e00a44b4817d127500a686c87ab0e961de4325802900aa0252017c02f0056010457b83191279010686c87ad056601845cb402f805e01040218a630031010e02084bd056643643d591a51171010686c87ab0ef224f46788319160d00be01585c521b21eac3bc862b0296077c893802f216a1c3a017c6cb0056171486c87ab0ef2052c0ef85490a62336c89387ad002618ac0f581e503ce192480e80191d06280c1878b40805700ac1a48070805700ac0df801280570be4015807106aa0aac00990d90f561de43d6864b005e0104021801900ca280c25d85031415019625f806b1291010e1ac8cd88083192c00982f921b21eac3bc8071005600bc1aa8af3008219d40218fef12ed010e4e9831913c101063d58af3030900be1c882ab0baa0f4411a8545029e137c04491450e2600bc2828fe1006201f43388e91173a0f048c08037058606243c0919d079e44dc6988177017e09645c185a1008209e42a640418f3e02346b780830d761c9c21083f71e9900c60fe8151006d00be2ea87f305561c4c044802f0f023a2c18a86710122027c6cf8d32805f022426f81e505862ecc4a98d5b20a2098a015c01321b21eac3bc85d51b06077c893881a804712bc00c4013824a00c4045862b00e2004c28290d90f56234401180a706aa03143e1402380261414038808b0a8a3994011806520d9004e03883910056210452590d900261ec43d483d10d461f2449f8041053a026c896804309e610843a08291005d026e2ee81b480831654528402b863201c41c880310116151451f883d146a0a6c31990d91196344c83687b50bc6179438f91150a1e0344015892f0e4e40cc00940238116060452590d9148623443d5401380820be404d90d90f6a1c7c3d886a30dfa1eac1558013127a063c49d401380e20e4401880a3014e0a647678fad220a0fdc068842104fa060c3a080130045029e18c8a3681471de4018818f211e2caa04dc0310a8a01c4049d07d01250106038804106aa052c0ef809b0926436202cc0590031026e2a28b468133390c0a54041a1b21eac3bc80410132269465889e08133010401881250632268a020d0d90f6a1c7c3d5809902be0264018804109922caa020c041013343643d58031127a132404c8f371469026604581d8808343643d6806a80630be402081e70c920acc018408b8116192c0ca918f228d022e04c82f921b21eac33c808b1caa0aac3bc809b059603fc5ef893f02fa26da04dc1df224e26da04cc08b0c96068455d87a6811719dc2a2807106aa026486c87ab0ef2057404540998c66151404c807106aa2dbc00e907d03e6052a04cc07106aa19dc2a280210c9e1eac3bc815d0296123c63789c6812b172c2a6409388fe01da048c6810cfe19cc70f8c9f02ed01e6880801880ef043c136839b05a227945648ed6809b0134007406b8c5a3c4a033c4491a9101961aa80c480bb013c2478c6e809b0d6c241808702a901263138048807f191c33440198032250201ac6450d26039a00cc31d122e00d40268a5d020a0bb400782ab11fa191c5998019131201ac007804d006a1e8c01f831900ca23f40fa864705560bb402e80771752131c2e281df13b22c4c5fe80670e2a2fca03bc04d086e01ae18e8ad70b7e17748cb91a50f31019618e8065145a0c645518c6f04361d24384877119622b5a032c035009a151406f405d89be017419e8d5f2289017604485d5077e34ba02ac0ff04b50136019804d0a9e00cc02a8b5102fa2fe202ac055006605f44a0405580aa013401982f921b21ec435187ab006a2d544638ba900e20aac0c78bc901f2043c0598bf280ab00cc319804d05f243643d886a3006a137c7ad808916aa0aac020871317fa028c18c85d91626425c0978d5920063e4464b404d806601542ca898a808b0a2c2708a2e806b01dc02e803502aa017452e80ff11fa077c32382ab05da01ac03c80650e2a021c2318483007e031402285c5009901ae01a898880bb01ac019403b801e017201ac03503da174c720803b17ee0d6c513836106a6003c0888857235a112460983cd177e0bbc04f865b209500ee01d835700f3003c03bc941063a245a01dc079007605fc007809100ee296a047c31d127901de032803500ee2b0c18e8b2c80ef18bc20c819f0e7a0a2c03b8bc28077024401d808e812316f42e38ba8811f01ac5e5808f127900ee01a902500f201ac032862f0e1e1f3401d859d133e3d546c0403b869a39042e981ed1b0e3b145c582bf1b56081201ac06b006600ec1ab894100aa00ec1ad807900ca00d453089ed171e172487d8090806b)))) (q (q (ReplayFast.packedGroup 6 0xdca001c02f06b6007c03580670d0600041c28003005a01cc00e806f014202ac056907d1b4641c40f98cbb002e396a001c6850cfa01540138015129e008415780030c51005e15080170339000e03380030c820a84035817300123dba010c02f06b62b240224015805e0e0c1aa801f0d0a01ac02a8683004e00544a7802100924232010c02103ca2efc799831a8037177448f401980320d741a5803703662d141aa8069003500de00c800b08a21864021835500ce02041b38087006d001607a800480c301ec002405780ca001202ac0630009013602b8004804f01540024019805e0d2c224806106aa002c00c8c3f004e0132030c005058609b40d9803701050006000805d005d000600f800103660184028803c80c300046868d5b03660184046801f229e295c38187530e1a04e44fb408d803e00f2035c06b0009022e20587c4806b236418e88dc800300d4000407580ea0002044c19b0001021e0b08000810b051c000407b80f60002041cdaf0001020677c800080fb1b5c0004077890a0002038c667000101ae330800080cf1a4c00040658cb60002031c65700010186322800080bb166c00040598b3a000202bc66500010156331800080971204000404785860012020c01f14ad00fe00f82d3065a243201dc001090600be01d8004800f13740018029000e00bc181840716c6015201bcf05032e30e2013c0010d26120c005835b06aa453c8618b6f0572175a012c01f011e244a00fc00105da0012008c02500ad003e31d863d13010026277805c800b000400280090c8e0aac00782e305ca007c04381ff0b36120c01f8a5d11fa2f340258c3b020a437c8a083e101720e0c008401f80020694004c03d000200143a98c6f1fe6339400980ed1e66012c0138483001206bc0b5816d026e007c042804719ea197c5f3401f8002004c2ce801e804f3fcc6728c6f039a1d4c0768013229e2e2c0008c6f1fe63394339914f0ea603b40e68027055a00dc32a8d02806f31bc0428f3317cd009e0008c6f19ca3fcc0e6804b008e453c3a980ed006e19bc861802702da434a002c0010d260104030848518d216743358615000a1d4c6378ce5229e03b40e6804b16de00dc0238b7521a50016000806118d2016438a859d15522a9c00284ff14490016000805900c21c5455480410f4a00140fd885318d21674553853313721a4c242866b0c3618547dd82c701fe02045bc842501d22a72030c059002600f202fc001002612141568693028214ba02cc0010d26407c242800e808300043498041090a11c2020cff3001e00f200fca2900a1004e000853f003e004c0208f78803f00ec00f404d82ce06ca00fc001055a0b14672804b0026003c52b914f003e19141c680a900c62f9a00fc67306862c948638dab1ebd004e00082ad002619941628ce50ce6196400f4013807601340008ce500260ab4162914f0ce6168c7ec86451c92041a026c2ad157d007e22681068017000434280270cce186433784dd009a13543228631003e002c1d48db306b602ec054840d054a017c02c810c80bf06cc6054059a332177c02c405d89ca25f202cc4b70fee067431685cd09de291c8ba402780021a14013866b0c36113c16340278002196c26e84d500ba0d6c342819b0d02111c2278027009a2a4c02c82ca80bb00ec02e4059814a1ef402c405d80020174342809d004e073a02ec0010d0a00ec2c94059854206cc02f404d889e289c342804d0002066c29f404d8002013402c86871b46113c01d834b15921e54000801f09aa19040d98681186e196c006c00d029901661ae800120ee1a1400581630002191432d8777039d002e00086670c8a002a011c003004501060208da0803300bc8c4801880af00a400c405584aa3912029c0ed1f8d013e7718ee100663572011c01f004501161ae8fa72189010e001801f08a101060198f808073065c3ec4033872a05fa018c37902fd00662588018805f12d400c402b82860062014c13d003100962698018803f133c00c401ba24a01da00ad07d0029004e19d8066801704040bf400790d60062000c0010065000e2168018800300042a78001000602d40ef8a6700160be400390d90f621a8c14b8605085202c43eb87ab0e0e18cc5dc8d7704921d3a005c0030002299c00582f9036a030c0038a94801700040be81c705f2001c527400380e20d5c000c013003e000400180710036002c000801f06aa052c8708029004a18e2014c01306aa2d1c885906c804b00040058355003e052c419802500ba3da2012c001003e002c1aa814b21c220cc5a3801b21b21eac012804f18fa123c1e480b918de0512012c62b00b1006e000801f002643ba005c001003e004c87787d500363e24009800b099229c40588bd48017004c001ca21016226ca000c00100262662000c00305e243643d487c90f621a8c11a91230b2a16f48bf817d053a0a441fa8191000200e41934001a1b21ec437e80130001000e00f80710722004c59e817d0026277c443800280031c4489e86f3004a015c02980010016078c10b401f8026007c20e80130b2a266200fc01f0baa368c86c87a90f92004c014807105f20aac38984df0112175418c802f069200c2014c02916c1007e009801f14c600bc18c8944803f0be415586b921b21eb4009862b0032007c7d5869d21b20104015802f0632) (ReplayFast.packedGroup 4 0x312c0bd84a700123dbc7a08e95007e3b9a005c08d195a31bc0038e530002016c00f8034800f32b463781cd04361d4c0ef914f0026007c762817306ae299c5c58003005604e4005800711c6291c6ff88f68003007c01e8001002600340d98f0500ee36ca006c01f0ea6064c0008029001a02a40d685f70fb2053427286d2801b000c00f83730ea600a40c981290026077c00081b700ea0214637821b04a605cc005893d128e24fc25d869e8017000c18e8913122223cc317830d1f7d001e01280038006001c03e802e800f001c008800c800f00bc0038021003a023403f800b20ee11441a58db3015e02e403480530ea60232003c01d000e008c1eb802f00fe0ea2003c0070022007400b840b081e0064027810d233200c42ef8f948033007403f8a88802f02341568500800f02340018135000e0142008c021011a009c26e80190096113400b8011005205d200bc01900fe012c0008d0d071a007401c8009002d009e0138019803200ba013c04b03650086001801d0c3200ec038401d809a002c017801d08a210c4001834b06ba0d541ad808d2186453c8c085d6803b00bc02b844906960234339914f20de412c63740179f3e36ec0198f92801b000c26a804b0a5d000e013806b005e0ea4035802700061f1400f808b00ce34340064015808e)) (q (ReplayFast.packedGroup 3 0x369c006800b1b72158c2ee8b64802300bc00f800b008234240084005805e007c360800b000a0dd4009802f001600344a34013805e00246bc800d003e002c0fd8ab90b8a006c31d85671b72077c7908d6a802336e42ef8aa8801b00bc005800d003e0ab4020908b1af2352c169829b1b1e3c8400d8db8801b007c017800b15520a6c6c78f210bbe36e2004c009005d002e00580888007000c030400b80d60002004c0590001001e7f385330181000600f800119f61d4c01e40018002007c0ee4001803e000460b9137007a31bc03687e1044a32b402f814d1aa61f2a000c015011a32b463780071ca61d4c000800b00f2) (q (ReplayFast.packedGroup 2 0xe00f803d005e00142318001001619cc84a8003195a077c0368007001a003c22a8010801f0a6c6a14007805e0024231800b127e251c0038944801b007c007800d00270c7448e400d8012007c2ef831d0d221f3c48d4005801a0012008c01f063a2452006c04d00010016017800b037a00bc0088d79000a) (ReplayFast.packedGroup 1 0x17800300ba0002001c0050006001c004801f1e8d001e31d85df0b8a001c67387990f361de43b985431fcd001e108821302b1001600f8013128d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32471 : (runProg 6 (evenMask 217) (s32471,get4 s32471 0) p32471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h94 h96 h98 h104 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,Z5016,Z961,Z961⟩,⟨(R u7 Z1996 7),(R Z5833 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6939,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z271,(R Z4439 u96 96),Z271,Z271⟩,⟨(R u71 Z1161 71),(R Z5283 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2280,(R Z6216 u104 104),Z2280,Z2280⟩,⟨(R u126 Z3198 126),(R Z7217 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4776 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5543,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6664,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3522,(R Z7524 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R (R Z5676 u107 107) u117 117),Z1791,Z1791⟩,⟨Z2655,(R Z6818 u68 68),Z2655,Z2655⟩,⟨Z3783,(R (R (R Z7761 u28 28) u52 52) u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R Z5043 u117 117),Z1046,Z1046⟩,⟨Z2052,(R Z5960 u68 68),Z2052,Z2052⟩,⟨(R u121 Z2960 121),Z6986,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4527,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5422 u107 107),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2319 u61 61),Z6304,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3328,(R Z7322 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4811 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5588 u96 96),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2490,(R (R Z6729 u52 52) u68 68),Z2490,Z2490⟩,⟨Z3620,Z7587,Z3620,Z3620⟩⟩,⟨⟨Z758,(R (R (R Z4899 u12 12) u76 76) u117 117),Z758,Z758⟩,⟨(R u98 Z1846 98),(R Z5720 u107 107),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3833,(R (R Z7848 u52 52) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4201 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1087,(R Z5231 u117 117),Z1087,Z1087⟩,⟨(R Z2161 u34 34),(R Z6028 u68 68),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u57 Z3032 57),Z7037,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4627,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1322 90),Z5454,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u62 Z2360 62),(R Z6412 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z7380,Z3385,Z3385⟩⟩,⟨⟨Z641,(R (R (R Z4830 u12 12) u76 76) u96 96),Z641,Z641⟩,⟨(R u65 Z1700 65),(R (R Z5613 u96 96) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R Z6751 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z7630 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,(R (R Z5757 u107 107) u117 117),Z1899,Z1899⟩,⟨(R u62 Z2780 62),Z6885,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4371 u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1124 u94 94),Z5260,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,Z6124,Z2212,Z2212⟩,⟨Z3115,(R Z7153 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4740 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1388 u95 95),(R Z5495 u117 117),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2401,Z6508,Z2401,Z2401⟩,⟨Z3451,(R Z7472 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z669,(R (R (R Z4850 u12 12) u76 76) u107 107),Z669,Z669⟩,⟨(R u98 Z1755 98),(R (R Z5639 u96 96) u117 117),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2630,(R Z6794 u68 68),Z2630,Z2630⟩,⟨Z3738,(R Z7716 u52 52),Z3738,Z3738⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4987 u96 96) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u98 Z1955 98),(R (R Z5792 u107 107) u117 117),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u56 Z2832 56),Z6905,(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4018 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R Z5023 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5853 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2935 57),Z6964,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z293,(R Z4447 u96 96),Z293,Z293⟩,⟨(R u71 Z1174 71),Z5290,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6240,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7243 u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4782 u12 12) u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1509 62),Z5549,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2459,(R Z6688 u104 104),Z2459,Z2459⟩,⟨Z3530,(R Z7557 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z4877 u12 12) u76 76),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1814,(R Z5689 u117 117),Z1814,Z1814⟩,⟨Z2659,(R Z6832 u68 68),Z2659,Z2659⟩,⟨Z3789,(R Z7823 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1054,Z5211,Z1054,Z1054⟩,⟨(R u57 Z2093 57),(R Z5972 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7016,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z4565,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5426,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2332,Z6340,Z2332,Z2332⟩,⟨Z3352,(R Z7333 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z599,(R (R Z4816 u12 12) u76 76),Z599,Z599⟩,⟨(R u31 Z1608 31),(R (R Z5594 u96 96) u117 117),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R Z2502 u104 104),(R Z6734 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3647,(R Z7593 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z783 u12 12),Z4926,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5728 u117 117),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6866 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4218 u107 107),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1102,(R Z5239 u96 96),Z1102,Z1102⟩,⟨(R u98 Z2171 98),Z6048,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 Z3059 121),Z7070,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4650,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5466,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2367 62),Z6440,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3413,Z7398,Z3413,Z3413⟩⟩,⟨⟨Z649,(R (R (R (R Z4834 u12 12) u76 76) u96 96) u117 117),Z649,Z649⟩,⟨(R u98 Z1739 98),(R (R Z5619 u96 96) u107 107),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R Z2582 u52 52),(R (R Z6759 u68 68) u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3707,(R Z7641 u52 52),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z830 1),Z4968,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1920 u117 117),(R Z5764 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6889,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4391,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨Z2245,(R Z6149 u104 104),Z2245,Z2245⟩,⟨(R Z3119 u122 122),(R Z7164 u104 104),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4744 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1392 u95 95),(R (R Z5512 u96 96) u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2408,Z6524,Z2408,Z2408⟩,⟨Z3469,(R Z7488 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z680,(R (R (R Z4855 u12 12) u76 76) u117 117),Z680,Z680⟩,⟨(R u98 Z1759 98),Z5653,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R Z2635 u52 52),(R (R Z6801 u68 68) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3757,(R Z7726 u104 104),Z3757,Z3757⟩⟩,⟨⟨(R u90 Z899 90),Z5002,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u98 Z1968 98),(R Z5800 u107 107),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2837,Z6916,Z2837,Z2837⟩,(R (R Z3991 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4028 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z976 20),Z5031,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2024 u104 104),Z5878,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2945 57),(R Z6972 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,Z4475,Z298,Z298⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5299 u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2295,Z6268,Z2295,Z2295⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7283 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4802 u12 12) u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1520 62),Z5561,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2472,(R Z6712 u52 52),Z2472,Z2472⟩,⟨Z3609,(R Z7564 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z4884 u12 12) u76 76),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1818,Z5710,Z1818,Z1818⟩,⟨Z2663,(R Z6836 u68 68),Z2663,Z2663⟩,⟨Z3806,(R Z7828 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u117 117),Z5216,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2119 121),(R Z5988 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,(R Z7022 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),(R Z4595 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5433 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2344,Z6360,Z2344,Z2344⟩,⟨Z3372,Z7340,Z3372,Z3372⟩⟩,⟨⟨Z621,(R (R Z4820 u12 12) u76 76),Z621,Z621⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5602 u96 96),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2507,(R Z6741 u68 68),Z2507,Z2507⟩,⟨Z3661,(R Z7613 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R Z806 u76 76),Z4930,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1877,(R Z5734 u117 117),Z1877,Z1877⟩,⟨(R Z2740 u61 61),(R (R Z6874 u68 68) u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3862⟩⟩,⟨⟨⟨Z88,Z4315,Z88,Z88⟩,⟨Z1108,(R (R Z5243 u96 96) u117 117),Z1108,Z1108⟩,⟨(R Z2185 u122 122),Z6060,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7097 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4666,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u31 Z1352 31),(R (R Z5477 u107 107) u117 117),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u126 Z2382 126),Z6468,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,Z7412,Z3425,Z3425⟩⟩,⟨⟨Z653,(R (R (R Z4840 u12 12) u76 76) u107 107),Z653,Z653⟩,⟨(R u98 Z1744 98),(R Z5626 u96 96),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u98 Z2596 98),(R Z6780 u68 68),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3713,(R Z7691 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),Z4973,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,(R Z5770 u117 117),Z1924,Z1924⟩,⟨(R u126 Z2815 126),Z6895,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4407 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5271,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2253,Z6172,Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7173,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4749 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5516 u96 96),Z1447,Z1447⟩,⟨(R u63 Z2417 63),(R Z6568 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3475,(R Z7496 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z693,(R (R Z4861 u12 12) u76 76),Z693,Z693⟩,⟨(R u98 Z1763 98),(R Z5659 u117 117),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2644,(R Z6807 u68 68),Z2644,Z2644⟩,⟨Z3762,(R Z7732 u52 52),Z3762,Z3762⟩⟩,⟨⟨(R u90 Z910 90),Z5006,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1981 7),Z5817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6921,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4035 u12 12) u76 76) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5037,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u56 Z2042 56),(R Z5934 u104 104),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2956 121),Z6979,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4519 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 Z1197 56),(R Z5418 u96 96),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2310,(R Z6288 u52 52),Z2310,Z2310⟩,⟨Z3319,Z7295,Z3319,Z3319⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4806 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5570,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R Z2480 u64 64),(R Z6718 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3615,Z7581,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,Z5715,Z1836,Z1836⟩,⟨Z2695,(R (R Z6842 u28 28) u68 68),Z2695,Z2695⟩,⟨Z3827,Z7837,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1078,Z5225,Z1078,Z1078⟩,⟨Z2136,(R (R Z6012 u68 68) u104 104),Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R (R Z7029 u52 52) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4608 u107 107) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z5437 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2351 62),Z6392,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,Z7346,Z3378,Z3378⟩⟩,⟨⟨Z631,(R (R (R Z4826 u12 12) u76 76) u96 96),Z631,Z631⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5609 u96 96),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2535 121),(R Z6745 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3671,(R Z7623 u104 104),Z3671,Z3671⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4935,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1893,(R Z5743 u117 117),Z1893,Z1893⟩,⟨(R Z2745 u61 61),(R Z6880 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4339,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,Z5250,Z1115,Z1115⟩,⟨Z2204,Z6092,Z2204,Z2204⟩,⟨Z3105,(R Z7123 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4736 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1375,Z5486,Z1375,Z1375⟩,⟨(R u126 Z2390 126),(R Z6488 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,Z7427,Z3443,Z3443⟩⟩,⟨⟨Z664,(R (R Z4844 u12 12) u76 76),Z664,Z664⟩,⟨(R u98 Z1751 98),(R Z5632 u96 96),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u98 Z2605 98),(R Z6789 u68 68),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3729,(R Z7696 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4982 u96 96) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1945 u34 34),(R Z5779 u117 117),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2825,(R Z6899 u52 52),Z2825,Z2825⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z267,(R Z4427 u96 96),Z267,Z267⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5277 u107 107),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2264 u12 12),Z6188,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 Z3193 62),Z7203,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4772 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u31 Z1458 31),Z5534,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6648 u52 52),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3505,(R Z7512 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4866 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1773,(R Z5668 u117 117),Z1773,Z1773⟩,⟨Z2648,(R Z6814 u68 68),Z2648,Z2648⟩,⟨Z3776,(R (R Z7752 u28 28) u52 52),Z3776,Z3776⟩⟩,⟨⟨(R u20 Z924 20),(R Z5012 u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1990 7),(R Z5824 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2888 56),Z6928,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4004 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4015 u12 12) u76 76) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z5017 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5839 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6953,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨Z272,(R Z4442 u96 96),Z272,Z272⟩,⟨(R u71 Z1165 71),Z5285,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2282,Z6224,Z2282,Z2282⟩,⟨(R u126 Z3201 126),Z7220,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4777 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5544,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6672,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3524,(R (R Z7526 u28 28) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1794,Z5680,Z1794,Z1794⟩,⟨Z2656,(R (R Z6819 u28 28) u68 68),Z2656,Z2656⟩,⟨Z3784,(R Z7763 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4067,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,(R Z5047 u117 117),Z1047,Z1047⟩,⟨Z2083,(R Z5961 u68 68),Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z6990 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4539 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5423,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2320 u61 61),Z6308,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3335,Z7325,Z3335,Z3335⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4813 u12 12) u76 76) u96 96),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z5589 u96 96) u107 107),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2493,(R Z6731 u68 68),Z2493,Z2493⟩,⟨Z3642,(R Z7590 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z774,Z4923,Z774,Z774⟩,⟨(R u98 Z1847 98),(R (R Z5721 u107 107) u117 117),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6847 u28 28) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3835,(R Z7849 u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4203 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R Z5236 u96 96),Z1088,Z1088⟩,⟨(R Z2162 u34 34),Z6032,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u57 Z3033 57),(R Z7048 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4628,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1328 90),Z5456,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 Z2362 62),Z6424,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,(R (R Z7390 u52 52) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z644,(R (R (R Z4831 u12 12) u76 76) u96 96),Z644,Z644⟩,⟨(R u65 Z1701 65),(R Z5615 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u117 117),(R Z6753 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3690,(R Z7632 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z825 1),Z4961,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1902,(R Z5759 u107 107),Z1902,Z1902⟩,⟨(R u62 Z2781 62),Z6886,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3877⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4379,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1126 u94 94),Z5261,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,Z6128,Z2242,Z2242⟩,⟨Z3116,Z7154,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4741 u12 12) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1389 u95 95),(R Z5509 u96 96),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2402,Z6512,Z2402,Z2402⟩,⟨Z3455,(R (R Z7481 u52 52) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z670,(R (R Z4851 u12 12) u76 76),Z670,Z670⟩,⟨(R u98 Z1756 98),(R Z5641 u96 96),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2632,(R Z6795 u68 68),Z2632,Z2632⟩,⟨Z3739,Z7717,Z3739,Z3739⟩⟩,⟨⟨(R Z889 u26 26),Z4991,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u98 Z1956 98),(R Z5794 u107 107),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6910,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4022 u12 12) u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z969,(R (R Z5025 u107 107) u117 117),Z969,Z969⟩,⟨(R u71 Z2021 71),(R Z5858 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2936 57),Z6965,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z294,(R (R Z4455 u96 96) u117 117),Z294,Z294⟩,⟨Z1182,Z5292,Z1182,Z1182⟩,⟨(R (R Z2292 u76 76) u107 107),Z6244,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u63 (R u31 Z3229 31) 63),Z7247,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4799 u12 12) u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1510 62),(R Z5551 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2461,Z6700,Z2461,Z2461⟩,⟨Z3531,(R Z7558 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1815 u107 107),(R Z5698 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2660,(R Z6833 u68 68),Z2660,Z2660⟩,⟨Z3801,(R (R Z7825 u52 52) u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4087 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,Z5212,Z1070,Z1070⟩,⟨(R u57 Z2095 57),(R Z5976 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7017 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4567,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5427 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2336,Z6348,Z2336,Z2336⟩,⟨Z3353,Z7337,Z3353,Z3353⟩⟩,⟨⟨Z606,(R (R (R Z4817 u12 12) u76 76) u107 107),Z606,Z606⟩,⟨(R u31 Z1609 31),(R Z5598 u96 96),(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨(R Z2504 u104 104),(R Z6735 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3651,(R Z7594 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z788,Z4927,Z788,Z788⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨Z2729,(R (R Z6867 u52 52) u68 68),Z2729,Z2729⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4226,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z5240 u96 96),Z1103,Z1103⟩,⟨(R u98 Z2173 98),Z6052,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z3071,(R Z7077 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),Z4654,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5467,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 Z2368 62),(R Z6444 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3415,Z7400,Z3415,Z3415⟩⟩,⟨⟨Z650,(R (R (R Z4836 u12 12) u76 76) u96 96),Z650,Z650⟩,⟨(R u98 Z1740 98),(R (R (R Z5621 u96 96) u107 107) u117 117),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R Z2584 u34 34) u52 52),(R Z6760 u68 68),(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,⟨Z3708,(R (R Z7650 u28 28) u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),Z4969,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1921 u117 117),Z5766,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2789 62),Z6890,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4392,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5268 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2247,(R Z6152 u104 104),Z2247,Z2247⟩,⟨(R Z3120 u122 122),(R (R Z7165 u52 52) u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4745 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1393 u95 95),(R Z5513 u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 Z2409 63),(R Z6528 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3470,Z7489,Z3470,Z3470⟩⟩,⟨⟨Z683,(R (R Z4857 u12 12) u76 76),Z683,Z683⟩,⟨(R u98 Z1760 98),Z5655,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2640,(R Z6802 u68 68),Z2640,Z2640⟩,⟨Z3758,(R Z7728 u52 52),Z3758,Z3758⟩⟩,⟨⟨(R u90 Z907 90),(R Z5003 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u98 Z1969 98),(R (R Z5803 u107 107) u117 117),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u63 Z2839 63),Z6918,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4030 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z982 20),(R Z5032 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u56 Z2036 56),Z5898,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6975,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4486,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u56 Z1191 56),Z5301,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2297,Z6272,Z2297,Z2297⟩,⟨(R u126 Z3302 126),(R (R Z7285 u52 52) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4803 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1521 u26 26),(R Z5562 u117 117),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R Z2475 u64 64),(R Z6713 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,(R Z7566 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,Z5711,Z1823,Z1823⟩,⟨Z2664,(R (R Z6837 u52 52) u68 68),Z2664,Z2664⟩,⟨Z3808,(R Z7830 u52 52),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u117 117),(R Z5218 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2126 121),(R (R Z5992 u28 28) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7024,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4599 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),(R (R Z5434 u96 96) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2345,Z6376,Z2345,Z2345⟩,⟨Z3373,(R Z7341 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z623,(R (R Z4821 u12 12) u76 76),Z623,Z623⟩,⟨Z1659,(R (R Z5604 u96 96) u117 117),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z6742 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z7614,Z3663,Z3663⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4931,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1879,Z5736,Z1879,Z1879⟩,⟨(R Z2741 u61 61),(R (R (R Z6876 u52 52) u68 68) u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4316,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,(R Z5245 u96 96),Z1109,Z1109⟩,⟨Z2194,Z6076,Z2194,Z2194⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7100,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4679 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u31 Z1358 31),Z5481,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u126 Z2384 126),Z6472,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,(R Z7413 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z654,(R (R Z4841 u12 12) u76 76),Z654,Z654⟩,⟨(R u98 Z1746 98),(R Z5627 u96 96),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u98 Z2598 98),(R Z6782 u68 68),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3716,(R (R Z7692 u28 28) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z849 65),(R Z4975 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1926,Z5772,Z1926,Z1926⟩,⟨(R u126 Z2816 126),(R Z6896 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4408 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5272,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,Z6176,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7195,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4769 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 Z1449 31),(R (R Z5517 u96 96) u117 117),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u63 Z2418 63),Z6632,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3491,Z7497,Z3491,Z3491⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4862 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u98 Z1764 98),Z5661,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2645,(R (R Z6808 u28 28) u68 68),Z2645,Z2645⟩,⟨Z3763,(R (R Z7749 u28 28) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z913 u84 84),Z5007,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5819 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6922 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R (R Z3998 u12 12) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5038 u117 117),Z1023,Z1023⟩,⟨(R u56 Z2044 56),Z5942,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2957 121),(R Z6980 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4520 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5419,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2313,Z6292,Z2313,Z2313⟩,⟨Z3322,Z7300,Z3322,Z3322⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4807 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u31 Z1558 31),(R Z5573 u117 117),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2481,(R Z6719 u68 68),Z2481,Z2481⟩,⟨Z3616,(R Z7583 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4892 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5717 u107 107),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z2700,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2700,Z2700⟩,⟨Z3828,(R Z7843 u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4107 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z5227,Z1079,Z1079⟩,⟨(R Z2157 u34 34),(R Z6016 u68 68),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7032 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z5438 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2354 62),Z6400,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,(R Z7356 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z632,(R (R (R Z4827 u12 12) u76 76) u96 96),Z632,Z632⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5610 u96 96),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2541 121),(R (R Z6746 u52 52) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,(R Z7624 u104 104),Z3672,Z3672⟩⟩,⟨⟨Z811,(R Z4953 u96 96),Z811,Z811⟩,⟨Z1894,(R Z5748 u117 117),Z1894,Z1894⟩,⟨Z2772,(R (R Z6881 u52 52) u68 68),Z2772,Z2772⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4342,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z5251,Z1118,Z1118⟩,⟨Z2207,Z6100,Z2207,Z2207⟩,⟨Z3106,(R Z7126 u52 52),Z3106,Z3106⟩⟩,⟨⟨Z387,(R (R Z4737 u12 12) u76 76),Z387,Z387⟩,⟨Z1376,Z5488,Z1376,Z1376⟩,⟨(R u126 Z2391 126),Z6492,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,Z7437,Z3445,Z3445⟩⟩,⟨⟨Z665,(R (R (R Z4845 u12 12) u76 76) u117 117),Z665,Z665⟩,⟨(R u98 Z1752 98),(R (R Z5634 u96 96) u117 117),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2608 u122 122),(R Z6790 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3733,Z7712,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z856 65),(R Z4983 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1948,(R Z5784 u117 117),Z1948,Z1948⟩,⟨(R u56 Z2826 56),Z6900,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4431 u96 96),Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5278 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2267 u12 12),Z6192,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7204,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4773 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 Z1461 31),Z5535,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2449 u107 107),Z6652,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3509,Z7515,Z3509,Z3509⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4868 u12 12) u76 76) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1787,Z5670,Z1787,Z1787⟩,⟨Z2649,(R Z6815 u68 68),Z2649,Z2649⟩,⟨Z3778,(R (R Z7754 u28 28) u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u20 Z926 20),Z5013,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1992 7),Z5826,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2894 56),Z6929,(R u56 Z2894 56),(R u56 Z2894 56)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4016 u12 12) u76 76) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z5019,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),Z5841,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6957 u52 52),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨Z289,(R Z4443 u96 96),Z289,Z289⟩,⟨(R u71 Z1167 71),Z5286,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2285,Z6232,Z2285,Z2285⟩,⟨(R u126 Z3202 126),(R Z7222 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4779 u12 12) u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1498 u94 94),Z5545,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2454,(R Z6680 u104 104),Z2454,Z2454⟩,⟨Z3527,(R Z7547 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,(R Z5683 u117 117),Z1797,Z1797⟩,⟨Z2657,(R (R Z6827 u52 52) u68 68),Z2657,Z2657⟩,⟨Z3786,(R (R Z7764 u28 28) u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4071 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,Z5208,Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R Z5964 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),(R Z6995 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4540 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5424,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2321 u61 61),Z6328,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3337,Z7329,Z3337,Z3337⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4814 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5590 u96 96),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2499,(R Z6732 u68 68),Z2499,Z2499⟩,⟨Z3644,(R Z7591 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z779 u12 12),(R Z4924 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1852,Z5725,Z1852,Z1852⟩,⟨(R Z2716 u84 84),(R (R Z6864 u68 68) u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3837,(R Z7851 u52 52),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4207,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,(R Z5237 u96 96),Z1098,Z1098⟩,⟨(R u98 Z2164 98),Z6040,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u121 Z3046 121),Z7055,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4635 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5457,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u62 Z2364 62),Z6428,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,(R Z7393 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z646,(R (R (R Z4832 u12 12) u76 76) u96 96),Z646,Z646⟩,⟨(R u65 Z1703 65),(R (R Z5617 u96 96) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R (R Z6754 u28 28) u68 68),Z2560,Z2560⟩,⟨Z3691,(R Z7633 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z827 1),(R Z4962 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1908,Z5761,Z1908,Z1908⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6887,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3878⟩⟩,⟨⟨⟨Z194,(R Z4387 u107 107),Z194,Z194⟩,⟨(R Z1127 u94 94),Z5262,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2243,Z6144,Z2243,Z2243⟩,⟨Z3117,(R Z7156 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1390 u95 95),(R Z5510 u96 96),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 Z2404 63),(R Z6513 u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3456,(R Z7484 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z676,(R (R Z4852 u12 12) u76 76),Z676,Z676⟩,⟨(R u98 Z1757 98),(R (R Z5643 u96 96) u117 117),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2633,(R (R Z6796 u28 28) u68 68),Z2633,Z2633⟩,⟨Z3750,(R Z7723 u104 104),Z3750,Z3750⟩⟩,⟨⟨(R u90 Z895 90),Z4995,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u98 Z1957 98),(R Z5796 u107 107),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6911,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4023 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z971 20),Z5029,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2022 71),(R Z5864 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z6968,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R Z4464 u96 96),Z295,Z295⟩,⟨(R u20 Z1183 20),(R Z5294 u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6248,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R (R Z7252 u28 28) u104 104),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z484,(R (R (R Z4800 u12 12) u76 76) u96 96),Z484,Z484⟩,⟨(R u62 Z1515 62),(R Z5553 u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2463,(R Z6704 u52 52),Z2463,Z2463⟩,⟨Z3534,(R (R Z7559 u52 52) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z4881 u12 12) u76 76),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1816 u107 107),(R Z5703 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2661,(R (R Z6834 u68 68) u104 104),Z2661,Z2661⟩,⟨Z3803,(R Z7826 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4088 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),Z5214,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2115 121),(R Z5980 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7019,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4575 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5431 u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2339,Z6352,Z2339,Z2339⟩,⟨Z3355,(R Z7338 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z609,(R (R Z4818 u12 12) u76 76),Z609,Z609⟩,⟨(R u31 Z1614 31),(R Z5600 u96 96),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2505 u104 104),(R Z6737 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3656,(R (R Z7595 u28 28) u52 52),Z3656,Z3656⟩⟩,⟨⟨Z799,(R Z4928 u107 107),Z799,Z799⟩,⟨Z1874,Z5732,Z1874,Z1874⟩,⟨Z2735,(R Z6870 u68 68),Z2735,Z2735⟩,Z3860⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4231,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1105,(R Z5241 u96 96),Z1105,Z1105⟩,⟨(R u98 Z2177 98),Z6056,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7088,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4658 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5469 u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u126 Z2377 126),Z6448,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,Z7404,Z3422,Z3422⟩⟩,⟨⟨Z651,(R (R Z4838 u12 12) u76 76),Z651,Z651⟩,⟨(R u98 Z1741 98),(R (R Z5623 u96 96) u107 107),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R Z2586 u34 34) u52 52),(R (R Z6762 u52 52) u68 68),(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨Z3710,(R Z7683 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),Z4971,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1922 u117 117),Z5768,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2790 62),(R Z6891 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4402,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5269,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,Z6160,Z2248,Z2248⟩,⟨(R Z3121 u122 122),(R Z7168 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4746 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1424 90),(R Z5514 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 Z2411 63),Z6532,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3471,(R Z7491 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z685,(R (R (R Z4859 u12 12) u76 76) u107 107),Z685,Z685⟩,⟨(R u98 Z1761 98),Z5656,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2642,(R Z6803 u68 68),Z2642,Z2642⟩,⟨Z3759,Z7729,Z3759,Z3759⟩⟩,⟨⟨(R u90 Z908 90),Z5004,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1974 u104 104),(R (R Z5807 u107 107) u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2842 63),Z6919,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z3993 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4031 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5034,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u56 Z2038 56),Z5902,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2954 121),Z6976,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4500 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1193 20),(R Z5303 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2304,(R Z6276 u104 104),Z2304,Z2304⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7290 u52 52),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z493,(R (R (R Z4804 u12 12) u76 76) u107 107),Z493,Z493⟩,⟨(R u31 Z1554 31),Z5566,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2477 u64 64),(R Z6714 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3611,(R Z7568 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4887 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,Z5712,Z1825,Z1825⟩,⟨Z2665,(R Z6838 u68 68),Z2665,Z2665⟩,⟨Z3823,(R Z7832 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4095,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5222 u96 96),Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R Z6004 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z7025 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4603 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z5435 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2346,Z6380,Z2346,Z2346⟩,⟨Z3375,Z7342,Z3375,Z3375⟩⟩,⟨⟨Z625,(R (R (R Z4822 u12 12) u76 76) u117 117),Z625,Z625⟩,⟨(R u1 Z1672 1),(R Z5606 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),(R (R Z6743 u68 68) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,Z7615,Z3665,Z3665⟩⟩,⟨⟨(R Z808 u96 96),Z4932,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1885,Z5738,Z1885,Z1885⟩,⟨(R Z2743 u61 61),(R Z6878 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4319 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,Z5247,Z1112,Z1112⟩,⟨Z2196,Z6080,Z2196,Z2196⟩,⟨Z3102,(R Z7102 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z362 71),Z4686,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,Z5482,Z1369,Z1369⟩,⟨(R u126 Z2386 126),(R Z6476 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,Z7416,Z3430,Z3430⟩⟩,⟨⟨Z657,(R (R Z4842 u12 12) u76 76),Z657,Z657⟩,⟨(R u98 Z1749 98),(R (R Z5628 u96 96) u117 117),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2599,(R (R Z6783 u28 28) u68 68),Z2599,Z2599⟩,⟨Z3725,(R Z7693 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z851 65),(R Z4980 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R Z5775 u117 117),Z1928,Z1928⟩,⟨(R u126 Z2818 126),Z6897,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4416,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5273 u117 117),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2256,Z6180,Z2256,Z2256⟩,⟨(R u62 Z3191 62),(R Z7200 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4770 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1450 31),Z5524,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u63 Z2420 63),(R Z6636 u104 104),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3501,(R Z7499 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4863 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1765,Z5664,Z1765,Z1765⟩,⟨Z2646,(R Z6811 u68 68),Z2646,Z2646⟩,⟨Z3764,(R Z7750 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z917,(R Z5008 u117 117),Z917,Z917⟩,⟨(R u7 Z1986 7),Z5821,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6925,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R (R Z3999 u12 12) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4042 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z5040,Z1032,Z1032⟩,⟨(R u56 Z2047 56),(R Z5956 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2958 121),Z6981,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4523,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5420,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2316 u61 61),Z6296,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3323,Z7308,Z3323,Z3323⟩⟩,⟨⟨Z519,(R (R Z4808 u12 12) u76 76),Z519,Z519⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5577 u117 117),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2486,(R Z6725 u68 68),Z2486,Z2486⟩,⟨Z3618,Z7584,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z5718 u107 107),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨Z2706,(R (R Z6844 u28 28) u68 68),Z2706,Z2706⟩,⟨Z3829,(R (R Z7844 u52 52) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4197,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1081,Z5228,Z1081,Z1081⟩,⟨Z2159,(R Z6020 u68 68),Z2159,Z2159⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7034 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4623,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1316 90),(R (R Z5439 u96 96) u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u62 Z2356 62),Z6404,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,(R (R Z7357 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z635,(R (R (R Z4828 u12 12) u76 76) u96 96),Z635,Z635⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5611 u96 96),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2542 121),(R Z6749 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,(R (R Z7625 u52 52) u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z814 1),Z4956,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z5753 u107 107),Z1897,Z1897⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6883 u52 52) u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4343,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R Z5254 u117 117),Z1121,Z1121⟩,⟨Z2209,Z6112,Z2209,Z2209⟩,⟨Z3107,(R Z7130 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4738 u12 12) u76 76) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R Z5490 u117 117),Z1377,Z1377⟩,⟨(R u126 Z2393 126),(R Z6493 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,(R Z7442 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z666,(R (R Z4847 u12 12) u76 76),Z666,Z666⟩,⟨(R u98 Z1753 98),(R Z5636 u96 96),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2613,(R (R Z6791 u52 52) u68 68),Z2613,Z2613⟩,⟨Z3735,(R Z7713 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z859,(R Z4984 u96 96),Z859,Z859⟩,⟨(R Z1949 u34 34),(R Z5790 u107 107),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6901,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,(R (R Z4434 u96 96) u107 107),Z269,Z269⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5279 u107 107),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2268 u12 12),Z6208,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3195 126),(R Z7210 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z436,(R (R Z4774 u12 12) u76 76),Z436,Z436⟩,⟨Z1490,Z5536,Z1490,Z1490⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6656 u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3512,Z7518,Z3512,Z3512⟩⟩,⟨⟨Z705,(R (R (R Z4869 u12 12) u76 76) u107 107),Z705,Z705⟩,⟨Z1788,(R Z5672 u107 107),Z1788,Z1788⟩,⟨Z2651,(R (R Z6816 u52 52) u68 68),Z2651,Z2651⟩,⟨Z3780,(R (R Z7757 u28 28) u52 52),Z3780,Z3780⟩⟩,⟨⟨Z943,Z5014,Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5828 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6931,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4017 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R Z5021 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5848 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2933 57),(R Z6961 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z290,(R Z4445 u96 96),Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5288 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6236,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 Z3207 126),Z7241,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z473,(R (R (R Z4780 u12 12) u76 76) u117 117),Z473,Z473⟩,⟨(R u62 Z1504 62),(R Z5547 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2456,(R (R Z6684 u52 52) u104 104),Z2456,Z2456⟩,⟨Z3528,Z7549,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4876 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1813 u107 107),Z5685,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2658,(R (R Z6829 u28 28) u68 68),Z2658,Z2658⟩,⟨Z3787,(R (R Z7768 u28 28) u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,(R Z5209 u96 96),Z1051,Z1051⟩,⟨(R u57 Z2089 57),(R Z5968 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4555 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5425,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2325,(R Z6332 u104 104),Z2325,Z2325⟩,⟨Z3351,Z7332,Z3351,Z3351⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4815 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u31 Z1574 31),(R Z5591 u96 96),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2501 u104 104),(R Z6733 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3645,(R (R Z7592 u28 28) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R Z780 u12 12),Z4925,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 Z1858 98),Z5726,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6865 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3854,(R Z7852 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4210,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1100,(R (R Z5238 u96 96) u107 107),Z1100,Z1100⟩,⟨(R u98 Z2167 98),Z6044,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u121 Z3048 121),Z7056,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4636 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5465,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2365 62),(R Z6432 u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,Z7396,Z3390,Z3390⟩⟩,⟨⟨Z647,(R (R (R Z4833 u12 12) u76 76) u96 96),Z647,Z647⟩,⟨(R u65 Z1704 65),(R (R Z5618 u96 96) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u34 34) u52 52),(R Z6757 u68 68),(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨Z3696,Z7636,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z828 1),(R Z4966 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1919,Z5762,Z1919,Z1919⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6888,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4390,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5264 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2244,Z6148,Z2244,Z2244⟩,⟨(R Z3118 u122 122),(R Z7163 u104 104),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4743 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1391,(R Z5511 u96 96),Z1391,Z1391⟩,⟨(R u63 Z2407 63),(R Z6516 u104 104),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3458,(R Z7486 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z679,(R (R Z4853 u12 12) u76 76),Z679,Z679⟩,⟨(R u98 Z1758 98),(R (R Z5648 u96 96) u117 117),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2634 u52 52),(R Z6799 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3756,(R (R Z7725 u52 52) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z897,(R Z4998 u117 117),Z897,Z897⟩,⟨Z1960,(R (R Z5798 u107 107) u117 117),Z1960,Z1960⟩,⟨(R u63 Z2836 63),(R Z6915 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4026 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z973 20),Z5030,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2023 71),(R Z5874 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),(R Z6969 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,Z4471,Z296,Z296⟩,⟨(R u20 Z1187 20),Z5296,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2294 u76 76),Z6252,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R (R Z7255 u28 28) u52 52),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4801 u12 12) u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1516 62),Z5559,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2469,Z6708,Z2469,Z2469⟩,⟨Z3603,(R Z7562 u52 52),Z3603,Z3603⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4883 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),Z5709,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2662,(R Z6835 u68 68),Z2662,Z2662⟩,⟨Z3805,Z7827,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4091,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1073 u117 117),Z5215,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2117 121),(R Z5984 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7021,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4590 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5432 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2342,Z6356,Z2342,Z2342⟩,⟨Z3359,Z7339,Z3359,Z3359⟩⟩,⟨⟨Z620,(R (R Z4819 u12 12) u76 76),Z620,Z620⟩,⟨Z1620,(R Z5601 u96 96),Z1620,Z1620⟩,⟨(R Z2506 u104 104),(R (R Z6738 u28 28) u68 68),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3658,(R Z7596 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4929,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1876,Z5733,Z1876,Z1876⟩,⟨Z2738,(R (R Z6872 u52 52) u68 68),Z2738,Z2738⟩,Z3861⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4239 u117 117),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1106,(R Z5242 u96 96),Z1106,Z1106⟩,⟨(R u98 Z2180 98),Z6057,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7090 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4659 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,(R Z5475 u107 107),Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z6452,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,(R Z7409 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z652,(R (R Z4839 u12 12) u76 76),Z652,Z652⟩,⟨(R u98 Z1743 98),(R Z5625 u96 96),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u98 Z2589 98),(R Z6779 u68 68),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3712,(R Z7690 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z845 65),Z4972,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1923 u117 117),Z5769,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2792 62),Z6894,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4405 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5270,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2250,Z6168,Z2250,Z2250⟩,⟨(R Z3123 u122 122),(R Z7170 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5515 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u63 Z2413 63),(R (R Z6564 u28 28) u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3472,Z7494,Z3472,Z3472⟩⟩,⟨⟨Z689,(R (R Z4860 u12 12) u76 76),Z689,Z689⟩,⟨(R u98 Z1762 98),Z5658,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2643,(R (R Z6804 u52 52) u68 68),Z2643,Z2643⟩,⟨Z3760,(R Z7730 u52 52),Z3760,Z3760⟩⟩,⟨⟨Z909,Z5005,Z909,Z909⟩,⟨Z1977,(R (R Z5812 u107 107) u117 117),Z1977,Z1977⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6920,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z3994 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4034 u12 12) u76 76) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5036,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2041,Z5926,Z2041,Z2041⟩,⟨(R u121 Z2955 121),(R Z6977 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4518 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5308 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2306,Z6284,Z2306,Z2306⟩,⟨Z3318,Z7294,Z3318,Z3318⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4805 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u31 Z1555 31),(R Z5568 u117 117),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R Z2478 u64 64),(R Z6715 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3613,(R Z7578 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4889 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,(R Z5713 u117 117),Z1827,Z1827⟩,⟨Z2694,(R (R Z6841 u28 28) u68 68),Z2694,Z2694⟩,⟨Z3826,(R Z7834 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4099,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,Z5224,Z1077,Z1077⟩,⟨(R Z2131 u107 107),(R Z6008 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3021 57),Z7026,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4607 u107 107) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R Z5436 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2348,(R Z6384 u104 104),Z2348,Z2348⟩,⟨Z3376,(R Z7343 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z628,(R (R Z4824 u12 12) u76 76),Z628,Z628⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5608 u96 96) u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u57 Z2518 57),(R Z6744 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,(R Z7616 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4933 u117 117),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1888,(R Z5739 u117 117),Z1888,Z1888⟩,⟨(R Z2744 u61 61),(R (R Z6879 u52 52) u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4320 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,Z5248,Z1114,Z1114⟩,⟨Z2198,(R Z6084 u104 104),Z2198,Z2198⟩,⟨Z3104,(R Z7105 u52 52),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4734 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,(R Z5484 u117 117),Z1370,Z1370⟩,⟨(R u126 Z2388 126),Z6484,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,(R Z7421 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z663,(R (R Z4843 u12 12) u76 76),Z663,Z663⟩,⟨(R u98 Z1750 98),(R Z5630 u96 96),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u98 Z2602 98),(R (R Z6788 u68 68) u104 104),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3727,(R (R Z7695 u28 28) u52 52),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z853 65),(R Z4981 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1939,Z5777,Z1939,Z1939⟩,⟨(R (R Z2821 u117 117) u120 120),Z6898,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4423 u96 96),Z247,Z247⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2259,Z6184,Z2259,Z2259⟩,⟨(R u62 Z3192 62),Z7202,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4771 u12 12) u76 76) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1455,Z5532,Z1455,Z1455⟩,⟨Z2423,Z6644,Z2423,Z2423⟩,⟨Z3503,(R Z7510 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4864 u12 12) u76 76) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1770,Z5665,Z1770,Z1770⟩,⟨Z2647,(R (R Z6813 u68 68) u104 104),Z2647,Z2647⟩,⟨Z3775,(R Z7751 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u20 Z919 20),Z5010,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1987 7),Z5823,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6926,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4043 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,Z5042,Z1044,Z1044⟩,⟨(R u56 Z2050 56),(R Z5957 u68 68),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2959 121),Z6985,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4526,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5421,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2318 u61 61),Z6300,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3326,Z7309,Z3326,Z3326⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4809 u12 12) u76 76) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u31 Z1564 31),(R Z5587 u96 96),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2487,(R Z6727 u68 68),Z2487,Z2487⟩,⟨Z3619,(R Z7586 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4896 u12 12) u76 76),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z5719 u107 107),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R Z2713 u120 120),(R (R Z6845 u28 28) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3830,(R (R Z7846 u52 52) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4200,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,Z5229,Z1082,Z1082⟩,⟨(R Z2160 u34 34),(R (R Z6024 u52 52) u68 68),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7035,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z334,Z4625,Z334,Z334⟩,⟨(R u90 Z1317 90),Z5443,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u62 Z2358 62),Z6408,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,(R (R Z7360 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨Z638,(R (R (R (R Z4829 u12 12) u76 76) u96 96) u107 107),Z638,Z638⟩,⟨(R u65 Z1698 65),(R Z5612 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z6750 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R Z7628 u52 52),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z817 1),Z4958,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,(R Z5755 u107 107),Z1898,Z1898⟩,⟨(R u62 Z2777 62),Z6884,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4355 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),Z5258,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,Z6120,Z2210,Z2210⟩,⟨Z3114,(R (R Z7132 u28 28) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4739 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,Z5494,Z1387,Z1387⟩,⟨(R u126 Z2394 126),(R Z6496 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3447,(R (R Z7451 u28 28) u52 52),Z3447,Z3447⟩⟩,⟨⟨Z667,(R (R Z4849 u12 12) u76 76),Z667,Z667⟩,⟨(R u98 Z1754 98),(R Z5638 u96 96),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2629,(R Z6793 u68 68),Z2629,Z2629⟩,⟨Z3737,Z7714,Z3737,Z3737⟩⟩,⟨⟨Z864,(R Z4985 u96 96),Z864,Z864⟩,⟨(R Z1950 u34 34),(R Z5791 u107 107),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6904,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,(R (R Z4435 u96 96) u107 107),Z270,Z270⟩,⟨(R u71 Z1158 71),(R (R Z5281 u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2279,Z6212,Z2279,Z2279⟩,⟨(R u126 Z3197 126),Z7216,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z440,(R (R (R Z4775 u12 12) u76 76) u107 107),Z440,Z440⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5538 u117 117),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2451 u127 127),Z6661,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3519,(R Z7520 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1790,(R Z5673 u107 107),Z1790,Z1790⟩,⟨Z2652,(R Z6817 u68 68),Z2652,Z2652⟩,⟨Z3782,(R (R Z7759 u28 28) u104 104),Z3782,Z3782⟩⟩,⟨⟨Z958,Z5015,Z958,Z958⟩,⟨(R u7 Z1995 7),Z5830,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6934,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,(R (R (R Z4013 u12 12) u76 76) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32471 ok32471)
