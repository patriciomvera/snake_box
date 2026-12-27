import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38612 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539291) (lf 855785095276511268) (lf 286725)) (node (lf 7181017131) (lf 774704904928591900) (lf 7181017131) (lf 7181017131)) (node (lf 99740291233317385788735498) (lf 963882477557563468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805189808295) (lf 7305793433487435923464) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 109960827576452) (lf 136348502523915) (lf 8191327243009885143088) (lf 109960827576452)) (node (lf 11879702701) (lf 1035927976698888232) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292552) (lf 1130493675819008012) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 679987) (lf 7969786150348663422988) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 864791193341919286) (lf 5570224147) (lf 5570224147)) (node (lf 532541) (lf 8412616112101741101100) (lf 532541) (lf 532541)) (node (lf 6510288983) (lf 1130514568285077542) (lf 6510288983) (lf 6510288983)) (node (lf 2105569) (lf 7010456384819777716246) (lf 2105569) (lf 2105569))) (node (node (lf 4228112411) (lf 1117004865827602443) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878649893058) (lf 1026920777712959542) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123160269275294) (lf 7969624018563054534664) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326251) (lf 93469494558756) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3359079) (lf 828759099599880230) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 864776897476165660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 1035945568885227606) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076801099) (lf 8781623031379431981064) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112710479126669) (lf 1026906486007955484) (lf 999910180299456586) (lf 112710479126669)) (node (lf 12416606357) (lf 1035937872303685672) (lf 12416606357) (lf 12416606357)) (node (lf 1728595) (lf 1130500273559961622) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 6493929535256949604372) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 100064887128118) (lf 10537312389) (lf 10537312389)) (node (lf 105565935550638) (lf 1026915279752085548) (lf 105565935550638) (lf 105565935550638)) (node (lf 136904298930377) (lf 1130507971886301232) (lf 136904298930377) (lf 136904298930377)) (node (lf 3383707) (lf 7969741119849947774998) (lf 3383707) (lf 3383707))) (node (node (lf 3422871587) (lf 126453166162010) (lf 3422871587) (lf 3422871587)) (node (lf 118210990497987) (lf 8486421113790339317824) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709890961617) (lf 84671522357256) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391803) (lf 122056931524646) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 8781623047872106397734) (lf 9463472261)) (node (lf 3288719403) (lf 963856088204754972) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 126450951569498) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941677) (lf 8191048000041778364428) (lf 1941677) (lf 1941677))) (node (node (lf 1187979) (lf 112159246352424) (lf 8781541999571487998020) (lf 1187979)) (node (lf 105015777091751) (lf 7114276904) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721031) (lf 1130514567479771162) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161176) (lf 111060607123476) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5972877333) (lf 1026926274868150283) (lf 5972877333) (lf 5972877333)) (node (lf 140750441922736) (lf 864791190053584950) (lf 140750441922736) (lf 140750441922736)) (node (lf 12765561280206010400794) (lf 1130514569895690302) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162391) (lf 7969930271034297679894) (lf 3162391) (lf 3162391))) (node (node (lf 88255274378863047984037892) (lf 125351439925259) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 8486529200181396406336) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007331) (lf 828752500516749320) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 107764890763326) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 3391869) (lf 8191327239711350259754) (lf 1122439)) (node (lf 16040452267) (lf 1116978477548781596) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 16845438984) (lf 6375989319) (lf 6375989319)) (node (lf 1958097) (lf 828753600296828940) (lf 1958097) (lf 1958097))) (node (node (lf 1140957193) (lf 900814492534374444) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 8412535047308448284716) (lf 12953526455) (lf 12953526455)) (node (lf 122609976631447) (lf 1130494776941264932) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056429) (lf 7305703368091958116372) (lf 2056429) (lf 2056429))) (node (node (lf 1286173) (lf 1026930675263766600) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 8412634131997808754742) (lf 14161633475) (lf 14161633475)) (node (lf 123160135041180) (lf 1130534361910591562) (lf 123160135041180) (lf 123160135041180)) (node (lf 3178789) (lf 828753601236353050) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952419553286) (lf 900805692213231644) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 1008916274136957000) (lf 14027399365) (lf 14027399365)) (node (lf 1062975421309026468) (lf 828759097586614280) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244369) (lf 118760812511306) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 1071957877390688292) (lf 548899)) (node (lf 95669055742090) (lf 7527091322972686172188) (lf 95669055742090) (lf 95669055742090)) (node (lf 113263389532298) (lf 1035940071327088716) (lf 113263389532298) (lf 113263389532298)) (node (lf 2040039) (lf 8191237149027105013768) (lf 2040039) (lf 2040039))) (node (node (lf 352267) (lf 774704907143184412) (lf 999903583229689918) (lf 352267)) (node (lf 11879686289) (lf 918839882200645672) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 1130507969470382092) (lf 14027448525) (lf 14027448525)) (node (lf 2023635) (lf 936849886958714892) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 963870384875814966) (lf 14161191059) (lf 14161191059)) (node (lf 4362575901) (lf 7896125292435443646508) (lf 4362575901) (lf 4362575901)) (node (lf 8120967257) (lf 1130534359494672422) (lf 8120967257) (lf 8120967257)) (node (lf 3187075) (lf 12349259798) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 1008923973335646294) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 1116992771199942710) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332690051161) (lf 7231790284410349322248) (lf 53332690051161) (lf 53332690051161)) (node (lf 3457325) (lf 108862657576996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3539303) (lf 909828290939273254) (lf 1597603)) (node (lf 95119232770189) (lf 900805693421453340) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 8486511197877514797142) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355938164705535279146) (lf 6493929530858903093260) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112711552835717) (lf 85771235967004) (lf 1071975470918910040) (lf 112711552835717)) (node (lf 12349489300) (lf 1008918473160097832) (lf 12349489300) (lf 12349489300)) (node (lf 6107619411) (lf 1130514567211335702) (lf 6107619411) (lf 6107619411)) (node (lf 974903) (lf 7674521155976508391444) (lf 974903) (lf 974903))) (node (node (lf 5838659603) (lf 900825487650652224) (lf 5838659603) (lf 5838659603)) (node (lf 105015575691422) (lf 8412724198492798189612) (lf 105015575691422) (lf 105015575691422)) (node (lf 136354006221000) (lf 1130517867491098672) (lf 136354006221000) (lf 136354006221000)) (node (lf 3326217) (lf 7969786155846221561878) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 136348502523994) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 8265105220901695832128) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214564942040) (lf 93467615510536) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522875) (lf 118758665027626) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 855785095679164458) (lf 10000375941)) (node (lf 3154468903) (lf 1026906483659063324) (lf 3154468903) (lf 3154468903)) (node (lf 8707800064226900869260) (lf 1026943867457142880) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 93467883945996) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 9060433960) (lf 7969930297422576746566) (lf 1695889)) (node (lf 135802102669479) (lf 1117015860944044072) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 16845668388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130777) (lf 130851816718356) (lf 16712130777) (lf 16712130777))) (node (node (lf 153937533648916) (lf 105562176831552) (lf 153937533648916) (lf 153937533648916)) (node (lf 5033730115) (lf 864791191127326774) (lf 5033730115) (lf 5033730115)) (node (lf 761947) (lf 1130534361105285182) (lf 761947) (lf 761947)) (node (lf 3326231) (lf 93468823470106) (lf 3326231) (lf 3326231))) (node (node (lf 15369281699) (lf 1117018061242564708) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852041) (lf 1116998268758081600) (lf 48933703852041) (lf 48933703852041)) (node (lf 1603340847750594628) (lf 7969732104954111623176) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3408201) (lf 122058542137406) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122313) (lf 3506557) (lf 972878686393663536) (lf 1122313)) (node (lf 8781505959783715651750) (lf 918828887084204072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448519) (lf 1130500272620437512) (lf 14027448519) (lf 14027448519)) (node (lf 1941681) (lf 828755799320117260) (lf 1941681) (lf 1941681))) (node (node (lf 5435957257) (lf 918828891312324652) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 7527136367765052981292) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804116066455) (lf 1130507971080994852) (lf 135804116066455) (lf 135804116066455)) (node (lf 1941725) (lf 7969849205141493235732) (lf 1941725) (lf 1941725))) (node (node (lf 85837127663780156267462668) (lf 109960491778120) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6778560579) (lf 8265105215404137693238) (lf 6778560579) (lf 6778560579)) (node (lf 6510338135) (lf 1130534362850115672) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 8191120065332397817882) (lf 3162407) (lf 3162407))) (node (node (lf 819750800901554310) (lf 1026906483658653724) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564335817) (lf 1117002666804461640) (lf 14564335817) (lf 14564335817)) (node (lf 13208400238163494748198) (lf 7969786148149640167432) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424597) (lf 122060286967896) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 7969885242734605287460) (lf 1204357)) (node (lf 26941055131685) (lf 8486322014807327686684) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 8486511192379956658252) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876169) (lf 8191246156226359771144) (lf 1876169) (lf 1876169))) (node (node (lf 1400971) (lf 864776894657298443) (lf 972885284000301124) (lf 1400971)) (node (lf 450611) (lf 1035933474257109032) (lf 450611) (lf 450611)) (node (lf 14027432137) (lf 1130525561656688652) (lf 14027432137) (lf 14027432137)) (node (lf 2056371) (lf 7674701295563557027852) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 100064886997046) (lf 12013756563) (lf 12013756563)) (node (lf 532543) (lf 8486421102795223040044) (lf 532543) (lf 532543)) (node (lf 991321) (lf 1130511270018580522) (lf 991321) (lf 991321)) (node (lf 3252619) (lf 111060741341206) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 117657073172566) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 8265042170506912530496) (lf 56630151028807) (lf 56630151028807)) (node (lf 1585320401457348688) (lf 82472499068936) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 93469628776486) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 7305793449980110340134) (lf 1409359877)) (node (lf 130304007577741) (lf 900805694495195164) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 1117010363385987158) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742821) (lf 84671790792716) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046280383705464964) (lf 94560953106439) (lf 7969876249829001691198) (lf 7527046280383705464964)) (node (lf 1499191) (lf 1117004865827602472) (lf 1499191) (lf 1499191)) (node (lf 6241804357) (lf 16845586458) (lf 6241804357) (lf 6241804357)) (node (lf 16712130791) (lf 90169885884436) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782145171) (lf 963875882433953856) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028272) (lf 1026915280154820652) (lf 175926223028272) (lf 175926223028272)) (node (lf 51133398278171) (lf 138001461477438) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293453) (lf 7969849206241004863510) (lf 3293453) (lf 3293453))) (node (node (lf 12013854883) (lf 1035951068658057312) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 1026926274868363328) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859683) (lf 107761266884616) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 118759067680816) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 972878685991010346) (lf 13221666949)) (node (lf 7449468967) (lf 8412724189696705167388) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 1117015860944126048) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 108861046964236) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302663) (lf 126452897726504) (lf 8781623065464292442182) (lf 1302663)) (node (lf 105015642742935) (lf 126450951569448) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 2056376) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956054201) (lf 7231871355800711905300) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 50029725442067) (lf 1116998268757737483) (lf 50029725442067) (lf 50029725442067)) (node (lf 6644392003) (lf 900819987072614454) (lf 6644392003) (lf 6644392003)) (node (lf 6510321741) (lf 1130514570432561222) (lf 6510321741) (lf 6510321741)) (node (lf 3195163) (lf 108861986488346) (lf 3195163) (lf 3195163))) (node (node (lf 15369281669) (lf 1117019159478976523) (lf 15369281669) (lf 15369281669)) (node (lf 114912455614661) (lf 8486421118188385828936) (lf 114912455614661) (lf 114912455614661)) (node (lf 1603340847750348836) (lf 7231871349203642138632) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3260747) (lf 122058944790596) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4899086345) (lf 3408255) (lf 7969849220534656024624) (lf 4899086345)) (node (lf 26941055115281) (lf 1026915279751708712) (lf 26941055115281) (lf 26941055115281)) (node (lf 14966972619) (lf 1130512367248523272) (lf 14966972619) (lf 14966972619)) (node (lf 1712305) (lf 7674611223571009454092) (lf 1712305) (lf 1712305))) (node (node (lf 14026940557) (lf 1008900883591462956) (lf 14026940557) (lf 14026940557)) (node (lf 4228276251) (lf 8412580083304722071596) (lf 4228276251) (lf 4228276251)) (node (lf 9076770979996205891734) (lf 1130525563267301412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7449862207) (lf 7969876226739257507860) (lf 7449862207) (lf 7449862207))) (node (node (lf 121506572181645) (lf 112159514902604) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778626117) (lf 1026920777310224438) (lf 6778626117) (lf 6778626117)) (node (lf 6376087631) (lf 6051162634893771505672) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 909828290133966874) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663461) (lf 7084324429206577840156) (lf 26940786663461) (lf 26940786663461)) (node (lf 7969930299079227113608) (lf 9150593976835685220424) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15504007335) (lf 936849886690279432) (lf 15504007335) (lf 15504007335)) (node (lf 3359063) (lf 7969741127546529169444) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 8781623046772594769956) (lf 1204359)) (node (lf 26941055082509) (lf 864776896402423836) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688581) (lf 1026932872340865100) (lf 51132458688581) (lf 51132458688581)) (node (lf 61030211084363) (lf 7969930263337716285448) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 80999653353768227677749252) (lf 963856091493089308) (lf 972886383511928902) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 963880277192015912) (lf 1466515) (lf 1466515)) (node (lf 123709085524113) (lf 16845553686) (lf 123709085524113) (lf 123709085524113)) (node (lf 1126035161941164210) (lf 7674737324360576057356) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 172051) (lf 1026920777309929483) (lf 172051) (lf 172051)) (node (lf 516127) (lf 8265105209906579554348) (lf 516127) (lf 516127)) (node (lf 8120901705) (lf 1130522265135022122) (lf 8120901705) (lf 8120901705)) (node (lf 3416479) (lf 6272631657866327261206) (lf 3416479) (lf 3416479))) (node (node (lf 1335331) (lf 125351037190155) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 9150485886046581620800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212113) (lf 7305586267904576503816) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408183) (lf 108862791794726) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 7969885243834116915238) (lf 2483134469)) (node (lf 1062946280693907596) (lf 8412634117704157593628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301381) (lf 1117015860944044122) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 6493947545257412608012) (lf 7315693613) (lf 7315693613))) (node (node (lf 385055) (lf 100064886702120) (lf 8781623061066245931070) (lf 385055)) (node (lf 11437512784544503578646) (lf 1117010363385823272) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531272257321074708) (lf 138001058578458) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 16577781943) (lf 12349243412) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 1008911878707740736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 141300197695665) (lf 1116987273641803820) (lf 141300197695665) (lf 141300197695665)) (node (lf 50033349713947) (lf 138003206307928) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 7674728322658879438870) (lf 3244303) (lf 3244303))) (node (node (lf 8338730055520019054755) (lf 1117015862219309152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 8412724209487914467392) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504023779) (lf 118756383326216) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 13557497930) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73735) (lf 3539321) (lf 7969849217236121141290) (lf 73735)) (node (lf 12819243183) (lf 8486529180390187106332) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 1130480481410842632) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 7010501415318493364236) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695903) (lf 136348502523944) (lf 8191327260602071187536) (lf 1695903)) (node (lf 9076653869361651925142) (lf 7379517379178834346028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 16846028880) (lf 135804250415303) (lf 135804250415303)) (node (lf 892989) (lf 6494019607249497178132) (lf 892989) (lf 892989))) (node (node (lf 711654513434574986) (lf 109960223211592) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 900819988146356278) (lf 15235326147) (lf 15235326147)) (node (lf 6241755165) (lf 1130534361642156102) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 6272631660065350516762) (lf 3391773) (lf 3391773))) (node (node (lf 56628540153895) (lf 136348770959466) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 8265105225299742343240) (lf 14027399367) (lf 14027399367)) (node (lf 125909316706469) (lf 7969741112153366380552) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457357) (lf 118760544075846) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900799099506311300) (lf 3539327) (lf 7674737344151785357360) (lf 900799099506311300)) (node (lf 11215908654132681342992) (lf 864791188308672552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 1130525561388253192) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 7010555458514021908492) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 1116987273641295883) (lf 1204243) (lf 1204243)) (node (lf 1414164371881738266) (lf 7527172396562072010796) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 6510288983) (lf 138001058676774) (lf 6510288983) (lf 6510288983)) (node (lf 210014103650366) (lf 7674755343157132083220) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 990878240020267148) (lf 1026932874555457612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311491) (lf 8412724203990356328502) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025162911) (lf 7231754255613330292744) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457321) (lf 7969849208440028119066) (lf 3457321) (lf 3457321))) (node (node (lf 1333091880732508196) (lf 774704903854850076) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 58829979639883) (lf 1035937872572366920) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781959) (lf 7231979435594699227144) (lf 16577781959) (lf 16577781959)) (node (lf 3391835) (lf 828759099465662500) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 909828290805055524) (lf 548869)) (node (lf 7181033515) (lf 9150359765465805717532) (lf 7181033515) (lf 7181033515)) (node (lf 113813212455107) (lf 9150548943038434689100) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870067985174806694) (lf 7453367386077380771848) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 85770966990876) (lf 8781623053369664536624) (lf 1138699)) (node (lf 12953460911) (lf 100062672109608) (lf 12953460911) (lf 12953460911)) (node (lf 101553310987325458780586000) (lf 1130494775330652172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1666396739890462770) (lf 855785093665898508) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 900819990092513334) (lf 10134659219) (lf 10134659219)) (node (lf 499757) (lf 8486403088396713525292) (lf 499757) (lf 499757)) (node (lf 5973401673) (lf 1130517866820010022) (lf 5973401673) (lf 5973401673)) (node (lf 2105537) (lf 8191048005539336503318) (lf 2105537) (lf 2105537))) (node (node (lf 6375596059) (lf 1117004867103031372) (lf 6375596059) (lf 6375596059)) (node (lf 918844288368394372) (lf 9150611981338590085174) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1008928926440472734) (lf 81372987424776) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375405) (lf 96768029491236) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3408231) (lf 7305703377987562766374) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 9150449837458353291292) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 117654858448982) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 81373255860236) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 1026906486276390940) (lf 972891881070067792) (lf 112711552868493)) (node (lf 12013838485) (lf 109958276907048) (lf 12013838485) (lf 12013838485)) (node (lf 712787) (lf 138001058545686) (lf 712787) (lf 712787)) (node (lf 8121147447) (lf 7010438369321756573716) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771907383428) (lf 1116992772206690358) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935550622) (lf 1035922479141044268) (lf 105565935550622) (lf 105565935550622)) (node (lf 1117015867454570696) (lf 1130511270421233712) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178761) (lf 6494019608349008805910) (lf 3178761) (lf 3178761))) (node (node (lf 6644097059) (lf 7114276875) (lf 6644097059) (lf 6644097059)) (node (lf 127008023060679) (lf 918839884214009920) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345441489) (lf 828747002958528520) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440955) (lf 104465013653546) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3424627) (lf 828759099868315690) (lf 10000343173)) (node (lf 3288719399) (lf 8265105201110486532124) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 1117019159478976602) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 8781343810401557757964) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 112155286634507) (lf 7969930296323065118788) (lf 1187975)) (node (lf 105015777091735) (lf 136347495645224) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775720983) (lf 1130517866014703642) (lf 52232775720983) (lf 52232775720983)) (node (lf 25233924214) (lf 114359142055956) (lf 25233924214) (lf 25233924214))) (node (node (lf 5972877321) (lf 1026926277485690944) (lf 5972877321) (lf 5972877321)) (node (lf 140750441873584) (lf 8265006136212335362102) (lf 140750441873584) (lf 140750441873584)) (node (lf 12765570287405265141786) (lf 1130517868430622782) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 8191327228716233981974) (lf 3227927) (lf 3227927))) (node (node (lf 10773348921001831055364) (lf 125353654567012) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933703852101) (lf 1026926275271098432) (lf 48933703852101) (lf 48933703852101)) (node (lf 1035953273856082082) (lf 7231862342004387381256) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 111063425695806) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3416479) (lf 855785096081817648) (lf 1237127)) (node (lf 12819226791) (lf 819749693805658152) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 1130493675550572552) (lf 7449731143) (lf 7449731143)) (node (lf 1958065) (lf 7453232280287582666764) (lf 1958065) (lf 1958065))) (node (node (lf 3288473613) (lf 900814488306286603) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 819749697295401004) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 1130496975964553252) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056413) (lf 7674638249566820237332) (lf 2056413) (lf 2056413))) (node (node (lf 15944730714125) (lf 1035937874518523976) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 8486421108292781178934) (lf 15235375299) (lf 15235375299)) (node (lf 1826911) (lf 1130525566220091472) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 7453232287984164061210) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952352403462) (lf 918820090991149084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 1026930672914874440) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 7231916385199915925512) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 122059347443786) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 7969849213937586257956) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 819740900128636956) (lf 94569476931722) (lf 94569476931722)) (node (lf 112163810721930) (lf 112157300310092) (lf 112163810721930) (lf 112163810721930)) (node (lf 1892553) (lf 7453376393276635529224) (lf 1892553) (lf 1892553))) (node (node (lf 614411) (lf 819740903148535836) (lf 891820490707484740) (lf 614411)) (node (lf 12953460881) (lf 963875879145439272) (lf 12953460881) (lf 12953460881)) (node (lf 14027448521) (lf 1130512367516958732) (lf 14027448521) (lf 14027448521)) (node (lf 2023603) (lf 972878683977744396) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 963870385144250422) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 918828888023990316) (lf 4094009373) (lf 4094009373)) (node (lf 794713) (lf 1130500274902138922) (lf 794713) (lf 794713)) (node (lf 3195139) (lf 104463671476246) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 1008923973604081750) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878649892996) (lf 7527172407557188288576) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332690018385) (lf 7305577260705321746440) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 111061680865316) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 972878685722574886) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 8265042150715703230492) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 9150593984532266614870) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355929156955920744490) (lf 7231799293808627335180) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112711552966797) (lf 1116978478555529244) (lf 1071978769453793374) (lf 112711552966797)) (node (lf 101167016476820) (lf 1026932871938015272) (lf 101167016476820) (lf 101167016476820)) (node (lf 14430134467) (lf 1130517865746268182) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 8191029990041315360788) (lf 7986798679) (lf 7986798679))) (node (node (lf 3691241495) (lf 900825483422728203) (lf 3691241495) (lf 3691241495)) (node (lf 1581121) (lf 1008900881645305900) (lf 1581121) (lf 1581121)) (node (lf 1117015867454570696) (lf 1130522265537675312) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178765) (lf 909828289865531414) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 136347495645195) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 8412679173491640680512) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153045214564942032) (lf 96766150443016) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 122057199960106) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 882806693443436586) (lf 11074117765)) (node (lf 4228243499) (lf 1035913683048022044) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132620) (lf 9150612004428334268512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960551) (lf 12349177868) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302667) (lf 123154362794024) (lf 8191291226307494019142) (lf 1302667)) (node (lf 135802102669463) (lf 1035953265466703912) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 16845684774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130745) (lf 6272631656766815633428) (lf 16712130745) (lf 16712130745))) (node (node (lf 153937533648904) (lf 105560230330379) (lf 153937533648904) (lf 153937533648904)) (node (lf 6644342851) (lf 9150449851752004452406) (lf 6644342851) (lf 6644342851)) (node (lf 6241869901) (lf 1130512371275055172) (lf 6241869901) (lf 6241869901)) (node (lf 3424537) (lf 12349292570) (lf 3424537) (lf 3424537))) (node (node (lf 11611185285) (lf 126452897759334) (lf 11611185285) (lf 11611185285)) (node (lf 12101460473106039095364) (lf 918844281186779208) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1603340847750594596) (lf 6272640657369000624136) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3457353) (lf 108864805060676) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1140924421) (lf 3539325) (lf 999900284157935664) (lf 1140924421)) (node (lf 1450033) (lf 963864884028997672) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 138001058430984) (lf 14966989007) (lf 14966989007)) (node (lf 15906513073) (lf 7010528436916257636364) (lf 15906513073) (lf 15906513073))) (node (node (lf 5436219409) (lf 963864887317676076) (lf 5436219409) (lf 5436219409)) (node (lf 4228358187) (lf 7896071249239915102252) (lf 4228358187) (lf 4228358187)) (node (lf 9076798002144061571270) (lf 1130512369127571492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754267504860) (lf 7305793440084505690132) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10478164998020038557708) (lf 1117002667811340360) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 5167980613) (lf 8486466144289054965814) (lf 5167980613) (lf 5167980613)) (node (lf 6510338127) (lf 1130534363252768862) (lf 6510338127) (lf 6510338127)) (node (lf 3211559) (lf 828759098794573850) (lf 3211559) (lf 3211559))) (node (node (lf 1035923583015338118) (lf 85769020833820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013001) (lf 8412724213885960978504) (lf 119311039013001) (lf 119311039013001)) (node (lf 13208400242012120989734) (lf 855785093397463048) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473749) (lf 130856380121176) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 7969903257133114802212) (lf 1335429)) (node (lf 26941055131661) (lf 9150404801462079504412) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140427) (lf 1008918473831350348) (lf 51132727140427) (lf 51132727140427)) (node (lf 16711983305) (lf 8781541966586139164680) (lf 16711983305) (lf 16711983305))) (node (node (lf 1663115) (lf 900805696441352220) (lf 999906881764573252) (lf 1663115)) (node (lf 417811) (lf 105560230330408) (lf 417811) (lf 417811)) (node (lf 15101206733) (lf 1130534357749841932) (lf 15101206733) (lf 15101206733)) (node (lf 1859795) (lf 7969849200743446724620) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 1008906381149601846) (lf 14161240211) (lf 14161240211)) (node (lf 4362592311) (lf 918828889097732140) (lf 4362592311) (lf 4362592311)) (node (lf 66526963769417) (lf 1130512369530224682) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293443) (lf 114359276273686) (lf 3293443) (lf 3293443))) (node (node (lf 14966579351) (lf 1117010364392734806) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 8412616123096857378880) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401457315920) (lf 828744803935240200) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 96768163708966) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3506539) (lf 7674728331454972461094) (lf 2483101701)) (node (lf 130303739076749) (lf 9150485866255372320796) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 1026943867054456922) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742797) (lf 6051225687487578062860) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046286980976582794) (lf 94560953106443) (lf 7674737351848366751806) (lf 7527046286980976582794)) (node (lf 30239992635415) (lf 1008923970718318632) (lf 30239992635415) (lf 30239992635415)) (node (lf 5570600981) (lf 1130494776270176282) (lf 5570600981) (lf 5570600981)) (node (lf 16712130775) (lf 91269397528596) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782210711) (lf 963875879145439243) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223011888) (lf 9150611975841031946284) (lf 175926223011888) (lf 175926223011888)) (node (lf 51133398212635) (lf 138001998348358) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326221) (lf 8191210135125922136086) (lf 3326221) (lf 3326221))) (node (node (lf 15235080355) (lf 123154631311456) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 1035933474257322048) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040483) (lf 108860778528776) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 12752191550) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 999900283755282474) (lf 13221798021)) (node (lf 7449600047) (lf 8486511165991677591580) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 9150621013826612281444) (lf 5436465227) (lf 5436465227)) (node (lf 7449927727) (lf 111060070252556) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433735) (lf 126450682626059) (lf 8191291228506517274698) (lf 1433735)) (node (lf 135802505322647) (lf 1117019159478976552) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881991) (lf 16845881406) (lf 122610110881991) (lf 122610110881991)) (node (lf 16711884985) (lf 7305658332095684329492) (lf 16711884985) (lf 16711884985))) (node (node (lf 6107144219) (lf 918844284206678088) (lf 6107144219) (lf 6107144219)) (node (lf 13356277955) (lf 8265042165009354391606) (lf 13356277955) (lf 13356277955)) (node (lf 6510321693) (lf 1130517868967493702) (lf 6510321693) (lf 6510321693)) (node (lf 3277083) (lf 111061009776666) (lf 3277083) (lf 3277083))) (node (node (lf 1026915284114751620) (lf 1117019160754192486) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 918844282260521032) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676963) (lf 7305658325498614562824) (lf 15906676963) (lf 15906676963)) (node (lf 3293515) (lf 130855037943876) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4899282953) (lf 3441023) (lf 7305793455477668479024) (lf 4899282953)) (node (lf 35737416572945) (lf 1035922479140667432) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040714443) (lf 1130514566271811592) (lf 16040714443) (lf 16040714443)) (node (lf 17248690353) (lf 7969759128750899150860) (lf 17248690353) (lf 17248690353))) (node (node (lf 11879456905) (lf 1008900883859898412) (lf 11879456905) (lf 11879456905)) (node (lf 4228210715) (lf 8486367059599694495788) (lf 4228210715) (lf 4228210715)) (node (lf 9076798002144061472918) (lf 1130534359360454692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640652382) (lf 8781532965983954173972) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 86321998758028) (lf 1008918475777507404) (lf 86321998758028) (lf 86321998758028)) (node (lf 6778560517) (lf 1035927976699183158) (lf 6778560517) (lf 6778560517)) (node (lf 6376087583) (lf 6272523563778688778248) (lf 6376087583) (lf 6376087583)) (node (lf 3326247) (lf 936849887898239002) (lf 3326247) (lf 3326247))) (node (node (lf 22542605918217) (lf 7379472334386467536924) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 8486529204579442917448) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 972878683709308936) (lf 16577847527) (lf 16577847527)) (node (lf 3408215) (lf 828755800930730020) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 828755801064947750) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 8265006121918684200988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710789) (lf 9150611993433217990732) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030211084331) (lf 8191291192222633558024) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 81000833945388945089052676) (lf 85767946993675) (lf 1071965575314260038) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 109957203165224) (lf 12282388643) (lf 12282388643)) (node (lf 14027399313) (lf 1130493676490096662) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 8781559983183671934988) (lf 2023543) (lf 2023543))) (node (node (lf 237589) (lf 1026920779927552054) (lf 237589) (lf 237589)) (node (lf 106115691372719) (lf 963864885371519020) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709622509769) (lf 1130525563669954602) (lf 123709622509769) (lf 123709622509769)) (node (lf 3449251) (lf 6493992586751244533782) (lf 3449251) (lf 3449251))) (node (node (lf 2617548835) (lf 125353654517850) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 918839883140268096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 7674521149379438624776) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 111061815083046) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 7969903258232626429990) (lf 4630618117)) (node (lf 1062944631225090188) (lf 8486421093999130017820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 1035953265466703962) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 828747003226963980) (lf 7315497005) (lf 7315497005))) (node (node (lf 647199) (lf 105562176487464) (lf 7674737355146901635140) (lf 647199)) (node (lf 11437512780695877238806) (lf 123151745499176) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1531274456344330260) (lf 1130507970409906202) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 16577650871) (lf 104463537258516) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386419851398) (lf 1008911876090232843) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115624272048) (lf 7379562420672666271798) (lf 106115624272048) (lf 106115624272048)) (node (lf 12765570287955625001034) (lf 138003608961118) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260687) (lf 7969876227838769135638) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 8486511185782886891584) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789635) (lf 122054918258696) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 13960151120) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 3187075) (lf 8781505956480817807402) (lf 188423)) (node (lf 16040468655) (lf 1026906484061798428) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 1130484879457419272) (lf 5302214727) (lf 5302214727)) (node (lf 131407076245678) (lf 7674584201973245181964) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 136347495235595) (lf 8781623070961850581072) (lf 1695919)) (node (lf 9076626847213796245654) (lf 7527091331768779194412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 16846094424) (lf 119311441649815) (lf 119311441649815)) (node (lf 761917) (lf 828755799856988180) (lf 761917) (lf 761917))) (node (node (lf 86871888846986) (lf 109960491647048) (lf 86871888846986) (lf 86871888846986)) (node (lf 13624729795) (lf 9150485880549023481910) (lf 13624729795) (lf 13624729795)) (node (lf 15101305037) (lf 1130517869235929162) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 6493992588950267789338) (lf 3440925) (lf 3440925))) (node (node (lf 56628540137507) (lf 774704900767809564) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455614601) (lf 8486466154184659615816) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 8781397851398063046664) (lf 15906676933) (lf 15906676933)) (node (lf 3490125) (lf 122059079008326) (lf 3490125) (lf 3490125)))) (node (node (node (lf 900799099506311300) (lf 9060024331) (lf 7969885249331675054128) (lf 900799099506311300)) (node (lf 11215908654132681310224) (lf 900819985864507432) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8781650092566125297862) (lf 1130534357481406472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974899) (lf 7231916387398939181068) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 1116987274916986924) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371881672730) (lf 7896107278036934131756) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 5973401673) (lf 1130507971215212582) (lf 5973401673) (lf 5973401673)) (node (lf 2105593) (lf 7969930269934786052116) (lf 2105593) (lf 2105593))) (node (node (lf 120956816359564) (lf 112157300195339) (lf 120956816359564) (lf 120956816359564)) (node (lf 125907840344261) (lf 8486511180285328752694) (lf 125907840344261) (lf 125907840344261)) (node (lf 123160269340878) (lf 7305541231908302716936) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195179) (lf 8191210137324945391642) (lf 3195179) (lf 3195179))) (node (node (lf 1333091880732508168) (lf 8264916049926136627228) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 99739700883462732043010058) (lf 9150620998433449492552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15503777959) (lf 7305766411889671651336) (lf 15503777959) (lf 15503777959)) (node (lf 3440987) (lf 7010555471708161441828) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286739) (lf 3277151) (lf 936849888569327652) (lf 286739)) (node (lf 90068884478223274941366282) (lf 7084369465202851627036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 1008918473160212556) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1892581) (lf 7674728314962298044424) (lf 1892581) (lf 1892581))) (node (node (lf 106507) (lf 85771235426332) (lf 909831590682116158) (lf 106507)) (node (lf 106114751766673) (lf 1116992771199516712) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396576851988690042896) (lf 1130496974353940492) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056439) (lf 882806691430170636) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 900819990360948790) (lf 10403094675) (lf 10403094675)) (node (lf 499741) (lf 900814490588217388) (lf 499741) (lf 499741)) (node (lf 8120901719) (lf 1130522264866586662) (lf 8120901719) (lf 8120901719)) (node (lf 17248821441) (lf 91269531746326) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112407) (lf 117656804606038) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 1035927976967716918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122609909481630) (lf 828743704423596040) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391789) (lf 12349374500) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3424615) (lf 7969786164642314584102) (lf 1335443)) (node (lf 97318390292645) (lf 7527172387765978988572) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 1117010363385856086) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164705535475786) (lf 6051207673089068548108) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 95118293049477) (lf 1035913685262712860) (lf 999913478834339920) (lf 95118293049477)) (node (lf 12416491669) (lf 1117002666804314152) (lf 12416491669) (lf 12416491669)) (node (lf 745555) (lf 1130507970141470742) (lf 745555) (lf 745555)) (node (lf 974951) (lf 7231799298206673846292) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 1116992771199516683) (lf 1237015) (lf 1237015)) (node (lf 105565935485086) (lf 94565114265644) (lf 105565935485086) (lf 105565935485086)) (node (lf 123159866687688) (lf 1130512369932877872) (lf 123159866687688) (lf 123159866687688)) (node (lf 3211529) (lf 7453250300183650320406) (lf 3211529) (lf 3211529))) (node (node (lf 3422904355) (lf 9329000538) (lf 3422904355) (lf 3422904355)) (node (lf 118211393151171) (lf 9150503900445091135552) (lf 118211393151171) (lf 118211393151171)) (node (lf 9445746397716005191888) (lf 90169080578056) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473723) (lf 108863060230186) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3473779) (lf 7010555475006696325162) (lf 11074084997)) (node (lf 4228259887) (lf 9150548916650155622428) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132676) (lf 136347495776346) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 90169349013516) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 112159514787880) (lf 8191327254005001420868) (lf 1302673)) (node (lf 135802505339063) (lf 1026943867054456872) (lf 135802505339063) (lf 135802505339063)) (node (lf 47834326425623) (lf 1130525562596212762) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161176) (lf 118757188632596) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5972860937) (lf 1035933476472012864) (lf 5972860937) (lf 5972860937)) (node (lf 1597507) (lf 8412580088802280210486) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 1130522266477199422) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 90170288537626) (lf 3277079) (lf 3277079))) (node (node (lf 11611185315) (lf 1117018060974129252) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 9150611986836148224064) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 114361960628286) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3441021) (lf 882806693846089776) (lf 1368199)) (node (lf 16040452263) (lf 864785690750451752) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 1130494775062216712) (lf 7449862223) (lf 7449862223)) (node (lf 16040730801) (lf 7674593209172499939340) (lf 16040730801) (lf 16040730801))) (node (node (lf 5435957261) (lf 900814492802809900) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 9150404810258172526636) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804653068487) (lf 1130500274499485732) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105581) (lf 7969786154746709934100) (lf 2105581) (lf 2105581))) (node (node (lf 10478164998020038606868) (lf 1035937872303685643) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8338874188302428700867) (lf 918834386655871030) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034775) (lf 1130534362313244752) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 6494019610548032061466) (lf 3227941) (lf 3227941))) (node (node (lf 127005875298467) (lf 85767947091996) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 1035937872303833160) (lf 14564270277) (lf 14564270277)) (node (lf 61029808136231) (lf 7305703361494888349704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 118761215164496) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 7969876235535350530084) (lf 1106053)) (node (lf 95668988559498) (lf 8264961085922410414108) (lf 95668988559498) (lf 95668988559498)) (node (lf 113263322349706) (lf 1117004865827717196) (lf 113263322349706) (lf 113263322349706)) (node (lf 16711999689) (lf 7674737322161552801800) (lf 16711999689) (lf 16711999689))) (node (node (lf 1155211) (lf 819740903416971292) (lf 909834889216999492) (lf 1155211)) (node (lf 864788446912544912) (lf 105559156588584) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206735) (lf 1130514566540247052) (lf 15101206735) (lf 15101206735)) (node (lf 2056419) (lf 999900281742016524) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 100064618561590) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 138001058709546) (lf 8120901705) (lf 8120901705)) (node (lf 3219847) (lf 107762206408726) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 1026938369496236039) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 7896107289032050409536) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 7674512142180183867400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 114360215797796) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3391851) (lf 7231979452087373643814) (lf 1089541)) (node (lf 97318390243469) (lf 8412616103305648078876) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 9150611998930776129622) (lf 121510062301387) (lf 121510062301387)) (node (lf 13355938164155175485482) (lf 7453160222693544607756) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 6346382602072256233604) (lf 1116978477548142603) (lf 7305793463174249873470) (lf 6346382602072256233604)) (node (lf 11946721428) (lf 1035940071326973992) (lf 11946721428) (lf 11946721428)) (node (lf 14430134419) (lf 1130525562327777302) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 84672327663636) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 900825487919087680) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702576) (lf 9150593961442522431532) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136354476007624) (lf 1130525564072607792) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195149) (lf 936849887629803542) (lf 3195149) (lf 3195149))) (node (node (lf 15235063971) (lf 136348770959450) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 8486466149786613104704) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214564909264) (lf 12349145096) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375425) (lf 104465416306736) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 909828291207708714) (lf 13221601413)) (node (lf 7449468971) (lf 85769021243420) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 1035951066711900256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960527) (lf 104463000387596) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433739) (lf 125351036780551) (lf 8781587036667273412678) (lf 1433739)) (node (lf 105015642841255) (lf 125351439925288) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110882003) (lf 16845717546) (lf 122610110882003) (lf 122610110882003)) (node (lf 17249018073) (lf 6493992585651732906004) (lf 17249018073) (lf 17249018073))) (node (node (lf 153937533632520) (lf 105562445267008) (lf 153937533632520) (lf 153937533632520)) (node (lf 5033746499) (lf 7527172402059630149686) (lf 5033746499) (lf 5033746499)) (node (lf 6241869853) (lf 1130517868833275972) (lf 6241869853) (lf 6241869853)) (node (lf 3490073) (lf 104463939911706) (lf 3490073) (lf 3490073))) (node (node (lf 15369347237) (lf 126453166194790) (lf 15369347237) (lf 15369347237)) (node (lf 12101460469257547055112) (lf 8265060189303468556360) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1603336999258325028) (lf 828753600028393480) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 114362363281476) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4899020805) (lf 3359103) (lf 1071957878195994672) (lf 4899020805)) (node (lf 35737416622121) (lf 94564040146984) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040730831) (lf 1130507969201946632) (lf 16040730831) (lf 16040730831)) (node (lf 2105553) (lf 7305676342096147333132) (lf 2105553) (lf 2105553))) (node (node (lf 9731940489) (lf 963864887586111532) (lf 9731940489) (lf 9731940489)) (node (lf 4228358171) (lf 864785692495446060) (lf 4228358171) (lf 4228358171)) (node (lf 8191327264458147414166) (lf 1130514568150859812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986864223) (lf 7453367392674450538516) (lf 7986864223) (lf 7986864223))) (node (node (lf 86322065875085) (lf 1117002668079775816) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 9150548930943806783542) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338079) (lf 5682227753418909384712) (lf 6510338079) (lf 6510338079)) (node (lf 3227943) (lf 7453277323980437848090) (lf 3227943) (lf 3227943))) (node (node (lf 1035927981061849222) (lf 1116978477548240924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399305) (lf 8486511190180933402696) (lf 14027399305) (lf 14027399305)) (node (lf 16040911075) (lf 882806691161735176) (lf 16040911075) (lf 16040911075)) (node (lf 3490133) (lf 828753601907441700) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 7969930278730879074340) (lf 1597573)) (node (lf 24741897609229) (lf 7379562406379015110684) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162635) (lf 9150593979034708475980) (lf 59928820162635) (lf 59928820162635)) (node (lf 2040009) (lf 7674755336560062316552) (lf 2040009) (lf 2040009))) (node (node (lf 1155085) (lf 900805696709787676) (lf 1071964475802632260) (lf 1155085)) (node (lf 1499315) (lf 1116998268757737512) (lf 1499315) (lf 1499315)) (node (lf 14027432081) (lf 16845537300) (lf 14027432081) (lf 14027432081)) (node (lf 1859763) (lf 7969876222341210996748) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 1008906381418037302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516151) (lf 9150503889449974857772) (lf 516151) (lf 516151)) (node (lf 6510288969) (lf 1130514568553513002) (lf 6510288969) (lf 6510288969)) (node (lf 3318163) (lf 118757322850326) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 123151745499147) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 8486403099391829803072) (lf 56630687883331) (lf 56630687883331)) (node (lf 1585320401323098192) (lf 7010438362724686807048) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326257) (lf 12349390886) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630585349) (lf 3539307) (lf 7969876236634862157862) (lf 4630585349)) (node (lf 792728653582860428) (lf 7896125283639350624284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 1035951066443415642) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 6125012663782550487052) (lf 7315742765) (lf 7315742765))) (node (node (lf 7527046286980775231620) (lf 94567328481320) (lf 7969885257028256448574) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 1026938369496236072) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531274456747098180) (lf 1130496975293464602) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 16712130743) (lf 93468420816916) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 105562176700480) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 1035922479409578028) (lf 106115691389105) (lf 106115691389105)) (node (lf 52232909905947) (lf 138002266783818) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162383) (lf 7305793441184017317910) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 1117015861950873696) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 105560230543424) (lf 1646665) (lf 1646665)) (node (lf 7181475939) (lf 111059801817096) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 13154844740) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 1071957877793341482) (lf 7231862348606289805445)) (node (lf 11879702699) (lf 1008892085552283676) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 1117018059967381604) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 114358605185036) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 9060565032) (lf 8191327257303536304202) (lf 1695879)) (node (lf 7010591510958326464662) (lf 136347495776296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653084887) (lf 16845946950) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153058410315055288) (lf 7674593213570546450452) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6107160603) (lf 918844280247222283) (lf 6107160603) (lf 6107160603)) (node (lf 13624713411) (lf 8412616117599299239990) (lf 13624713411) (lf 13624713411)) (node (lf 761933) (lf 1130522267014070342) (lf 761933) (lf 761933)) (node (lf 3293467) (lf 114359544709146) (lf 3293467) (lf 3293467))) (node (node (lf 1368103) (lf 136348502524010) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9150503904843137646664) (lf 13490512069) (lf 13490512069)) (node (lf 15369789637) (lf 7453232278088559411208) (lf 15369789637) (lf 15369789637)) (node (lf 3375437) (lf 111063962566726) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 7674728336952530599984) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 94565113888808) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966972615) (lf 1130517864806744072) (lf 14966972615) (lf 14966972615)) (node (lf 1153052362329948336) (lf 8191120057635816423436) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14026940553) (lf 1035922481355735084) (lf 14026940553) (lf 14026940553)) (node (lf 3422904347) (lf 864785693569187884) (lf 3422904347) (lf 3422904347)) (node (lf 9076798001593970114710) (lf 1130496976098770982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640652350) (lf 7674737328758622568468) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 120956816408724) (lf 1008918476045942860) (lf 120956816408724) (lf 120956816408724)) (node (lf 97926681079912863791333380) (lf 100062672404534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 105784551419033653416149022) (lf 6493884492663606050824) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408169) (lf 972878684917268506) (lf 3408169) (lf 3408169))) (node (node (lf 26940786663433) (lf 7527046286976412385308) (lf 26940786663433) (lf 26940786663433)) (node (lf 50032947060803) (lf 1026930673317609544) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040911047) (lf 999900281473581064) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 7010528450110397169700) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3506533) (lf 7453250308979743342630) (lf 1597575)) (node (lf 90673421184014633310388236) (lf 8412580074508629049372) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 42336231399437) (lf 9150621000632472748108) (lf 42336231399437) (lf 42336231399437)) (node (lf 59930565173323) (lf 8781587002582412951560) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 81000834017446539126980612) (lf 85771235835932) (lf 936859785516154954) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 1008916274136809512) (lf 12282388627) (lf 12282388627)) (node (lf 15101206673) (lf 1130494776001740822) (lf 15101206673) (lf 15101206673)) (node (lf 991351) (lf 5682272796012252938260) (lf 991351) (lf 991351))) (node (node (lf 172037) (lf 1035927978913873974) (lf 172037) (lf 172037)) (node (lf 106115691372703) (lf 9150548925446248644652) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904298930391) (lf 1130534359763107882) (lf 136904298930391) (lf 136904298930391)) (node (lf 3514795) (lf 7969732112650693017622) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 126452897726554) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 8265060184905422045248) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345490649) (lf 7969669054559328321544) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522871) (lf 114360350015526) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 7969930279830390702118) (lf 2483200005)) (node (lf 1062946280693858444) (lf 918820093004709916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301325) (lf 125351439925338) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941733) (lf 7010456379322219577356) (lf 1941733) (lf 1941733))) (node (node (lf 647215) (lf 105557411561483) (lf 7969885260326791331908) (lf 647215)) (node (lf 101717107957927) (lf 125351037190184) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531274456746983444) (lf 1130511268944838682) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 1117028512710705334) (lf 107762072190996) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7896026205551422750854) (lf 1026926274868150279) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1153027620231119024) (lf 7527136373262611120182) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12765570287955625000986) (lf 1130511271360757822) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293455) (lf 7674737329858134196246) (lf 3293455) (lf 3293455))) (node (node (lf 55528357437477) (lf 1035953265466703883) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852103) (lf 1008911876761583680) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789603) (lf 6272631650169745866760) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 14497022040) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3219847) (lf 7969876238833885413418) (lf 319495)) (node (lf 11745452199) (lf 9150611967044938924060) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 1130485978969063432) (lf 6375989323) (lf 6375989323)) (node (lf 1958125) (lf 7969732107153134878732) (lf 1958125) (lf 1958125))) (node (node (lf 7600842271574581133446) (lf 819749699509993516) (lf 8781650096957661364312) (lf 7600842271574581133446)) (node (lf 9076653869361651826838) (lf 819749696221659180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 16846143582) (lf 135804250415255) (lf 135804250415255)) (node (lf 208914457788476) (lf 7231889370199221420052) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 85772310036618) (lf 1008916276754251848) (lf 85772310036618) (lf 85772310036618)) (node (lf 14161600707) (lf 918834385582129206) (lf 14161600707) (lf 14161600707)) (node (lf 15101304989) (lf 1130522267282505802) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 828752501724708890) (lf 3490077) (lf 3490077))) (node (node (lf 88858040197222780681601030) (lf 819740897712603164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 963880278534307912) (lf 14564270279) (lf 14564270279)) (node (lf 15906676901) (lf 6494019600652427411464) (lf 15906676901) (lf 15906676901)) (node (lf 3178833) (lf 130855172161606) (lf 3178833) (lf 3178833)))) (node (node (node (lf 109960357789828) (lf 100064618266635) (lf 7969903263730184568880) (lf 109960357789828)) (node (lf 11215908654132547092496) (lf 100061598367784) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1712209) (lf 1130488178260787212) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7305703363693911605260) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 864791193073483830) (lf 1812111379) (lf 1812111379)) (node (lf 1414163271698956314) (lf 900814489514475564) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 8120901719) (lf 1130511269750145062) (lf 8120901719) (lf 8120901719)) (node (lf 17249018081) (lf 84672461881366) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302559) (lf 112159515033676) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 1008906379203444790) (lf 112713432342661) (lf 112713432342661)) (node (lf 1008928926440472734) (lf 7453115184498247565320) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244331) (lf 8781623041275036631066) (lf 3244331) (lf 3244331))) (node (node (lf 1333091880732491784) (lf 8412490002516081475612) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 99740291179273090748661770) (lf 1117002666804592712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127008828350631) (lf 7674701293364533772296) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 7305703376888051138596) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548883) (lf 3318163) (lf 972878685588357156) (lf 548883)) (node (lf 783720904639398026) (lf 7379517370382741323804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 1026932871938129996) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15504023753) (lf 7969876220142187741192) (lf 15504023753) (lf 15504023753))) (node (node (lf 221195) (lf 774704906874748956) (lf 972881985465417790) (lf 221195)) (node (lf 12953460909) (lf 900825483422728232) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502259728) (lf 1130500272888872972) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 909828289194442764) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 918834388870463542) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 9150485875051465343020) (lf 4362575917) (lf 4362575917)) (node (lf 6510288969) (lf 1130525563401519142) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 96767089967126) (lf 3162371) (lf 3162371))) (node (node (lf 6375596055) (lf 117657073041494) (lf 6375596055) (lf 6375596055)) (node (lf 1026930679425286276) (lf 9150620988537844842550) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1843297) (lf 7010429355525432049672) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 107763145932836) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3457383) (lf 855785095410728998) (lf 1597587)) (node (lf 97318390292621) (lf 7896107269240841109532) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 8412724221582542372950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164705535475754) (lf 6272568601973985820684) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 112710479093893) (lf 85770967531548) (lf 999917876880851032) (lf 112710479093893)) (node (lf 12349489316) (lf 112156226453544) (lf 12349489316) (lf 12349489316)) (node (lf 679955) (lf 1130512368188047382) (lf 679955) (lf 679955)) (node (lf 974935) (lf 7453160227091591118868) (lf 974935) (lf 974935))) (node (node (lf 3691175955) (lf 1116992772475125814) (lf 3691175955) (lf 3691175955)) (node (lf 864796144030826654) (lf 1116987273641672748) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136354476007638) (lf 1130514568956166192) (lf 136354476007638) (lf 136354476007638)) (node (lf 3227913) (lf 7969759134248457289750) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 136347495645191) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 963875879414054976) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976714764496) (lf 91268592222216) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506491) (lf 111062083518506) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3506547) (lf 7969786166841337839658) (lf 13221568645)) (node (lf 7449485359) (lf 1008892084881145884) (lf 7449485359) (lf 7449485359)) (node (lf 8117504253868195217548) (lf 8486529217773582450784) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 91268860657676) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 117656804573224) (lf 8781623064364780814404) (lf 1433745)) (node (lf 101717107859607) (lf 123152416636968) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 1130534358689366042) (lf 52232641372183) (lf 52232641372183)) (node (lf 25233924184) (lf 122055723565076) (lf 25233924184) (lf 25233924184))) (node (node (lf 153933104447496) (lf 105560230330375) (lf 153933104447496) (lf 153933104447496)) (node (lf 4765294659) (lf 8486367065097252634678) (lf 4765294659) (lf 4765294659)) (node (lf 6510321755) (lf 1130525565012131902) (lf 6510321755) (lf 6510321755)) (node (lf 3293463) (lf 91269800181786) (lf 3293463) (lf 3293463))) (node (node (lf 125905692565667) (lf 1117018059967332363) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 9150620994035402981440) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930162520133) (lf 7674584199774221926408) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342663) (lf 118760007204926) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3473789) (lf 891813893100847152) (lf 1630343)) (node (lf 16040583343) (lf 900814488306286632) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 1130496974085505032) (lf 14027448523) (lf 14027448523)) (node (lf 1941713) (lf 7969741114352389636108) (lf 1941713) (lf 1941713))) (node (node (lf 3288473609) (lf 918828891043889196) (lf 3288473609) (lf 3288473609)) (node (lf 16711688377) (lf 7379562415175108132908) (lf 16711688377) (lf 16711688377)) (node (lf 122609976533143) (lf 138001058660388) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105565) (lf 891813891221798932) (lf 2105565) (lf 2105565))) (node (node (lf 10478164998020038606860) (lf 109960223342664) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 9150503894947532996662) (lf 1613893) (lf 1613893)) (node (lf 6510338139) (lf 1130525566756962392) (lf 6510338139) (lf 6510338139)) (node (lf 3309861) (lf 828755800259641370) (lf 3309861) (lf 3309861))) (node (node (lf 127005875364007) (lf 1008892084880736284) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 109958277054536) (lf 13490495625) (lf 13490495625)) (node (lf 13208400242012121219110) (lf 7674638242969750470664) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391829) (lf 122059750096976) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 7674737337554715590692) (lf 1138821)) (node (lf 1417261) (lf 8412535038512355262492) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 8412724216084984234060) (lf 1679437) (lf 1679437)) (node (lf 2040037) (lf 7969885227341442498568) (lf 2040037) (lf 2040037))) (node (node (lf 1269899) (lf 864776899422322716) (lf 936856486981271620) (lf 1269899)) (node (lf 1466419) (lf 1026926274868150312) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1130517865075179532) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056403) (lf 1071957875780075532) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 100061598367755) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 8412634126500250615852) (lf 4362592311) (lf 4362592311)) (node (lf 729161) (lf 1130507971483648042) (lf 729161) (lf 729161)) (node (lf 3227907) (lf 108861718052886) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 1035945571099918422) (lf 14966579355) (lf 14966579355)) (node (lf 56629748359235) (lf 900825484630753344) (lf 56629748359235) (lf 56629748359235)) (node (lf 1585320401457348696) (lf 7969660047360073564168) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 118758262374436) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3441003) (lf 7969849215037097885734) (lf 872488965)) (node (lf 130304007577765) (lf 8486403079600620503068) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 9150621006130030886998) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 7674521151578461880332) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 1116978478823964700) (lf 7674728344649111994430) (lf 7526974222789667537028)) (node (lf 12349374612) (lf 112157300195368) (lf 12349374612) (lf 12349374612)) (node (lf 117661905731730) (lf 1130534358420930582) (lf 117661905731730) (lf 117661905731730)) (node (lf 7986667575) (lf 7231817312605183361044) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 918839886160166976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223028284) (lf 8486529189186280128556) (lf 175926223028284) (lf 175926223028284)) (node (lf 52233044189259) (lf 1130534360165761072) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244301) (lf 972878684648833046) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 1026943869403299936) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 1008911876090445888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214430691536) (lf 104462731952136) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3408193) (lf 111062486171696) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 936849888971980842) (lf 11074183301)) (node (lf 4228243495) (lf 1116978477548650524) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898083468) (lf 9150621011627589025888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960495) (lf 107761535320076) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695883) (lf 125353386082344) (lf 8191327255104513048646) (lf 1695883)) (node (lf 105015642841239) (lf 1117018059967332392) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748167) (lf 16845766704) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018041) (lf 7674584206371291693076) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269787) (lf 1116998269764829248) (lf 1269787) (lf 1269787)) (node (lf 5570650179) (lf 7896107283534492270646) (lf 5570650179) (lf 5570650179)) (node (lf 794717) (lf 1130534361507938372) (lf 794717) (lf 794717)) (node (lf 3522841) (lf 107762474844186) (lf 3522841) (lf 3522841))) (node (node (lf 125905692565637) (lf 1117019160485757030) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101460473106039078920) (lf 8412634141893413404744) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13134568224772871192612) (lf 7010510420318724866056) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244363) (lf 118760409858116) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2751602697) (lf 3383707) (lf 7231979457584931782704) (lf 2751602697)) (node (lf 35737416605737) (lf 1008900880973791272) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893198023) (lf 1130511267736879112) (lf 13893198023) (lf 13893198023)) (node (lf 2105521) (lf 7453250294686092181516) (lf 2105521) (lf 2105521))) (node (node (lf 11879456909) (lf 94567328858156) (lf 11879456909) (lf 11879456909)) (node (lf 4093992987) (lf 8265006130714777223212) (lf 4093992987) (lf 4093992987)) (node (lf 9076798002144061571222) (lf 1130517866685792292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986864191) (lf 7674728321559367811092) (lf 7986864191) (lf 7986864191))) (node (node (lf 121506572230805) (lf 112156226453515) (lf 121506572230805) (lf 121506572230805)) (node (lf 6778593349) (lf 1008906378532306998) (lf 6778593349) (lf 6778593349)) (node (lf 6376087639) (lf 76974940848136) (lf 6376087639) (lf 6376087639)) (node (lf 3260711) (lf 882806692369694746) (lf 3260711) (lf 3260711))) (node (node (lf 1035927981531652230) (lf 6715389547731715719196) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270217) (lf 1008916274808094792) (lf 14564270217) (lf 14564270217)) (node (lf 15504007367) (lf 891813890416492552) (lf 15504007367) (lf 15504007367)) (node (lf 3539285) (lf 7305658340891777351716) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 8191327236412815376420) (lf 1138823)) (node (lf 59926403964965) (lf 7527136358968959959068) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388921869) (lf 8486529206778466173004) (lf 44535388921869) (lf 44535388921869)) (node (lf 136354878750920) (lf 7969903241739952013320) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 42334217805837) (lf 918820095219302428) (lf 936857586492899398) (lf 42334217805837)) (node (lf 1466531) (lf 918844280247222312) (lf 1466531) (lf 1466531)) (node (lf 15101206729) (lf 1130488178931875862) (lf 15101206729) (lf 15101206729)) (node (lf 1728691) (lf 7453376395475658784780) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 1026920779659116598) (lf 1220629) (lf 1220629)) (node (lf 516143) (lf 963864884297777196) (lf 516143) (lf 516143)) (node (lf 8120967257) (lf 1130517867088445482) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 122055857782806) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552459926) (lf 123154631229530) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98530627489893313900199942) (lf 900825485704495168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212121) (lf 7231799291609604079624) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359031) (lf 107763280150566) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 7674737338654227218470) (lf 1409392645)) (node (lf 1062946280693907620) (lf 918820091930968092) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871693) (lf 123152416637018) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693645) (lf 6272586616372495335436) (lf 7315693645) (lf 7315693645))) (node (node (lf 253963) (lf 100064618266664) (lf 7969930293024530235454) (lf 253963)) (node (lf 11437512784544503578662) (lf 1035945568885194792) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531274456747098132) (lf 1130500273828397082) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 16577781975) (lf 96766955749396) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191810515078) (lf 105559156588555) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 141300197744825) (lf 9150620983040286703660) (lf 141300197744825) (lf 141300197744825)) (node (lf 52232909840411) (lf 138002669437008) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 7453367393773962166294) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 1117015860944044043) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 1116998268757950528) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181492323) (lf 114358336749576) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 13289062470) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3506553) (lf 7453340383171314171946) (lf 1105927)) (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 1117019159479009382) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 118756651761676) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433759) (lf 9329000488) (lf 8781623067663315697738) (lf 1433759)) (node (lf 9076653869361651925158) (lf 7084369473998944649260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 16845979722) (lf 122610110881943) (lf 122610110881943)) (node (lf 893021) (lf 7969741118750436147220) (lf 893021) (lf 893021))) (node (node (lf 85232590831888008332066826) (lf 963880280480464968) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 8486403093894271664182) (lf 14161584323) (lf 14161584323)) (node (lf 761885) (lf 1130525565549002822) (lf 761885) (lf 761885)) (node (lf 3375389) (lf 118757591285786) (lf 3375389) (lf 3375389))) (node (node (lf 30239321546787) (lf 136347495776267) (lf 30239321546787) (lf 30239321546787)) (node (lf 119311039013063) (lf 963880277460566088) (lf 119311039013063) (lf 119311039013063)) (node (lf 15369789605) (lf 7674593206973476683784) (lf 15369789605) (lf 15369789605)) (node (lf 3440973) (lf 114362497499206) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79174032212100) (lf 3506559) (lf 7969876242132420296752) (lf 79174032212100)) (node (lf 11215841098488869093392) (lf 1116987273641295912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714439) (lf 1130522262853320712) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 8781415867995595816972) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 94567328989228) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371881738282) (lf 9150449846254446313516) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1777753) (lf 1130500274633703462) (lf 1777753) (lf 1777753)) (node (lf 210014640521278) (lf 7969885233938512265236) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 120956816408716) (lf 1026932874287022156) (lf 120956816408716) (lf 120956816408716)) (node (lf 112713432342723) (lf 1116992771199811638) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025162959) (lf 828739306377019400) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424553) (lf 999900282681540634) (lf 3424553) (lf 3424553))) (node (node (lf 26940786647049) (lf 7895981168451274506268) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 9150611991234194735176) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911015) (lf 1071957875511640072) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 7969759141945038684196) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3539301) (lf 7969759143044550311974) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 8486367050803601473564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710733) (lf 1117004865827848268) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930565173291) (lf 8191327221019652587528) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 95118293082253) (lf 1008892087766876188) (lf 972888582535184458) (lf 95118293082253)) (node (lf 12416606373) (lf 1026930672914726952) (lf 12416606373) (lf 12416606373)) (node (lf 8265082710607389065360) (lf 1130496975025029142) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147495) (lf 82473304375316) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 100064618692662) (lf 10537312403) (lf 10537312403)) (node (lf 864796144030826654) (lf 1008900880974168108) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136903762043081) (lf 138001058758704) (lf 136903762043081) (lf 136903762043081)) (node (lf 3547567) (lf 6494001593950499291158) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 126450683035659) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 8412634137495366893632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345490641) (lf 8191029983444245594120) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 118758396592166) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 8191327237512327004198) (lf 4630683653)) (node (lf 1433647) (lf 9150503880653881835548) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 1117018059967332442) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 7453178237092054122508) (lf 1941709) (lf 1941709))) (node (node (lf 81605370723245044590002182) (lf 109960223064104) (lf 8191246189211708604484) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 126450683035688) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1130512368456482842) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 108861583835156) (lf 2039929) (lf 2039929))) (node (node (lf 1543675913) (lf 1026926277217255488) (lf 1543675913) (lf 1543675913)) (node (lf 140750441922744) (lf 7896071254737473241142) (lf 140750441922744) (lf 140750441922744)) (node (lf 12765570287955624935450) (lf 1130512370872401982) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326223) (lf 7674755344256643710998) (lf 3326223) (lf 3326223))) (node (node (lf 10773096719422698307588) (lf 1035953267949748324) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007363) (lf 6493992579054663139336) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 14899675230) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3375485) (lf 7969903260431649685546) (lf 581639)) (node (lf 12819226795) (lf 9150620974244193681436) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 1130488177992351752) (lf 7449731147) (lf 7449731147)) (node (lf 2105583) (lf 6272640659568023879692) (lf 2105583) (lf 2105583))) (node (node (lf 1187857) (lf 864785690750451723) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631495) (lf 16846274670) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105595) (lf 7231916391796985692180) (lf 2105595) (lf 2105595))) (node (node (lf 86871821664394) (lf 1008916277022687304) (lf 86871821664394) (lf 86871821664394)) (node (lf 15235342531) (lf 8265060179407863906358) (lf 15235342531) (lf 15235342531)) (node (lf 14832738461) (lf 1130525565817438282) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 7453223280784909303834) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 864776894657396764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 9150548940839411433544) (lf 13490512009) (lf 13490512009)) (node (lf 15369543845) (lf 7969759126551875895304) (lf 15369543845) (lf 15369543845)) (node (lf 3211601) (lf 114362765934666) (lf 3211601) (lf 3211601)))) (node (node (node (lf 109960827576454) (lf 117656804573195) (lf 7969930285327948841008) (lf 109960827576454)) (node (lf 106114751783085) (lf 1026920777309929512) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 16845471756) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 7453277316283856453644) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 864791188308672523) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371210584090) (lf 8265042159511796252716) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 729175) (lf 1130512369261789222) (lf 729175) (lf 729175)) (node (lf 17249018049) (lf 828747003898052630) (lf 17249018049) (lf 17249018049))) (node (node (lf 2080595991) (lf 1117004866834595916) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 9150593966940080570422) (lf 125907840311429) (lf 125907840311429)) (node (lf 123160269340830) (lf 7674476113383164837896) (lf 123160269340830) (lf 123160269340830)) (node (lf 3309867) (lf 91270471270436) (lf 3309867) (lf 3309867))) (node (node (lf 1400875) (lf 8486276978811053899804) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 8265105227498765598796) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143297191) (lf 7969849198544423469064) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 7969786163542802956324) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p38612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c8a3523b8e6a216c3955239811a0104056520980c601e43718041008605e28eac46723a91da622f84631aa11c5e3e380bf0e2e1cfa38ac7690ee21c2438a87230f8a482291bc711246b1ce405f5233817e1cd439c87090e221c8c3e09209a41201d2918c84b0f8148be02e805f19fd48b60cc820ca457067c0ef52298bca0d341cf51d5811a4752913c6df0d221a1416d8343064148961a684c7073d488e02e81dd23860664685825f041948862738584a43f117c231921d9a4e452c692521ba296355a3a9c0f901fe477465a471999be1c643a98cd0a433011488f521781d6116413c521588a209e2909c72d242321743c75207808601da3a9d1ef238a098c03282c1065207a406580d9032a063401481a7081a333c6668cd7240e08441098c808e33098c0328719034e1d4c668520f90961d0a906c7430f27212c39c4279817e1cf413c87150f25325e9058cc5030e325a905c17f030632b2904c0030731481604380891969480e65a817f193d1d0642d87408e331c6413180650d22480c0f45201898e04ba3a9c2c103d11c663708263011a47f411b8cdf002600a438c9201018a03640be8195016202b4206840f02c2333401291dd00261b8413191fd046e019404492051992482465b8d2d1a4e03fc23285370c460ffc3a98156a41307dc108920700ee31ca903c623164a32c429b8cdca403098c03283290582480403b8ce71a3e07dc63552058dc2098c8fe8237240a0ca416082d11945481601291dd005203640ca8191081a328464d8c97195232b410886230a6e2c9238cccdf0d221c64901c2c1054d480636f80c5235147fe53a864b14e51c660148263011a47f40ea830d065203640ca840d0dc208dc6668cd70c462a0c3118a7515820c0c14886a9056e1e6438c87a105f214dc67882111a5947f60d7820ca3f70cd41608320a3f3090c02e80bf237e1ce4195871106421db415881dca3ef098c16d51f584ea45140ee51f390b61da28f8c85d0ea147be3708239047a024412f91eaa3db08f48f5c1a9041913ce207914b086a10c46ac8d4f1aca017c22a8347076e479c6b584710b0216142c384bf09e547a642d87bca3cf115402f8183017e1cd439c87090e221f743e084830aca0e5a3e8c85d0e6d1d4e3a988370fa1474e8e9873ca3571b7c8d551e5811e056a8f1c6df06420ca412c8342a3c31a44342806300ca0b6c8db51df818a0a328eec18d2349476e0818134a3b320dc3b751d790de20fa8e2c091238947562188408a267024c89951d383ba474638a8770a39f010403b51cd90e2472e431882ca3930b0c09a51c78ee202fc38a873ca38b097c10451c1811e47028e1c19f03b94706085815ea37f09d48dec0bf0f1a216c39a51bb88c211748dccd59229635828dbc0d101a60ca28dac0c5018e0ca28d9c06504c646c60d381e8a35f018403e51ad80ca098c0d381eaa357031c07991a986860c928d3c69d0dea439c36043e3808e0f8a8d2c08f02bd43a634e90e8a3471a3c34283ad075e11d4277432386020cba190c32301ae0c828d0c2670cb61e7606c83248e3f1c7c3ce519f836206cc34c51638abe458a8cec4b723371fb4362871d8e3a215a8ccc5530b1d465e34f86c0a32b054c0b24721909a1c84436871b8d3a1bda355c8510e361ec419644c98d560e4c2645193852a0aa28c8c6b505c61b528c7c7b3065d463636d832ea31706ac01551898e421eb28c3c7ad0e4221b48c151858352012c0e951838d521bda8c0c7ad0f2f21bc3cb517f8b1a45f63f38863101945ee09682b8a2f318fc375484390861a0a3adc75b0fd3214c3f447f78fee21bc3ab474d8e3a1d328bbc04f03a545d63ff88130f4d45ce43787f6a2e31fdc437884ca2df1c6c3cd82b8a2db13248b5c7e50fe321bc3f8516985160a0c06e51678cba1baa8b2c025004e170a8b1c0a102ed458609684caa2bf0974103515d8d8216348adc85110a6203a8acc6a906260ada8abc4fb22ab128c25a51538022009c1c1515184be081a8a7c06101e601da8a6c06107de01f2202c35b0809452e049846f06b610328a4c5ef0d31451e13b91458ed2216c3c651438f86450641b8744a27f0eb489ec5ef0bf21a6289dc0cf01aa00aa89cc6dd1032214c43241ab835606b434c513780ce11bc1d55135812631e4899c471081944c6359857aa25f1b4c296512d88f20372895c109095d44a62ad844aa24f1a1c34984ee8b23159c2c8512580c201da891c103024544862ad844ea23f01841f6807aa23b191c375511b80c203cc03d511980c20f9c03d44f3872e120c3de885b0fb91016049846f080913b6279868909d9445e36f86e30b5d167e2cf85990dd515fe639853718f10f46234806707a20d4c1d6457b8afe03642bd511580c211a41ed83ac87c7018407a83e300f1444e25584ad0d2e443c15351118dba0cb443088630f5d443e0e881c90055443635185170d89442e34791098abe1baa883c54b07ee18cc882c53b0dba1fdc881c86f10bd18a631983f70c51440636185cb21ff213c40bc863102d43f610d90fb8dba1e2441e8866a1f3191c87bc55b0dd543d62b8854308be1bca879c54b07ee1502878c69702420aa2877c5470a7943b6084811302e943ae34e86030c9243a636186f521cf2134872c86f10d9438e35085050d89438635186c4a1bf0a44187830105ed) (ReplayFast.packedGroup 6 0x1a4465c8d30a4b30c84669485190a6214246ac73d017d056e36f815b061a0c4418a8a9315060b8419f415b91ae1b8c6698cb119ce47240c691dd02b6326464a801102f6235492d813f18c1495608b82a88d8b1a7436284a50a92494e42784b70fcf218c3f34cb98552472465c523d862a0c445a45189865a1e7e8c4879ea44f1b7c3709201892619d28ffc6a70ad21bda8e0cd4108be35228d5c08f0416082401280d72349339e0c591c095d7023c082816d02b922c6148831505f115fe09f8c9484db009400881d3055901f68e2826b0d221a3434286df0dc201f41368cdf0e32091c2bf8a6d14ea22cc45891ff0c9a180c8a5867515d6339c65191a9a3920aa2673c155249a46f2651ccb50c463302575c6910df248641534a6f894a440a2bfc26b04da1c6403e8cf903e207d46738c6b0afe1be606291aa8aff09ac36f86e1243219d2139c57f18bd09b6136826700fa1b7c13591a884db099c03e91c504d61a1436f868f01b205f40c68191032a196c9028343244e17fc19084f505621be46998d3b04da29b42b78a6a84db11841368273194632e4263875381fe483237ccaed15d615bc69d42798482090c67a40b780b6346c6898753030e480203ec26b016e497413386f914de48f413c82c100fa31940fb82a519c101f6021807c84f302dc135925d14de099c90a924b238a48141908329065603640ca865b0bee327467a92531a0e016c120827908c2117492a523d84ce485437186850d1e05d46658065058246d419481ef03d2032c0ca85ff002613d405680f913f227bc4fb812d0ade32b290ac19105860ca2537c26b24ba099c0c692588df309ac05b925d04ce1be4537818d06520b046654a6f94da1b8c0ba89db02a632c237cc0b704d649745378a6d0dc6472437c8049196205dc0a989da94df29b413386e30dbe03642368479065216ac1608a6f0ace341a37cca6d016e09ac92e8267239232c40a989db0df2196a8e4c10523b91be6371826b016e49740bb8117116a29b4324830d0dbe152425291c9096e1fb440988770df2158c2b38a6f0b56124c07880b0a39314443048a7681f33254658816318fd02de07c80b704ce09ac932807d80c201dc03e80c90c16196a2b9c0630322472207cd1c50ae6477490280b7249a03e4666914703ea31828fcd2150cb5451e133824300ba067c8fc84510cb6178c8a3922a8ae702dc133924d01f2090c0ea805d238a1a44347801f004e15cc06c81910cb610342f1818d240a04541529269199a29b453a91bd07f248f22b9c0b704ce496207cc0b704ce05f492c40b7a4e202dc07c817d234a0414008808f02b60184371925b02f503e6030817d01f200448e4924a81f3018492582c3236a01da05bd271016e05f4121805d238a49d45928a7503ea49a40aa857318ce317c0cf91a5040a0094008802701f204143be81d3226a316c42585df18e61c3c6378349007e002a93ad27102fa337c8e28ccd24f2492c047927501b6496692c8328a497492c64c527999be47149388ccd0c4605f40ea868d0d0a0b0c8e0832901b649ec0c18cdd18c2161427381f524f149ee0ea868d0d0a317c66081f5229649e630191fea4eb090c0ea805d0d1a1a14311927503ea47fc2f192778c06452c91e527582fa3174639817f081a317c01391a4a4e309ac4695249840a02fc3e8877a99c7338c9248c84a4b30b8419252178dc21b7c23e8674a29b01148a64ad180c203d41f6807e8e2334548a58d128e13017412380bf0e721c443b687350e121e3492c48d3a4ba017466f82470e321a343429217249a31840fa927119ae452c3018cd508c617944698ad124e6333410091bca4e30174123808b08be02fc39a87390e121c443c6876d24e23334939c09104be0824106820f033247e2938c05d048e496692c91c2a4df1024218840f005e026a936c19f0bca078a3c9c793238549ae425876ca4d307c40fa8c6299c708641098ce2a4cf00448d2521780c20174123926500ee031406380ed01ea0c948f78c7f19b20cac8e28085242e084c66652658dc600440208045008647748f78c7f02ee332464a8cb102c608640f889daa4c3064416191b50652033406d825f24c23332931c84b0e4d49868e08cb12382018c37181350022009c0818077081a05d46308cd703ea188c560815313d5497e639914b18e1494e06f80e718ca0184929525d8e32332a92dc0ed00ed49661588321065609ea92bc45f08c64956680914b19fd483602d80bf241a04ba929c0e701c631948e78c82a4a321bc3cf524f81b20ca2218c0932296102464584311aa549360738c60a49705fc65852118ef6484413b524984223202923cd010bca3542909d2130139491642e872ca37b46f413b51038d061b74881883ea4731bdc436c6dd220621b2904cd53247e358a8ebc5cb0d06475c40a43db809602b203cc08b00f201740c8923f1a36060c1ed80bf237e1ce4195871106421db415881e080f3018c06f80eb01ce038c68b8c6700f232121edc191247e346c29b8183011601748e0820f0e1a02fc06f80eb01ce038c68b8c67190a48e41ed92088e1b083c045805d0e6e1ce438687110ea21f343b681e103be0ac40028009236a0ca40ab83fb019a0584207809701663212921c76b248321743bd407980820f6c03c47938f261db291fc475244148f66808c732456)) (q (ReplayFast.packedGroup 6 0x39c0748ccf0cca3362420c0d7019606640cf8840a55f17d469251c78e2619240fa92bd199d01ae389806b0322471c12782430cc634828e3c71300d6064467d8245255d1c4e03581910e263316662825104a633ea662cd09049e3522389c71319bd1cf601981be8e271cf40358191032e32548e38d071a8e3314389876ea437486c6af4713992a3314043817d01b2035c06880cb00b208340148199035210346788d5f03e600cc22f83f9017e178c2f287351aae216c38951d9841e09da389c7230e25471e03581910de2334a8a2c5e525991d161798cd28e7b01ac0c88c9501ae039c0708cb119a6451466743f9a38e077a035c06b1931065e0358193193101ae06b86910d0a0494665874500d60c3416f91d90e7a03840cb83f9228b31fc954877185e633320cbc30d024a32540cb473d861a049464a819702fa0ad4127914523b2021c02c83f925961dc4403873d017e4af494ec45f08c64b121fcc2b523b20c3436f834125a60fe45a4524d8afe07828eccc951961451664a8cb103e607d4667875585e64b02035c06b19a51d1e3118d0e8aff451413d406b8e8e33743a28ccb192a32c42bf806b0eaa090c1248ccf199a0a1c8e24755992a32c4043817d01b2035c065805919a20cd466780e70eaa337c32d85e304f61e44425876d03be48ac9644841841a33323aacccf08ca49cc3848ccc8e8b325418887470e8a32c23a3c19519a51d161888ccb0e8a15fe0fa81f319a215fc667474586223374195806b19a51c4e1d683b500e90f5e43188410d0501ae07f8ccb01ae016437186e106420ac43a28cd70a6e01ac121824904a2333c6668cdf255231fc3328cd90896105c553406b80b203fc3a28cd70a6e1174043812502fa0364068806925961dc4403873d0e261d1c3aa80bf025e055c92680e900d6336c25f84c702c2336466a929d07ae066c1d5834500151d160be80d901ae032c8a5840d19aa00a4263820d025e33343a2824923b2470a3b7c2f31a350fe615a824f024a01a466d80ff010e05f402c83f919aa4b6c66c859b0af612fc0978745106e1dbc96581f50ce2333a96dc17d00b203a41df8455017e483439a84bf10b615ec3ee92d78b0e121a1fcc08702fa01648a584d319ae15ec1fc83f70b0e166c66c80e9017e1cd439c885b10961f743b6848300e64b2a969c31516814b3e06c80d70c12196a940c4bf0b0e15ea8ddc5e30cb546a668e929f19e532568d48ccb25464b4c66491bb192933260448ccc992b4a8c666818d19ce05f40658059259e4a046688cd325ae3254125802f020a02fc0ae873502c2216c3958099042a0a9466452cf80d2493407092cf199d4b6612582411a414b5e63f8aeb19294b3e0a7815b01d2336463f91d5259e335a96ac2a5067d4b4e0c78cdc8bff17fc32d51bb88ca4ae48dd52d184a63472967c6230cca337a966c3bb07314afe2f181eaa573036406b92b78bee196a8d4c069257e46a49268ccea3534afc8d481f5199d46a695c818f19ce05f406c80cb00b24adc1279281192a3374575810518fe0574042816125961dc440391a8a597035c06591c303ba4b269168ccca58f11948dd52c599ae452c66a52bfa57e4ada961c6f11a394b06666929f19914afe0c78cdd0de24af63318cdea5734ae46738c98a57702fc39a885b0f1a09ea95cc18d056a334a95bc18d19a51f4600580bf0fa21c2a8f5c10305511dfe403877e99cb3394685809123d515fe2bf8cc8a4cb0b0c932457f99a6096490a82a50afd4ac69588cc6a53f06a494f52b590b61f7424352b380c6064c26b8136a5630bcc68e47bb90961eea957c66319ed4ab60818572a5571eac3e352a9811a089c104523ba47602fa953cd0b254b0bcc69052a381224a1a950d28b06654a7e048822504154a0609f8c9899b74a0466d529d81c2333c66483db18fd4a6e931872ea36301948d85299831a4a5e12c8324a52b46dc0fc877910a94a4e183826f06654a461808311065949be12a820ca3531cf439880bf08ae1174230926f19ad056e469815b05c246a2947c8710f43218c3d051fda34a0414673857ea35332c467388d30d221a148d482d88aff15fc64c415b9962339c46986910d0a056c16c82db02bf0634131832482b732c4469815b19ce4a3c673808f0d221a143708ccf193204fc64a91c915d6041416f815f04ae03148fe828d054a08ea947c1f71932332409f82a519291cce3f187ab0e654a36077822d05190f6e04680ef045a0f6a945c8510f614a260dd82aca50f06bc12e820ca50b095c0f452838d86247e36e884f10c621823bcc83d0ef1234e48f831511a52df602282ac923f24845be88d3123e48f418686e30dbe0d046588c9519ce326409f8c6101e601dc93ec011008205ec0ae4b7d91a648f41868cb1020a46940c78cdd062a2dd4378856719be49f45be52819932050c630491f862a247a93fc0c501a2481a93ec6e30dbe0d0433285aaa4f717d427a5279874613d28cec4a50a2215248ce471d8e3a1fb28d8c257236149d68ad858ea4cb0cd419048d391a6247c66991b51962339c8e491dd002201dc64c857f18c1496634882aca36f1a7436148d3a4b232e46699265054a46dc4698cb0a4cb1a4493282aca4d321c43fcc8630ff1234e6738335031a47748da83290022099c03b8c99025615fc4698c68a4cb32c48e48cd29973) (q (ReplayFast.packedGroup 6 0x60c0438059017e1ce442587c1228a09649728d230bca49728a2cc7d19be01649788cfb228a34f267cc09301b610341aa8345047e452c9638183010e016467c80bf246f038407486f1257133e6378873910961f0496380591ab2353c1dd856f072d32de96d806b196e039c0748c8719c7325466c4cb789e631f46718cdf049a4b6c8a592c70306021c02c80bf0e6a1ce442d884b0fba48dc972876d0f8201ac6498cb719f14b9666f8d3f19fe4c4c692523798fa4b1c043818309e6338c66f824d00b202fc39c884b0eda1f0439a885b0fba4b6c8a5806b192a48dc970d14b00d6324c961cd3f064a0cd4699523799f2354a64ac093192933e6126806b00b2340c6a1819f0bca0ca415881e299c70bcc2794cb788ce498a64ac46701ee32542064c9380b20efc049856f0ace0e5c2418345081e102a279d2e118fa13cc66f92db01264b1c0c18087196e324c06d823f04be095420692f119f634841aa85e501ce07d49828d3c992732dc63e8cdf25b601ac98b8c93198a091c128832519ee0cd467c4c9381260834014840b081e103423381a90412083c8a592c70306021c02c86df0dc202fc39a885b0e5633cc64992a90ce932de27992db229631f49638183010e016468e8cf51a1e094465b9317246e32f265bcc7d1a3a33d412884f31a1e4b9496d809301b60964204840d081e0d141aa8cb7261132f63a1806b06520ac405b8c9f242a3432279d2db012631f49638183010e016437084f301b608fc204840d081e00a400a834506aa4b0c951825725ca34446858cb7006a0eec0738cbd017e025439a823910b61cac3dc809d06ea338c2e281d2a5874b6c27980db047e4b0c12a931b263b039c0748c87990e4754694531b98fa4b6c8a58093081a0d549638183010e016405f873510b61c8c378931980b234246ac8d2f1a9e07d401a83bb00e94b0e63e92c289e74b6c63e931709e64a8c9615317812601ac06f80e701c203a465e820d003603742338d292552323a279cc7d061a331496d92c70306021c02c80bf0e6a216c39586f109e533ce017809c9927323c6418c8b19020efc2f281f3246513ce049808700d63474104820d041e00a40d4840b19e6103c2798033013a324a98ac4bf02754c4e0fa87089a6b01648e181f51a6a0cd46934cc3812611cc661531183ea4c2a986c45300b20d34986530f80b24c361df8398a61715fc8e14cf1866a34ea389c059250e083468381a9049e1c4c6784d2380b2118491b8d22990f039c0708c869a4701643e0876d07320eec67e8d23033e07d40ef53098a6e060c0438059197a342c3888cf51a220384017846103ea0eec0adc15b017d4c1e42d87dd09094c161dd9232a60307d41fc52638126330e206801d198533be048820d003633ba661c09319861022677c6e10122082410680dd0352498a63ecc7d19b9325600e80dc98fb198463e80870dc61b8496d809308e61024206840f068a0d54227809519de08fc1338841192a4bc2677c6e125b6024c23984090dc610341aa844f068a005400e8029081e479c8a58c7d00d6196c06e80a301de0284302860b03a63334982930119de350c9818d28a60b4bc46758d252607084403e52db8a6e335a63ec53705e631f400d8017003a034c06a820d25b54c060a983bf196e080c51851d3a3a602fa661c49501b931f629b8155010e01ac37082f318fa4b94048928704c2082410681990352479c6a88cc308d20374332926381e208f28f3c09104c2083401484730819330e02c8d511ab63404676847701d2115c12781f30cb6178c1fc4c7d85e6198429b806b0dc61b8466b809308e61024206840f00520d141aa844f012a31f465b8cbd04c2083265bc087192b03a41df91e698fb08fc12280dd041a03bc6854713817e07cc019815b8e72498c03a406b992a01ac07380e101d21c4c65b8c7d19864754332815aa5f317fc69286651aa54b8e6b584c7195d4ae664991d51ac921066a38d43191214dc4204cbd9a36321468b853723aa3452035c06b192a036406b8cbd0e2632fc8a585ff02b51c4e97192f90e251d168fd8d0c8e271c4c03592b9254648143a292eda5da343a39fc73f017d4bfe3788d5ea5fb35643788d56a5f732bc22f8ca89a934bec125824d1a7e17fc6a452fba546343c68985ff25a14be60ca8744a5ef344c1798d3ea5eb4a7466f52f38e22117c68e52dda5a24b72978cd3f1a8e452c29b8d40a5cb1c4429b8d1aa5bb343c1268d48a57f103495f83551a7932f665e92b900d648168fd8cd0997b334c96e8713192a01ac951920502fa016496880bf25ca32f2977d2b1258b0bcc96252eda58a347265ed2dd0e2601ac64a80d901ae0344065815b081a4afc1aa8cbca5d716ac29652e9881e1022973d2a30ee14b9617992e380d64b869518ccc9947131c654415b80d64a8c64a815b1946331a96fc62308014b4612592d0a57f1ce442587c1068a00a402c83bb257e0e6296ec71308c6337a96dc40d1a294b368fd8d3aa5971bc469652b980d64ae4965523380b248ca965cc9500d61c6495192c999a61dc465852c58de2346a960d14b1abd4af6263920c8ed31da46ac845b1ac1471e39a80be908347546a04713a57201aa0cbd2d9048a343a035cccb032e337464a8cb1238e01ac06c80d70e26196c2f1817d00b2021c42092bd07f2117423092c4a57b) (ReplayFast.packedGroup 6 0x11ac36f86e10cea01ac06d81e1049611ac04d8d43064a0cd469b409b849611c466b8451010e092c23c8cdf0136093402c8155017e1ce442587c10e6a216c3ee83bf069a0fd204dc24b08f211ac36f86e1013619d20a8c24704a233da04dc1e101364a8c3a28d0e81370784125845101b6021c035815502a61cb404d815118fa343c19283351a190546125847919be11c42288c8502a2320a396c24b08f2337c23884511a2a34040a8c25102a1026e017834d082e026c397872d109621743e087df04ed07860f080e701c2333c17991a2a41311ac23a8d52a3b3019412b80dca347333463e8c7e991f323c63e8d169ad3116496691b89abb024c2068355003a10243708257192a037407791208bff09942ff4caf80d634642c28d59195e134c0a18d689a9f48246554d4b80b2178c1fc81f5255d32be6ac923f195d21060c080871081346623a84791ab133f61e083bf1aba166c6ad482d905a218c661c8710de5078617981e0990f0f046b4443188d611e46b2427780b20efc1cb9281090507860c0824b010e07841f98093229611c4204840d081e00a41aa8c87199a4a1c8f3820d041609541078cc3237233fc6928d4b08b207d401a8431242609da661d14b08c611546a792b9263200d494d809c990f01ac2388585097e024c2068355068a0074014914b061a0164643928723ce08346628255017e1cd439c885b10961c8c3e0931919864c2467f4cc380b20e5c1cf83bb0bca33f2643c06b08e216042c38093081a0d541a28409081e0fcc02c87111a22321c1dd87bd0f82216c42587dd0e72120c05f8d17047e330c96841e1a5ca078422f8cd683c34b9412981810496021c0358059017e1cd439c885b10961f743e081e1254634546828d13247e11d464f858509a6050c68c4d05a5460d346828c8780d601642c28581097e0e5c1e083bf190d34161a692a300b211ac68b83bf07eb0e5c25f92d70af5078697282530302092c970815103c2092c0c0808707ea32de0358cff247e11d464e858509a6050c68243f58122094c02c80bf0e6a216c3c6806b07ea034c06d8585261248fc2698d2b03ea32dc8ec820a996f1ce4425876d0e6a216c3918059005206640d481df03ba178c15a91a319360ed465b4d2b9a56050c650530981221ce4425876d0e6a216c3c6825300d6016469281f504ee083c10580250332077415882b5026a329a13bc25304ed0fd6048806b0dc61b7c104820d041e06640d483f508ea16142c08cef0e7b134c2d743f58e6a216c3b08d2519d607d439e41e18122094c043818100b202fc39c884b0eda1f04035838d07ea34049238d2703ea077c0f0819900120ac415a820d073e32a4069931487eb021c02c80bf0e72212c3e0806b069a0fd467b930101b616142c084bf072e0f041df93059a0a166c681530181221cd442d87610412083410781990352338401981f7037d0fd61a6809100b202fc39c884b0f8201ac2f2930d073e12fc2c280db08d60834694819926010546048808700b202fc125806b04aa4a7c63e8209041a083c00d819902a232041fa8d5099031b8c36f84750b0a160406e84d301ee16ba1fac73710ba1c2c39a885b0e56021c02c8ceb191600cc1fa4151810e016405f873710ba1c2c39a885b0e56320401992f11a02320c1a68150a5e301642f281f307f1320639b885d0e161cd442d872b010e01646768c81069a00bc0a8c15101314b8612980870302016405f873910961f040358d1519ea4bc4689923f08ea4b8464f52f180d601641a685e5073e4c3425f8d1725d311ac2c252e58496324c66f52e18b0a03fc15a92db897e48328d4c73910961db468e8091250e34241868cc500d601648d4825503e6066c10681dd0036009415882b5026a32ba649c47919264b3613292b6992701ac23c85850cc645146499237247e134c67892a99a32050c64f5237a46e354422986611aa548de22d84550cc2356a8a2c245049e33da649c06b0cc611e40c0808700b202fc39c884b0f821db464991451a26338c13091baa28b11e42c284bf0302021c91f8cf119ea210464f4cf184c217d432d4ce380b233fc6898d250122098410681f50332077a649c06b08f2161425f858100b2335c1a6839f072e178c1e083bf0cb60984643cd170b363462420c0ff056a4832279cd6b10820934231808700b2067c27985e5190e0fe2242c40f0909321e0fa8d2c98fb095495448419a0e4b3438c424b84963372279c06b04b233c419243f599e602641fa815182a2002a125cc7d00d64b6c2798c870496324c07080e91082098c6718718992713cc63e92db190e092c66f824d01264b1c0c1808700b202fc39a873910b6212c39587dd0f8248dc38c8d2125e2324c6a191451081348e1098d22a46f31f49638087030613cc96d8c870496337c1268059017e1ce442587c10e6a216c3ee806b04ae32549708cf99a8647ec69b424b8306021c1258257263a092c12b92e4849748dc1258cf925cb1bc4963824b00b202fc39c884b0f821cd442d87dd0e56452c6ac8d2f1926024c95c8d65228b084c2338d23a5d233ca67cc6f100d632549638059017e1ce442587c10e6a216c3ee914b1ab2324c6b24cb7806601d2643d2db18fa32dc67c8d2301ce0384074884104b2321a691cc7d25b613cc65b8cf919be024c06d840d06aa0d1411f914b258e)))) (q (q (ReplayFast.packedGroup 6 0x1f3404d80870eaa476464e8cdea3b3452c648c73710ba1f3404d8087192246a26afc2551abd468e02c80bf0e6a216c391807500020fe26afc0910412353614480dc8e13078404d808700b2033c06d84510e12351c69f8183229611dc6a08cc519be02fc39a873710b6217439587510ef61f3467c8003000e00241a7835102ae0c146a68d0f05ea188c10283ff0dda18ec20991029a9b31f41048c89041e105c04e4cf9a5be0fec687841718fa322264dd14b1a82026c04380590dc61b841a28003000e0d2403a81571a7a07cc0b08ce907aa177c02983db08960e12384c45103c2026c04380590302326c66280bf0e6e21743e692fd2296336c3848c91193b4b7c97f4c918de2357c68d83fb18fa105c648470983c2016404d8c9b08a2021c0c08cc5017e336c97e806b19d632741e483b50e72212c3b680d5068a00241798709097e0ebc656c5e3062a078a384c45101b6035406788410de232b468d8d67041a136c3844ceb9a0e1bc46844c9da2961cdc42e87cd0eaa327466dc2f3235132760c0845101b6033c04d80870de21c4c6af92df1a351d5639a885b0e460164001807503e61d5264dc18108a2036c067808708e611dc6a88cff049e02fc39a873710b6217439587cd0fbe0fec00182f31907344c63e82091916083c04e47df882e322c63e82f31a25121602c800305e601d468981f3253e33aa0f0c08700b211541df81e10cc633142428d47030602fc39a873910b6212c3ee87c1090e15a43a9448583c2198c6628455010e01640c08485017d1f1e96f841719ea31f4641448588aa0efc331873910961f0439a885b0fba337c3e38093090a10223e3c45502aa468c9874753871a0e5c1ce8345069a4ad49238d6083c30efc22a808700b207846a38cfb0306198c66f8cc50bca02fc39a873910b6212c3ee87c1090e15a41ce41e1877e115404380590302198c66280bf0ea612fc3e380d500d607823e3c0870302036c067814f25de4b8c389929f041a131c64d819925e232723a9c73910961f041df845500b20e7417991a323511c260128136881b016439c884b0f8205541cb424b81aa078609b80db019e0094106877082ab0d3466b409b80d6092c0f0809b01be039c07080e919a6333c63f8259064a023466c833508d64a0204dc09b0e1205542068263256e1c620aac7090ea60554125806b013616042c2806904ae103419482d10f8e166c66d47c78dc61b7c39e8d528e131d4c0aa824b00d6026c2c085850ac601a43e3840d0fbe1c242cd8cf919fb48fc66d4cf98d0a1a3c67f8d2509e249846994709810e01ac6818d291aa6353c0fa914b02fe356c22f870924e6345a3efc40d02aa092c035809b0b0a1a443428259064a0ca419a82db09ce33523e3c75302aa026c66f8663081a1e546818d2904861cb23cac66119bd1d4e04d8795259a1d4c38c840c8ea7078404d824b00d616142c081550f2a4b3466f8459254611f425f80870dc61b7c12b840d06520ac4168924b0b5e134c6898ca7049a1d4a3cac47d049601ac04d86df0dc21e5420686750b02161437186910d0a1b7c12c8325065216bc19a84d705b51e560aa809b0cc61e5411f865b0bea4abc1218cfe8f2b026c3318155081a1cb6035805904ce0c94194865b06560ac42f185f5255e33fc0fa924c881b0554125806b013616140f0839b9a7e48fc2698ca5028635120aac09b03c21cb40aa92cd0e32334a0aac7df0e5a026c125808700b2055466f84632426054495c41558fbe1cb4125806b013616040f087c702aa116c1cd83c1077633f48ec8093081a099c1aa92631a990e6e04d872d0fbe092c0358585097e078467c87c700d6016432d85e30cc2350c6818d29242e0c940fa839b06561e523e3c6611a06090c69441558fbe1cb4125806b0136161425f858103c201640aa83c123b2099c192865b0656178c33092171a0634a41cf81f50f2b1f1c13d87ab0f29485e1a2834d256a356a8eccd430b3635120aac72d049601ac04d8585097e021c02c8155017e1cd439c885b10961c8c3e08397068a000c1a692b500ea349c0fa8d0099f3099c66947df8e5a092c035809b0b02161c2c284bf03c2485c3a2c3bf08aa01643a2826707ea0e5c1a2834d256a3502396c38d049601ac04d85810b0a078404380590d0a1a3c3ef8d5d04ae1cb467c8cdf0ed24b0c126924b017e47646a0929b1ab5476631191d8a497053c9258cd325a30b4419451d9869a095c03284bf00d6016439b873910ba212c3e687c107fa0e5c1cf840f076a0eec2f181eb0026008401491d901ee0e0c6a652c3a54616042c286850d1e345c687929b8b360ca416884f099f3199467c472d8fbe01ac125809b0b02357466b80590136092c0358585097e16042c383bf08aa1cb23a2c4550cb6178c3a247df8136198c66f8463010e01ac3ef929b00b2092c90992b98f82212c39c8155017d484e231838d00d6161425f858100b2484c1a2834d256a491c67e839ca56b024c206529b847e09341288cc5064a33d46818335012203dc940d1e101b9484e231806b0b0a12fc2c08059072e0e7c1e085e526091f7e3318cdf0fbe468e2f28cca8fbf016404d824b00d6161425f85810b0e198c66f83bf08c61d161fa839c8e5b0d341cb83f5a56a1ef204dc24b0dbe1b8423584790cea01ac06d81e1049611d4961824b08f2) (q (ReplayFast.packedGroup 6 0xd441a781e104ae4a8c032826b013601ac209870925f2337c6668cd901ee325406e89a50c46335a384ccd908d23352327cd4308d234fa218c46d08ee354a209c34f03c2095c951809b010e01ac1c68431061a0ca48fd82b105a21f1c3848cdf190203fc32784130b0a4b0c25f824d24191f1e21881e100d6095c19482d105620d3c951809b010e01643e38cdf1902193c209846b08e2345c6ad824d0fbd1cf639e80be8c9f0e34342868f0ac613d43274c8188620784035825706520b441a792a30136021c02c8cab193e32541268ca90fbf02fc376873d8e7a1cda327c08701fe131c611864f24191f1e1c680870d0a1a3c23c846d16ea13d468b8cab01fe131c6118203241910c61a781e104ae4a8c04d808700d60164218866325ba02fc39b885d0f9a3204641808700b20784951866325ba1f1a218c34f03c24a8c04380590fbe2dd496e80bf0862350c2358d4688631cdc42e87cd069e0784951809b010e321c3b7846b08e210c43768d5a96eb11e42368d628fbf0d3c0f082572546026c043806b00b22dd496e80bf0e6e21743e687df1903343c6a18cdf192a1bb46a04b7588da350c1798d16869f078412b806b069e0d460c0924a869f0d3c90281e0869f0d440f0825700ca026c0358c9b069e4b345ba8cdf1a8e34fc8a58c8104ee35025bad2a300d61dbc2c282f31a26139c26992a8869f021c02c835103c2095c64d8d49017e1cdc42e87cd2546026c3318b751a1e337c69f914b069e350264dc35103c24a8c04d808700d6016464d866325ba02fc39b885d0f9a320c6878cdf1a8e1bb42c08d5d1a81320e0f092a300d61dbc2c08d5d05e6320a64dc35103c2095c95180650136021c02c866325ba02fc39b885d0f9a2dd46878cdf0dda350404992be96eb1bc466f435183c248141a8475588ee34ca376c34d25bd13ce1cb8007069a04bc654441389e6346a1a8c75506a206043a984751a7d0d463aa81e12546198c96e809b010e016405f873710ba1f345ba8d0f1a7e337c8a584751a82351c1a7c62319f20ffc1a7835105ea0bbc3768413082a440a5bac1e12546198c96e808700b202fc3aa8cdb0de20bcc68d84751a251d5633181e10136021c0358059077e2dd40c0817f0ea6337c65284711a820d3467c87cf10961f043aa4b7583c24a8c33192dd0136021c02c80bf16ea1cdc42e87cd1936351c66f84711a820d3467c4c9b83c24a8c33192dd010e016405f8b7505e6321e9518d1b08e2320e39c884b0f821cd442d87dd2546341468a4b75877e198c0f0809b010e01ac02c80bf0e72212c3e087df19be2dd43aac7551a612dd62b1838d0d0a1a3c27a8ca5098e308c325839c8fbf021c02c87c7817e0bcc37891a88eab095c03282c7250a07bc01285e3027a12fc1ce47538302060c6a347478ad210320aac73910961f040aa930e8e13199469b448580d612120f0c06b03c2121612c8325066a33421fac18319b909de0488747134907860f082770ce2350a13bc1e1013601ac348868504ee0fd4331848519aa452c91f82df25f632bc92b82b50c9a2dd2242c06b029e0e3423187691aca325412a92b087eb198c9638d6b08c6117c96092fc84ef06040f0808700b209dc1fa8663198a02fc39c884b0f8212149098cb704ee07841fa8181010e01640358663198a02fc39c884b0f82121490985810b0a12fc2b180691082353c2cd8cfd19a912160358585097e160402c8d65195e166c643875287eb026c3468685019e036c235847508f211c421892091a06356c30185e51882188c18892e117660e6e143820884ef198c67581e10736198c66283f504ee0bcc033806b0de2358c68d80f70ea90fd604d806b0d1a1a1430192fd19be17944ce82f30de2357c68d439b83c2198c662839b25fa11a46b186f11ac90e6e6758181010e016405f873910961db406d80cf04ee179417983150de2346c91681e284ef0604043805919b602fa0f0c48504ee33ec0f0806b0f8e16142c08663097e161c1cd83bf07ea1c223e3c09b010e11d423c84711a7e337c6a085e5069a4c3467c87bf0e7b21743e6427784ee121622a845908a6198c8dc427783c211f403586e30dbe09dc2c285810cc6331439e84848eab024412a80dc890b01ac2c284bf0cc6021c0c08059017e1ce442587c10e121cdc42e87cd0e6a216c3ee87230b02161c67f8d591082329c26b8d550792120c20784851aa210260498408890b026c0438485082e4b7c6458c7d1a251c2602c83bf0ea509de0c081e10136021c02c847508f211c466280bf0e6a1cdc39c885b10ba212c3ee87cd0f821c2467f8d011a120d343e382768e13021c0c08059017e1cdc42e87cd0e6a216c395847108ea036c067809b0e120efc68c8d510fbe0ffc1fd86230006320a384c0870302016405f873710ba1f3439a885b0e4611e423a847101361c246a887df090a0fea384c2f3010e060402c80bf0e72212c3e091a925c2179494f9233261a07cc67641e188fa026c043805903c21c2464887551a8e33ec69f818300ce452c6a08663198a337c05f87350e6e216c42e87230ea21f3467c83450012326c1da83ad0bc601cc1fc4c9188ae114c90d47558e1207843318cc525fa33ac8a580870302016405f8755193a0bcc6484c9d876a019c043818100b202fc39c884b0eda0d140048cad07591d568a5873710ba) (ReplayFast.packedGroup 6 0x55466280bf0e6e1ce442e884b0f9a1db4200827905e6350c69f8cfb19be452c0fa8d4124564b7c2f1834907a234f213cc401016e094c043805902aa331405f873b106e201439b885d0f9a1cd442d87230172078404d806b04f2350c69f864f19f6343c033914b19de07d46a080c704f60f4469e8035069201d41fd83b5078e103c1d88d45093e12fc26985870aea351a13dc0910bc6103213cc40102aa09ec6848cb704f11006129808700b2055466280bf0e72212c3b680b908020bcc67d8cdf03ea1794915440182aa331412980b9010e01642008cfb1a1e337c0fa80910bca10361fc81990416083c8de4401816e0554129808700b2331405f873910961f0405c827b1a1233d41a8921304f10d4606d930084f70554129808700b2331405f873510b61e3405c81f504f5094e0c08cd282ab0554330824b816e0bcc6a141558cc202e405b8d031a2e350c127809104c208240c0820f049502e605b81e1013601ac69480b906a234bc0aa8d25243a11a41018d0b0c462b041ec807317cd080e12f8cee82ab1c6467b8d2f0d1a1a14370838d0bca180c6208abf03e605540ff86230402349c59191d504710556685825f19c902e605b81e11a520d4405c8d2508d234841018d2e817307846908181010e01641a88d2f04a602fc39c884b0f8202dc05c92a302aa342a05ccd2f1a5202e4235921286a3078405b86611a5102de0f080b708a202f422a845908a632448dc8d690e5a0d448a58d4105e6324a1a8c45908aa114c8dc8d3f1aa2479c3b840b788fa078436f86e1016e19d21a7c1f524b909e63788d068497021c02c81f5062246fa101d2cb00d6161427384d31a5502de05b806b0406099c194824b259a0b043aa424b83c2092c1a7872d04f2090c6788cfe869f01ac13383290562021c02c847908ee33fc6ab81f50486060c93980bf0f26344a125cd2508ee33c42ff872d0cca342a101c0b704064a8c966847725ed080e05b824b00d60d3c101818102fe1d4c69f92211949080e05b824b069e078404d808700b2080c69f8cfb229633c40fa82431a82343c05f819f0e6e352c42e865b0f9a033406391bd041e084c1088c8919d2012c058840f04020ffa101c2f303c2021c02c80b70496091405f873910961db41a783511a26080c03385f5076a0f141d683531a210d461308cf10cb6178c671434f810e016423c84770ea633fc69f824f03ea02fc39a885b0f1a09ee188827a84970784692847719e24a9a05bc47d03c21b7c37080b70ce902e669092cb1a5d02de05b83bf0136192405c830d04ce196c305860921d22fa205cc0b7259a01ac05c81810ea616142c084bf0b0e1d1205cc0b7077e0784043806b00b202e496c80bf0e6a1ce442d884b0e461f043b6815505e633ec0fa91a3238601d42f182b10006196c1cb80d3097e04b409d8ca482ab078495240b983c202e40aa9145048633ea0aac0b9016e0efc0438059017e080c8f3826123760552101c08700b202fc39c884b0eda1cd442d878d0e4633d468781f500ea00040ee830f04f502e60f08d211a16479c649840d1a5902de23e81e10dbe1b8433a80b901b601ac23c80b70ea64b4490540b788e611e405c92a301b60efc1c681e1013601ac02c86850d1e092c192832906560ac416082d109ea02dc1a88241069e080c6114351877e07840438059017e1ce442587c10e8613cc1a78d3b0802328a1a7cd2d098e328205bc38d1a36345464f834d016e131c3a492ab072d092e2398479077e0784043805904964b6405f873510b61f74243834f05e6351a1a7c3bf0e8d092e239847901724a8c1df81e1010e01646878d1b1a1609141a740b988fa078436f86e1017219d20a8c15119bd02e606d81e100d6016423c824b0172060c3a98d071a5a0c9419481f506560ac413e930b1a3509f606d80cf041a08240cc820f23e9092e23c80db03c2021c035805904960ca4158827d1a0e34b40fa8243017e1e4c209427d83c209f40ff835104f219961248cf686a309f403580db04960ca41588325065611cc1df81e1010e016405f873910961f043b68351080234d46804401810e016405f873910961f0439b885d0f9a026c1a6930d0802178c10091f886a3036c02c8d27069a0e5c68f84c7242a328213ec0db00d6092c192832b08e6033c1df81e1010e01641a8820d041200940d4820f082619941218ce1006607dc03a872710961e4413e466581b603540f0806b00b233dc6938ce5069a00cc0f980750e46216c3de8397097e131c09b8ca08827036c067806b064a0cac1a88209041e11cc02c80bf0e72212c3e0876d082647e48df85e303ea4c34680441380d6036c19482b1019e33dc67281f324450d4602c8d0b19ea090c0fa92ba849711e406d80cf077e021c1258d470e261dba125c47301b6033c1df81e1010e01641a8824b041a06a42068cfb1a4233a412181f50066056a206c3bf03c2021c02c9145069d0d4623983bf03c2021c02c92d9069f02fc39a885b0fba1d1c243424b88e60784043806b00b2342c6878245017e103425f84c70496327a0f0c09b00d609ac0f0806504ae0d3c22883510cca4be49638cdf08be104c07b80dd0c9a2692332c35108a2095c1c6845b08c2104c64a86650ed1104e6b18d5b1aba16021a8c45108aa11642298c91237216042ff8d5d1aa10d3e0f0825700d6))) (q (ReplayFast.packedGroup 6 0x82e048820a875b019c1d6413580c604d209dc063027504f6031813c80ff018403f40af811a02ba056c08d015902ce04680b28273018c09c413780c604da03dc06100f50566047815882bb023c0ae43af80ce0eba1d8c06707610eae03383aa80ef0fcc03b4747800e497a3a2c35b226d1d0e022911a8e7703d490c4739800e31ea39bc00718f11cd60038c768e5b001c63a4727800e31ca38bc00718e11c4e0038c6e8e23001c634470d800e319a384c00718c91bbe0038c628ddb001c62e4665800e316a327c00718b118860038c5e8c33001c63640bf88c202fc1fc87350e6e216c42e87230e1601d41c7800a8bff018c8ed4533907a1e22279c70521ed1216323823688db394c0b18ec088631c1487c44139f863d4c1798fa68767019c1d9440d8dce0cf2200d029056a3caa1fac569162d01de1ef80b700ee47840798691240e0aa21efc3ff00ef02dc12c8335064a032c06880c500ee02dc12c8335064a031406880bd239e02dc12c8335064a03141ef828c80ef49bc009807701790f7e3708203047502de05b80bd08020fd403086e300ee496c06283de8803041493f91a487ff001c63543f58086023c371927c87bf05ec8f240b7816e32c21cdc04305590d460d380b984ca019405c434f834e074a05bccd325ce32c405b8cd285e3098432d427780c2011403d424b800e092a05bccd706a21b7c05b8341069e1a44342839b03260b7c66f82770a6614e4178923c86a3335c05b834f0ee2333c1cd827d06a10bc6310861905e10d468a28181010e0d4406d8585097e332c66f929d18fe017407180bf10821ce464c884b247e1f049148cd487370d3c66f86f119b90d4604886e123da08221a7c0b70ee21b840488261041208340d4823d0036004c92d80bc84fb02f40cbc04100c2496a05bccb1032e02dc0038c6d018a0344348807724fe2df2101c045229d0786020914e816f02dc0cb80d701961dc410683df017902de66986710d0a065c331868d0c06035c0658691016e34046b0924703c20b7c65482b505e60c4468a839b168d07860c992fe816f198c342869103c20b7c1018c7d016e332c15a82f3193d02de17980b684071a14346860319be332c37086e308960c541a7827c83c3065c33180d70196064c13c82f304064bb20cbc197000e0d4462f4197832e001c1a88c6c832f021c33192c901220954106801b0412083c63e929f030207841fa8351032d0f7e079801b00260f7c03d4197800e065c63943f581ee11a406e4351a592024412a8203840608320cbc00718f6117c632805d032d09f613e8b72869f17946a98c8b082e192c5b2427d970a0fdc5b141e1a592024412a820d00364a7c63e8209041e198c043818104fa03cc0f042f185e20bb4377910284fb1da4917800718e6065c13c827b81ee11ac06e420381e6080a13cc00718f6092e3788c788407006c0f0c01300ed065e0038c6518ea318c62c824f0072105c0728155a476027205bcd1d0d1a1a146898603016e2dcc5c282f105da14e429986ef0c42186488141518ce216ba05ec00718c10206023808080d7125c2d74007800e01ac8fe40bb87ee2a6a05cc5f703d5001e0038cb0816f34742f28cf4813747a43914079817e4c1c39a406980b2022c38b930c800f001c0738ccf090a001c0738ccf000e039c07080e90ce234a46a182f3191d001e04d806b03c2001c22880bd017201e466f871902a2065c231925704064bcc0fa806880f319840f080b7000e02e403c84510176026c0438d29259a340c0fa914704022b0203cc64908a201ac03c879502a902e605c82f3000e092c8e08cdf2296118c66a424b8cc2092c05c427786224b4a05cc00701724bd20cbc007016e3594231845f19aa452c6ad4151a43e34ba05cc007199a11448f38cf1246d01e66948d0b04c233ba003c1e1013602e4003819719be1c640a88079069e01a602c80690d1a1a14560864b0402188c93b8abe80f3078400381970e32054466f80b9016e026c043814f00d60164346868502aa09dc1018cf503ea2b043258abf0c060e343888079240602fc38691bc84ef02dc05c800702aa07840cb871902a2021c02c846b04ee0fd405f427780d6001c06d832905620c9419580b701720554234846b03c2065c38c81510e72212c65e835100b207d413e41559a2e097c0aa4197800e02e405b806b04ce0ca40cb824104ee198415880871a060b449668cab08622dd407f817f257909de05c8197048201ac003826706520ac4192832b00b24c420cbc00704ce02e405b866102ab01ac19482b1064a0cac02c8d1701224a1c8e2820d1a06083c0cc81f5048647d2003c0b9016e078404d808700b2094c0aa92a3032e02fc39b885d0ea21dec3e6827904f610041798d4319be34fc8a58d4104ee188c96f83ff000e00242078157040a05841078213191203c4059440184f609e405b8253010e016405c81e102aa4a8c0cb80bf0e6e21743e6873510b61cac04d84011a86337c3768d41012647542338d2319111006179827b82aa4a8c686827b02aa4a8c687827904a602e40f08197013601ac36f840106220d049694401a546021c15882c725da327c2c280ff25b509ee0aa92a3016e345c68782791a3a11ac9624279816e0554132827b05e609e46a1427b84ca4a8c68b827988da4ada0aac0b704a602e404d808700b2) (q (ReplayFast.packedGroup 6 0x33ca683c35b0759341632086ea9a071fb4417438b99fa12f21c0c381002a0e2a680c6fb0dd533b607880b0933f013421a8355070525964b280870116267c6764cff8d2a178267ec7dd0f1126f637e86ea933f267c67789d1137a152425287fb0fd2143c25a49bd86de183c4de4cfb8ace151c2c74cf9909e46da64dc631193533de3f388170b9219f425a4cf58c7a1baa679c31105f533be8db884f0ff233ba678c1cd055933be043808b19db321c4cf4ceb8d7613d2674c6bb05b1339638285a480d71c040354ce38ede1f643154ce1852a0aaa3c1c7bd0f05337e42786c699bb13dc2d24cdb8e021baa66cc7e90f45335e382833e99ab1d743c44c938f7a1f5229fc5670a7d203e649880e99a71fa425b4ccf84be0c92666c84f0d81332e38186ea997b203440787e7196f214425b86790d8132be2de85bb005532562a98c94995b1ef43b84cab88fa1632654c509096e329e08b817a994b0a046a64c878a92321a651d28b065d328631786ea993f49443ab4c9d923e1b0264dc08b0112323a64cc851105d325604380850612059a649c8510d813246235849d01b9323e2da862a99171c143754c8985220c5417f4c87894a1502641c55f22c603740468176990301340574c7f88124ad41aa912098fb31fc0bf8c7c98ff31fc78081871ef531fe0c2818103123c0a63ec18303023cca3dfd2450f7d20261cc809b813601d23a0c05b098e20248a1812e8e571d043954c7b8aba05ea63ccc7720f60f1c8394c7787760f0483b4c759d36179474b4c718316042c0ac486f8c8e11322d6c05303a600a41c445a78b5a1b9c2d3481b82220562236c0f3008e4462118c18b02690786072803b0846027201bc0371f4d037e043805d049e06048e94037806e206c06f81e101d203847ef8e531f72001c2368049046221ba236cc711ea5078640d846d03c131ce2d186ea88db36d406f846c83c3206c0f0803698cf0fac03f41e19b6a0784633481b90363d4a5bac1950b05206e01b8f9b0ce209240cf805d103631d4062817d032a09640448c731f72235419a8b7498eb206c12c8fb9066a0c92638cc7124ca206a639cfdf08ae3f8a638cf11027e3b025bac77f16e931be2af80b098db0d7c1ae869898d7156c222440188024212634c469075911b61f6807e846308c42364c679ca603947ef4c65900a1fec29d4c6386721baa630c295054d317e381833e98bb0f541d64c5b80c6064406e44878e521e442434193832604d262cc66f0dd5308e8c0832c90df20e44374b7596ea0a325bec00f22492dd6107820484b7096c14646738ce619ac3754b63851a2c5e06d849e90df19cc375427b84b2065413d486b832a21923b2c19d040a1d940e048698246041c1534867868e0e5a3b9c6550f2a1dca169c359070d0b3e16982cf0d312196133912c90c720e44234861a1ae119486a4037806e3eba42fc1950b09217607a911e806f3d4c01b8fa690b71b4c174485388d20eaa425c5f507652126234849e908f19b441fc6670dd520ee06380c5064920e60788171087a02ba40cd2510ee11ede170832888271edc39f87232556104a398c1ab03a5104e03a8003072d02fe263812e806f3e6c0cf8241017e07c42098e531f163ee410980e3040a1dfc39882a5006d104e0fa883e81fb138c40940bf9f72104c04482411f36067c41c80e7017e3b04073883b0422206205fc05d01fa00c409f81451e223ee47f082c3032204ec26d84d71faa3f8c0c180be908b11dc1a983ac90733e6c0cf883f1ca6084c071883890870114892484188aa3f52236c43f016100de729846d006e3b0204cc7b50db900de01b8098907f065c6da483d84ce0c9241dc19f107309049088204906f44e42e748318bbe0e1a415c0f1087602c2413c6dd0efb1ed4197435986b20d5c34c47658eca1df2412c043224920863c487e30b19206e1798fc290330a947c542dd826e1aec16b42d585aa1a2c16e4155810a05521fcc05d07f1204e033913e80d3116c034471580be1c52408c05f24d9202622e9224900f02146794273800e09ca03ac05900e9077602e81dc813b021404e4205811208120abc08702ad0e6602f83988133021404c43fd81160ff21cbc05f072d0e7e02f839e873b017c1ce41e380ba078a0efc05d03bd04be02d812e87f7022c1fd480590a6210a3ffc85310491fd642987f48f37214c3cd477790a61dda3a5c8530e951fb642988188ef7218c3bd478590c61e123acc8630eb1002e425800a8ecb212c3b247b790b6471a383c85b0e0d1ed63db87b48f531edc3d4478b8f6e1e2a3afc7b70ebd1d3e3db874e8fc7204c40847df90261ffa3eec8130fd91f6e40987da8ebb204c3ae47d9907a20c23e6c83d104d1f2e41e87d88f8f20f43e547c1907a206a387c86f0e1d1ef6437882a8f5721bc41047958f5620ea3c9c7ab10111e463d587e28f1b201c41c4767900e1d9a385c85d0e151d8e42e87628dbb21ac36e478990d21b723bdc8610db91dc642f86dc8edf219c36e476d90ca1b72341c8490d051da642386828eab2114341470f907e1a0a005c70f00151c2e385800a8e0f1c1c005475380ca4a123a8c09122bd1d260489150816b023405a40b1811a02c20f4c06503d1101e04984068817024c20541ed80ca07b20f5c06503d507be03281ee841b024410642078122081a104c0910411) (ReplayFast.packedGroup 6 0x36a446e80cd004207a477e8ffb11123d6418288b50126003c010808f228623cc38286eb11de054c8a3863d11d223dc0e983f71ec63d7c0f88f6ca3370c142ab916391de054c89f51478c7e47b28a1c55323ae18bc6654f598d463d6289fc6dd0f5222c27acc8890a2215148cd811b1eb1446e25288ee9ff723747c8c6a3118a23cc2a785090d82213c3f3808d011e05cc08b8f59a37623ba77ec0cd004207a46d488dd019e032c00b808f066a3bf47ac8889190623a47c0c63311ed3d660b08f809dfb36a477e80cd066a00840f488dd1eb222247c0d05712353d66046808f118a05cc4798117196d3bf646e86a3011a023c182888902e6045c8ce88ee9c9302340488e338c8a450a48dce3522360bcc48d4da9811a0244143915e96fb1ba411c48c5811a023c8f048858f1a23520b4c2e7203a47640b488c516fa221482b8e3496fb2df41528e35111a22a489f82910a8a44b25bece33019a00840f4809113363e4404881f31b51266e0608b7c92f30c5487448c59f160b9c80e91d9019a00840f48201118a0cd449088a9223e415c48dc08f22c6446a462c1690dce03340658eb4914708541088e7882d33e2c173901d23b20c0c6b6899b12f23bf40b482a51c6a223444f910d0522213c3d0831505ed05a64bc8efd01221c0c375863f0c7a05a47c0808d012206f444288c5012e39220b4c0cd004207a448d88a302d238d277ec201223d38e644b815312e125e6060800f011e451c10089791c723d6415291251dfa3ab409f8da092f3083c046800f0042023c19c86eb0c7e18f44be88a911ae074c4bc89c29c7302340478215042238e272cce5904263fea8fac201103147b6049808d0926112a4cdc7051f160b9c80e91d9041e35b400780210dd6415c8f691f51c6a080431e863f03a6270c4cd897ca3eb033401081e9111a22a414888850c5e0c0c10091f5061a0bdc3d187ed0c7a228c0de91f98b6a172a8fac09301223c9431f8896a3db0b9c80e91d920ae3d6e44e89a5040238d275ac329068138d604891471c6a058c75a4e35811a02447244e3381223e026b6c0cd0196024c19480b69337023404788a911ae447c4bcc097037a38ca0b4c2a50182209431f8117012602440b483350c7a25e44cd8f25138505a631f8341061a02340478169040222a446b897d223e025c7ac8e3503e635b20b4c29106060bdc3d3875d0c7a228c4cd83030122023c2a6815302d23d6c7ac511fa23e22a28ecc08d011e47648f0c55d02ed476606680cf0196005c04791d91906474a65bc54f196d4766181808d011e18ec2aa91d902e5476e3b688510d8d476608b8cb7122a265c351919c996f14243c4876d0fba32da8ebc91f2219474e181890712ea443442891cf0a9e1db28e7c63512f9471e1fb8624a3830fdc29d51bb894a12da8bdc6af22f546a625184ff096d40768d4901d115e054c4d651b98aae1abc09684ff0236132c8b584b6a0af007c0078122a03b4074046808f23713c9610083f71e4a415a80ed1bb11f6470437485450abe15744c189ad1372129480e91c3022e142c15684b50d2a0d9c1b885e11391470e252850b096d407631d830319f93c9679282b5203947060468f65811e05da7adc2191ec93d660468091011e38cc7ac82131eb546fe1528178a3770234048808f04761ba40bb51b9854a05ca8d4d1a913b208048a351a9924e23ec18a91a8a2c7458c15a8efca3530234048808f22be0cd47a651a3824a0ae28b7c5ed0d31458e0478f469033206417e515f8c8208e23d2c7d90f4945463b787c10b91451e048808f1e91451618a8910a287073411d513f862a2232656c5b70c6a08046568626a26f0ae47f086c290db21b437a512d86063a6a88fc1531349446e046808f21cf439c7a64fe38d463f8a88ccee902c63a4a873cebb02c63932842c7a10f3141ce8b78872a053023c7a54fe385721b047f0c71f10b13ee63ee885721c13ebe31a89209f4f159c29e4f9b8d661b527c5c01f019604d27bdc80510e5334e669876c9ea733f425a4f3382c6395a795c25d035e07aa788c1a70c0a074a781c2571d2d3c0602680b09d8318d4325877b10e235a274dc63504021dc492882f6836f06d40db86989d2f069c0f54c5d86a631726dac0e31add35ae0f9819b037d35a635286f49acb42441e290a29ac711dc1d8425584aa081a6b0d0ff0d85357e183832e89cb12ac272835f0d3135460318d509abb16d42e74d5b80a60b4a4bbcd5912a60dbc4bb4d5986e20dac4b04d578fd220ba6aad2690a79354e2ae88469aa3019c276409b88aa0efc04d839c87f714dc1fd4d4f84b20a326a6c7e30f11352e048825f01b9352613181e8887f10fc32080b09a8b04448d24d4380a600aa6a0c5bf1a7f1ae434c4d3d850a191c05182389a7717843218645016904f60c5810b027934de23a83b09a0f11bc6834d358a9e32f42c64d338a360e0a326c0ef016115c62b8864d0de534be18a90e121ce1bda696c55f015605ea695c2590651349669283429a5343943794d278db6342468b4d2584f616ba691c1d9204d34862d985ca9a3f128c27c84b69a3b1eac40a4d178946345a68dc5b323ad34662c787e310ed345e27c91ff096e344e3f488729a231bfc3754d0f8d3a4672677c28706852746082815892cb2594677861513a1342e34286ea9a130c3419f4cf38602))))) (q (q (q (ReplayFast.packedGroup 6 0x3a761968e398f6a21e271ac0671f6d38be463812d116d38ae0fa81f31ff137de32281cd1a2f33fc1534cfd80ca018c14a82da996f0074006838700ce019445f88cf11a20dbc7e98f970bca3f2a1f7c3ef00fd328612183f88e2b1c540ef49d9a3020cba4dcc6930d2e06e24d6c19b04a2077a138c04104e11eee3dd87ce934b11dc1d649a18192031c32d478d886a0d542034655a33e07a2097c3fd0caa1e343e940ff82fe03fc097488580b6061c46a477386c61a620c2c185025d09c6076807a80bf017c2f2808b0c46067c138877303bd09c61388795840a1e043ca865484e309c44428654932f328c36349918fd21ec24c5c17718f604148d249878ede1f6431247fd8fb21ff24c1c13705bd25d642788170b91059e3fb816692bf1aec34c49118c6e24424adc043235d249e1b789218b6a172248dc55d0b5524461b685c8905b20b4312490786de33da259c67d0966173a47dc54f1a2d23be37488ed82ee05d402480b091d31f6c40e48d78d7613aa45cc5470ace14ea45ac647015608e2457c04d0169226684a8df70776426a444c64b0bcd15966d4801688031fc4265401782d23e2c2b284010e0a231400b840d113223b44448093003e003c04781230946046c09691b91d3a3a9c29b88ee913305a446280cd0196024444c88a904020ca418a9048913305a4382840d019e032c047889902a616147bb88af040215bc4c848af8122023c7b3489982d20c5444c82011349226606680cb01220ca482448958aae046c8d440178802231400b816911f622bc65b808d011e260c04b89ad02a638ea200c017080226e42b288fb13b222362a78c828c3f1fb43d1461d843239a2200c169019e03040468023001e1bfc200861f111a3e6c48284f70c3a127c1c1889512be265c4ba8549094a0dac25a8e850fca45cc29d8417211d22560b486ff111a241430f8023001e3e6c30e8383019e030424f88950606239465088e8912b05a437f888d120a187c011800f1f3618741c180cf0182127c27b8d6d1132328447491cf112a25c244cc8e512b6226444ac4a51129227e0de85d0911b1bfc446861f1ada23b44c583031132142c44a84a5130d2266317910911ad22562a7808d011e1e243ee8173022e12da30fc401111a1bfc0b4861f1112227c44c83031f36241427b8895112f19c41a148958a9e222445c8821112a024c0468023001e11fc44b860f0c7e0e1c224461f8c3e15947c580cd0196007c00781230652246a200c169080222d44d2861f0126023c04880370a6e40a245ac907122222d248ac1531ecd2446100801f001e048c71a8567113d241e00f800f11de048c7ad4401920e157c2a281690c3e15943048f8b019a032c04983290802244448a88ef228a26841818ec0922b0fdc2b38974922326cc2b389a4920f1bfc6b689070dd5242e2d99102920f05a406680cb0cd20ca419e49058a3e3e6a46ec8dd1c5e104471548dd882e107479c461d8abe1872446c4bf0aca05a406780cd019615f4194888d062a4222446c5690ade265a30fc0cd004207a230ec093011a18741f483e5088d1876049808d0046003c3078387088e199c2264565802e05a4493861d1222187c44689150a8e23747d78303011a023c482890b0aca05e408b8cfd1a3d159648a890b0aca12942af8907220e24824bec6150a49241648a86ff019e0304011800f1f36147c482897d0abe241c24f8383194311fc1b5908e92fb151c7d78303011a023c0bc811719fa470a30fc01f001e023c0b081530246046c756461d82d22444462888d02a625f446e440d8a3a3e6a00bc1690c3a005c30f840d1942223265bc55b228d3286488815312fb02440478f670402248247bc84f0d85206671d82151eb9103630e801702d2187c20688f7103225f2641c29111392066100863505220c0c046801f001e02442ab88191cd2058c0918eda92fb005c4d9861d002e05a430f840d11ee0234047914712fa025c88f8e3a939b439437a48f7913e23dc8a3889691ef0a442aa88a9113b0c54896440d82d2187400b861f01260244641855b11ee0804206889d139a225a206c291040218d42a28303225a1b7440c830d0f16103471c48f78c3a005c0b4861f1906156c4be911f11ed320e2a2889f132e054c4d98291060618d48fa461f918a024c048861f0abe25d44cb89b3040227361fb904c93871f7425a461f918a2454351808d011e05e408b919d132d005e30e861f002d22e631a88a8802f005c45c48f38abe112a00bc5870606033c06680cb002e023404781731906045c8e9863b196d22e60b488b90a9e1c0c148833f061a44b445448d78c76473a45cc3031f5e22342a787890fba153c046808f02e6045c8e18910881b103404b826b043d187e2a9861d060605a4284861f11721a8c360884f0ef618d431c89c291733ebc08d8cb68c3f14242a981610c3e0c0c45c8faf23b522e6066802103d20c0c04790e1109e1dec31a8605139a447c0ec8f608c3f154c28483030c3e1dec42790e11171187e31a88d68c3b05a46b688dd1f2222242ab830505221a8c30e88f30e0a187c4748f81233523de049808d0046003c0478e3b1ee2107420b8f6f1ee6125c1c1461f91e6155c182855b1942458a30ec09301221424360884f0ef6446c1eb88f70c3a187c82648b59112054c81441699ada3e2c173901d02d2) (ReplayFast.packedGroup 6 0x429670d8fe7a0921baa770c01d001a3b8270dc01d001a156c1c14e1180ce01846f78df3077a37c21c8c12f03460e442e9478f8ec61e3a1c8ce091db9077e121819b0432055404e83910e5e49ac0ef4e0981aa034403380630d1e1a1427885848ba70ed403380611c3e38441de83b91c3638242e98d29803a003421c83828ba701840338e111c3e0ef42e98e1a834704bc0d1859b0b4234a27edc6690dd534a603085d38e6e211a0d1cd29025e068c1da8061003a00347f385d30e6e386c1db8e09070641243808d348ba7068c0978d291fce0ed42cb859d0ba60edc030801d001a3f6c1ff8ee11bd941ee8248d349fb703540698061003a003400d907b214a0e0c69a82a5256a4014377820d016e08dc7ed911ba6061c32852c0610e261baa83dc061209236c2802c0d500c2007495a83de9fb7018438886ea9c2b385420e8d7e8ba734a403081a3025e37c403086d30e5a16742cb83b50a521bac15084d5099a412434c8e050ba63f6a7f3c0611a52019c708801d00323f9c26684ae9fcf34a40308067025e38440d183b51fcd3fee2a491ba9fcf01840338def0b3a165c38b80d501a2161426a86eb05421a642e9806700c241247008fdb8c7e25da694c12f1a520eec1e280071ede3f462d088469edf019c7eb4d29834634a40974eed9f960efc7e64ee1870e0e0c3218d349d8f001c4234d29800e0ed4033801d0032003469483870706048c32191090b4616747f383bf1fb534a60338d29077e3f2a694cfcd0b363f4263bc6c110ae1d340a6412f825e245c1da852c922707cc80244c58d8234a4426412f9d8e04bc48b89b500ca01842868c771bb2131470383b706de386477089ae898b01940978917136a14340308c771bb2018c6ce8ec700ce0d9c363884f109a1f9c87284b9094219e4262898909e21aec48986f69dc319843028f6f136131de0978917136a143476383b5077e31dc41880651dd931de1dd83bf00ca430c81a86711dc231da763cec71de7019c0308db29ddb3abc46549bb80ce019481c89bb206d3b1e0978ec68347068c0338ebe9dbb166442341a39dba04bc0d18ec69dc307d44654ec780e6232a489c2b51225068e76e83c1077e018c0d18eab9d8e3aaa0d1cec30b363b120d0c1a303421c3a76fc6c10e1e213246acd8f077a3632097c587025e235476ec0611b0523562c388d49beb160427648d58a2a3b747fd812f11aa0ed40308df5054a371a6fad0a501aa030c24f8df50cda34d276ec917025e0ed4030852d1be53b4e2da86310b953a96349868709e123561da89170a5a235269ac019001a442409148d5825e23543388ffb122e141c03280611bb237a40f88d3491ab01847fd8ead1c351f463348c588b27090c02b88d523a21f440ee412f876a446c7fd8ea50782164c0974ed18b661722097cea5078204bc8dc8ffb122e019415288d91d5f3abc0f981f7207a19c48124eaf9fe240540fa86711ffd3a9628a8ffb214a245c0338065219240e4338907b03ea23640338ea5219104be7fd90a5122e04bc283806500ce3b4c77a86711dc207d446c8ea58d8e215c3f1858d0a8a211a097cffb076a42941dd812f1d85164e36388570fc6164a097c0d50186127c338866d0cc201948e78ed11de63b7c07381f5025e474c776412f80ca3b442f2825108c6018c75280d50186127c2078df501a6034402b80190036022c1a6812f0c463b74103820f237a1bac0bf855f02b23aba8e9c42d108d473e21c8846a3730ed448b8515233714b47de501d8776423a418c01d001a20c269acd3511b13d467a881631ca13fee80e83c9076a245c2968ffaa2c7019c0318f0f027e3afa8a3c69d0de5407680e806100ce3ab470851458c8e02ac227514386221c6a80ec3b52236407288fc0d1003244240ac511b922e14b280ec3bd2039429606a80d100c2160439b50959b0636866b781631b413f4e8458dee996f153c2c7480980120004404489f8c72227a264c4a30991245e7f7891692fb019c4be83bf078a3baa4bec06700c2362c1db8d88922f42544be8fd30c2a00740068cb70c1e0e1c3698917117e018484d88ce922f183c304801d001a0e1c0338061122e42940ec8ded1bde0edc4b150a580c2240c84dc36f1bd925f67e9897d196e42543078fd30da60074006851f070e426c48188bf03b218244b147d18256049c3e8509b80ce422e1df83c5211542567e986d300ca3e52835c72323d20e5a824c01d001a176c1c350298c8a1baa811c1f31f1d3f4e7568fd31fd14076756806700c2387c1df90ce9ff7019c1df8fd89fdf1ad41718cfc9fa718547b14faf80ca018c0a18f049f233fbc0fb90229377019c0328061077a0f246e94917922e07644dd4f8183e207cc6f44f6f80ce018471085e51c1d32de7568cb69edb01947cf45038a06262428a89568a071404281895c9ec7143c285895c9ec3244c4d881d9119532de77e8cb700c63c5a65bccb702863fa27afc98f121207644634f5980c63d647de8f5d82863c2265bcead196d3d6e0318edb1eb301846d64edb9d7204fc7844ead81aa03442c04df581aa030c31f849e996f3ab429286b30da6018c03384f500ca1a4c76d8fbb0cc219c4301860f196e37d40fa906a9beb01846fa4ec7827e3b1a77ec0611b753ab606a80d10a3e160c7564edb80ca3e82756c6d307d24292753c3132306)) (q (ReplayFast.packedGroup 6 0x41244be8e1b088635446cf84c10b4626f44c945a380c6018428c8d9c8887018c03086ed0b3d00f60318061000a0e7c01e8d9100c60ed406a80c3077e110c24f8f1288870eec1df844300c63c4c03184391e19110e03180610dda211c1df80631e2510ce2af817a807b001401e85a10b46018c03086ed107d00f6002839f076a00f4824839f000a00f40318061076a386c3768cda8347177c14a82ac807b018c38e83bb077e3ce2002c005027e068c47a80610382235401e85a30b361684219403d807a20c2219c4331b7500f60d188f5000a00f4221459d8a92129425a44438da60ed4030813f1b6e412429688630383018405e403d876a068c47a912f13960e7c0d18005076a386c22a83bf01860194030801d001a369c05e8d6f0fa236ac075824308860e140588d330b8a176c2ef820f1b4a1bac01e819b03e216740e08dbb0ece131c43f8884888701841df8d6f08860ed470d8061017a336a4e5c1a311ea02544e58c73803a035495a49cb876a412400e800d070611f4894912e8d571aac36349bb9a9a16524c4c4af0d31068e002813f034525f6704891d81aa034403380631be9068e0028141034523d600281171eb5226685590a10c46414a431c5a30b421baa261c2b110b50e7e0028ef3022e458a1c7c3112371076e21e8846825f07cc7fe4005876a0e3c261912f11ea076c002812f00ce0194031806100ae00341ff8d851bde37346c98ded08c2061c26383470cc219c444c8de10bca0e7c955858b10c635da47ac00503b620c603380610e7f36c46db83b71b6510ce37585630865162e042824301c61cfa261c1db000a0e3c097858b0986019c03087170ac6211c0ef44c3871e04bc2b1800503b6162c21984c28b17006400685a10aba048c2c5471d80c601846cb8593876e366a261c12f0986336a2c5c06112fa3632261c56301aa0344033806300c2007400c868f0d0a1bb495a91a509ea131c139898488671b9437486670b55076e1c784c30866076c2d185a11a51076e1c783b5225e076c71a443388660f140ed8f6e898710cc1e281db0cce3dba219c00503b6019c7e541db89860efc1dd800503b610cc77741db8986124c0ed44c3877600141c783b5225e3ed20edc3bf0776001c002838f076a076c7e64433825e158c00c800d024615740efc7010b55076e06a80c31fa2127a002c3b5003a00341c18433071e04bc2b183b500ce018c3698529000a1a3c34284f4800b0ed4219838f09860012036c06300c2061c6c84005906201b4030800509263632002c38f025e1c74418806d03b6131c0c3855b08c201942c581df1c4610ec21a8ed51dc63be4045834d0009077e230840f0ab6076c0c3858b0926077c771458b80c219943e841db8ab6018433283b500c6162c754406d886623541c74005848607d40738057246a01b49188593073e00140ed920c91ab0ed489741df81c200bc0328ed500ae003400d81f50486077c0aa8ecf041e177c0e948318e3a01841df8d828e3b019c75f806700c21c5c219838f076a00740068383098741ec38084c28d9f23d44a289cb123a080486f46cd8e3a1b1a2e9c06700c61a4c34384f4898714b4368907a886701841ff8433108e130a2c5d04918e5130e09783b508660e3c2b1806700c620c426185ab0d9a14a41c882a6898701841ff90490dd61b34296443380c20ffc1da80670dce130c2198ee11dcd130e03083ff0dce3b846c2443380c20ffc37483b5003a00341c186e7223e10cc21c812f0ac6019c03183bf1e5a42747b984c70a6e20c4153898507231a5c34584f4871f0e3c1da801d003200341c8855b0aba0e0c26181230b15140e35086c089870064006812300ce01842618d8b078e3baa261c3c1077236221c8c391071e04bc2b18d51076a0354061849f0872130c281858b80ce01846c78ef707763bc2261c38f0dc61ba41da839101aa030c24f86e71a690e461c7812f0ac6354403385d311aa0e442618e091fb1130e2b183911aa20ed428185631aa2019403181a3077e40f47a082a5098e40540f988c687230064006855d02450e3e0978391192e174c46a838f0346130c2b18d51076a13042818d510d9d130e03380610ac635440318e0d1c1e36642c584c313121b3e2d286cf0a32264a1c7c5631aa2019c031838f137632841e48f3d20f2130c7634ca180ce3f621c7c5d30ac63544032806308c20f041df903d1e8241fc1528187098e039c0fa901510fe01b40cd8ca1071e164a763c1f5118d325e09783910ac60354068806300c2007400c8661108e4ad48d28c97016e384693887109c130ed428148d580ce23547048ef707923bd2704c3c1077e3bea46ac06700c223546c545d380ce38442e983c1077e428a2e9d0990792425a1c8c66f200a3f6a0d1c0611b7104be1da812f03460e442e983bf07760f047048e1b218a16648614e098722174c09781a30e023b1c1e083bb077e001c1da8fe72185174e09781a307221c0403380630ba638241e481431e7938260338007076a43241e290a52179174e1c8812f0346174c2cc8ec69a53001c37545d3800e0ed403390cf078e0f2485f90cb1a52211a1c8c1a3025e0ed403380610ba638241c891d31c1e38341e191cf1c01474e03085d31c120ed48e98e19076e473c70351d380c2174c70483b5077a0ee470291cf8e0242928dcc721236d) (q (ReplayFast.packedGroup 6 0x2fc297fcb7f0a0e2d6a366c6cd09714bf62a7854918714bee137832ca5f314345a94433822e10ca97bc54f0a922eba97acbf118a230ac62783930c964342754cea925e93cb62a78f2ca5eb14645f884fb18551466282851917b14bce8a5840922b7456c27a50a18ee245cc8795093a12618cc31a8b14a1272ce431d8c1e9d1b4284849841d1d194bc6592863b18154bbe2b48ba6a5db18f46804e9d9d3a1bd2973c56f228d14be8db8ee3109a439429786f28a83053c2a052e58ef61ebc19952e38ad24662970c5530aa228f296fc35508151fd63fa87faa5bb012405652db8aa6151c52652d98c72110a969ca5b0c722802968c5510a8e301a728c0971ca14b2e965854b0a8e3052965cc390aa23032964c6b90b821a62963c04901de02b2962c56f0ace30aa961d2c31872153452b52c38a8e154c52752bd8d261a2495e49bb860e26ea960cc0f0a9630ca95fc54713c94af60f28602a57715bc61352b9a1fe1b026cdcd9b24554ade35b8698a56318c431a89fca4bf18c492f518f8eba463a2c4c31322c616248c3d187065d4aa695485510aa628e25ced2b1173a156450d52b18aa2154c50b52af8ab2279a954cc0f0ab22942953c82f0ffe179a952c31322214a861379110a39b192c91591cd1ad13be677c82069dd71904775529d8c9209ac33a4d618c623584490529ba456473437952878c721dea4e1c92113862072942c4a3184949be2ab926ea50315242aa8c06a4ff0dc41b78bd2a4fb488c2044ef98b7a3be293bc5490a9e30da939c63706e23d4a937c5490a9e291a930c46724c149b63f687b08de7192c35286f2a4d312947a9526586e233da880c1bd2201498e2488d5c980b15242aa854f180949862498408a48f1c042ad9246a4bf18d457852458ab64912905d20b103949762aa876ea4b716cc34f9100a4af1ae416d524d8f6a4a4a925c4930b551d3e3f7874f0299491e2498cdca48b124c2d248e9885223a4490523f8d3e1b0a91ec47d2477192433a5237809602d23b9c3610ee548ce304861517e548b627e8509184d48963189224a447036c0649222a45716dc3258624a4531fb469a4c19983218e431b8b1298332cc431d8c18a44b18d43198b0ea4470a3490352218bc218441c1521f800a240a90ec04b015d486e189832ea43309ac11b52178c6618c460752158c6618c460d521381e202ba908d0ff0d8d482e3ee84bca4130d8c2e1520788ce11cc33a5205812a08f2901c637088547f662584f9185947ee85b90b5076e42c28fac69d0d4a314a8f6c5b50c62478689c85caa3b3099c33a49878b6a18c44c351d78d6e180a8e9c1531459473e2b7853aa3871a9c2b79238901f203c2c75195800a25aa8b8c0051251458e1898ef092cf00144b3515b81b204d28a2c025004e083406d92b4a14b035c06c90a4a26b192c61d512f86f6357288fc4ab0055446695086c0991f18c464750cb8d520c4c37a4ca98abe213c3f38ca8a17f45d464350ab897637d63ee881c99c71dc467191731be94296106907b80524ad2829ceef10e54126349868709d5366e34e8d9b105d40160f885e69ffb03940aa48b9894a22e27a0c4a511721a747a04fe7895a1a627c8d0e523fd30a62b78c289ef312b40988cea9ee731442b38c449edf35946f94f57823646727a0d1710d853cce244847311a93cb628484bc9df7456c36347218e421b02316c5b70c9618b277cc1a90bc13bd624785210b493bce1be844e9de3328c87041cf86fe073c2f04eef90a246da775c28711a93b9e1bf844e9dc71dec67c4ee18b6a3b5634e91009d9f00144494ec783b24a52754c5070a1213e45ef4e59a51e1bd270dc6310b6a338a02fc24100bd262e2ae898a9b6b145c4cb4d2f8d5234ba451c8a31cb1026e074809a8e83061c3a0406981d201a269ac6311a692196046886492eb0c144ba458b80ba162a6b5c5492385249e3188926887f03c421f4811806635aa29fc5470a7d16461268810857b151c2c841b183620af26cfc18f10fd35762af914499df1c0c6774d1f8c623572663c0e71b6933061899182997f153c68f4231821608c2403c0e1100d32d600391349967021c0458cc1229632fc0448cb5254632cc8f38cc70d1a1a146cf4def82ba009c8f280d9256a063405b4839831e044a3e8c5f10fa1103637e840c886f012441c422b886e08ac6f780b10026005410380db080d38262f287149beb19f42a04def818e03241038029080d367e2f2860312c9366e42886c29b271e1410f4d8d837a18e46904d8b84ae07ba3bac8170ee90af615e81ec9b13069c0f64d858d2e0b6a404c0f101651c5640487149aef11e46a6c1950b0134ce2a48d329a6b0dc46ae4d338aae155451b4d29a2323de2650cf331ead325e35d86b9075d31be1b8836f152d272e1b88c1c90cb01840768864934b06a40e9497d81ca11640aa49758a9a465247ac5c10055131634e84c491ab1c0c33a48858bea26923a8c1af0ea1044e08991a4825f3e440fa812e90ff11c42c0483f821615ca418c55d0e0234123e8c6870d1a1a4c8cf825703d51d9e0cd81dd03861d8c3b5471d809a02b21f7c0f307dd168e03f91af019200541d544c18c6e1722221c69f0b6625d4361439f8c6e440201ec0c3001a31bc0564005807a00141cf806308860f0478a444380c6018437683b51b3a0ef41dc8d9b1b2e) (ReplayFast.packedGroup 6 0x19d2760c3111d811d9683490070422414204fc03303e61d9202fc271013e013402f80ef016210d41ef863d0cde44221fac6bb1fcd06d608f802a80bf267c0da85df0baa027c415804d011a18f49bf805f0abe0de482086750dbe1c041fa937118fb0a5c14c802a87eb4dfc0268367011a0a5463093b50a5a4c2408b811f005606e416482c1233e12843668af705970c447e3405f905601347808383018a03244d083530cea1c042c0805f05d214b49848fbc80bf3c0406380c5064a02dc4d0882b18c24ed408b816d0a5a4c249d582c905961aec63e805f07ea2cb46878b1e80bf437486c845900bd420e14d90d4a083197c83086ea905701344155019960e141c5964f7d81b20eb2579c4dd09a21a623b3caf315e906d604f804d0c7a08240638261016210ec33a8701009a082406380b10876097c06d8c5d04c208fc06b820b036a06643a885df04e2171415382ad02da14b42c082e905624c2438a80df0de2402c8178dff20e207c4019876681bf40648418e212172435c82090db1efa03ac0fb845d01bd4c262889300a0432cb42b38b269b9b373481050d5853a00aa235c46b093d027e0e6809ea19f001445f508184ca07aa830d1a1016d017e840906121aa433c02f903ea1470c445e34d9b8cf212d204fc99f013d19b63198d9a830315440c04357862a2d2a0c0c47f0b29027e02680ab261209c431e838300524edc0c08237013e083466d825f016d060633783df0dd5027e02680ab070600a404f8237278e3cac106866d01ae036c11f852d009a02ac1c1835706a6454c1b3827103023aa42c18715180a4ed408b84bd0fba215c8db92c525ea235e2b48c24830314b42c088d7026a13b2034d0a3213e40ac84390991be642a47ba82510bca060403453c7846e19d458b820c9d4f3a9c9d793c127393a9e1c793a706023a9a9e2cbbd0c962eea9e1c31106021bdc94782faa78313148dc8315277f2d243258b468e2b437480b908121aa433c81f8e1f21b2117c2f281f101ce1c523e5c6330f9537360fb81f11b993bc618783011de124a6002919512ba24a49cfc311060236d2984c63d273e0984984820ca77b1aec256829d0d314eee18886f499b7157466d539d980a4e745df53b98ac6414a9dbc171276b0abc156829505d14ece0e6823c91e702ac47953b18d2e0b5a5d3cba70971396618883011cb20bea9d7d3af1732141c5df53af8a1a14245c853a98622469a9ced3a927394eb6363884f0fce16744bc8b409e633cc409f8dfea6974d2c7625021a04238ac6f053ab80a20e0c14a8358a7532edc2b38bbea74f2ddc5b38b5b22fe2dfa9d2c55d1379041e08381090d314e8e2af886ea74346940b95159852207648ac539f8cc608da9cecba5176e45fc5cc539b97d24e446065399821a13c29cbc3111ad14e4623f9390a72b2b240ec8c4ea7270c44874539186d6141c861538f839a1782829d053228d4e362ae8c8aa717003400e806100ce0e241f853898d3a35829c3c50f09fe2f7a63fcc7f22514e1637e91909e73112c63fcc7f080644ca217c42f0dd53cd61b791389b2f3ce46cb83bf1e691fd635784a907ee152c2b791610fea14ea9c1c4f1032613aa488c5b512214e062ae85aea6ff0014470462b83fe18aa38ac3bf0e29404e3528c2e8c570fcc31550099fee404c3119018a0073fcc804862320054df61a983ae8c4b16d4312537b87ee300a8b0c56f22c143fe34e90fe974f12942518ba6a2c312a48b0536586e24d929bcc55d26ef146c0355347a68e16729bac55d267d4dce2ae851d0b514dc617482a6a6df0b9c19f536d9c721bd29b5c0c90b094da62a4855518194d9e2b181dea6cb0dbc5ea53638a9230ca9b0c5b70c4d4d7e2a48b6ea5e74ca4979535d8e0645a41a150a18a96428247ac6b70d3216fe2df88f4a6b71a8c9ab438580a60e149acc02903a543fe31881bd21fd4d5e2da863122011c8634e8720a42348442e54401880221329aac12d1e114c5e1839316a6a718c487f53518c7e113a9a7c7850f5d4d3625585bf256d494e31c8631167137d66fa859ca3f3494c36350ff8d8243fc8fc534b9b7204fc78a4099860e02646af53499bea34d29a3cdf51a3d355635384a90ade355437b4d199a321bda9a2c04f069d4d0e2af933ea6830d9c22643f58ace0fd2977c56725dd4cfe31f8d0095e7192c579533d8b6a189a89cd13912414cee0ec85e68ffb1ff431253398e961ec2212c3f7084948a6914876c9833489460c533795da06f4546533586e216746fa85d093870dc44e15333822e13dc25b53318a1e13fc5ec532f932212f2996c0d9093d4cae255910e9377142c4dd436589560e841b249cd939a1f92926c307249a1b72994c47108114c9e2558698a64b119c204452f8a5e366a991c3f306ce1112990c2e323254c7e09081d1055945fe1b5847f0a0e45fc2ce531d8ff61fa42ce531b86ce167298cc6a517b54c5e1378ea699871dec661531588e2101a3dcc14f02e91c1e38387b906e91f2e25283f70a0e0dac23f84b5084a1f2c3f5531386d649a2988d3110c7618cc571531196ca18d456d530f86d61672986c4a521e54c2e009930980520e0a983cb8f06d62e6a69fc5b91a7d4bc697886330c6a2c2a7d3c4a51f4d4c1698286330c6a2c32982cc130c762caa981d14b09d53b9e2af8643014e3b9a980c50b0a1e)))) (q (q (ReplayFast.packedGroup 6 0xa84090852d05d20b2c75486bb125231b425584ea85971574296863d0abe151449485bb0bc20d9c16593a7273924a631e892924414b560b98d450559353e41d8d4e96c703dc5b1425b9342096a38dc0c905190bb602f863d0e060bb42ae871a80fb471403e82130e191c6e375868d27524b542f042ed80be0bb438d870325a94c460d4820aa5ab05dc0bd91c925a93a6e1818ee28e370bb40e693090abe1514176870300be07448d793dd067e0d0c186871b0a5a18142ef86711d364f4c5f88ac900e6381a74dce9b27351c6e186852d0bbe19c4363884d21ca1c6c97a856725e24c449c853dd854a0b840b9852d26f708c49a5449f818e036c24f8674a0fb30949bd8c30a07740ec70b81f520f94e4657e939116150bb6381805f0c7a0bb4375868d0bc24ea60e0817702f6023c9e581052392014405b930f86aa00aa982c67508fa165497ad305261d0bb62af85450c7a017c9e786050e060bb468b82a718c20abc19f834306ce175434b868b022e048418682830a5a198c910832906a606540c884f527524f74982930f25e94f769d393e120414e9e66f90d78fce12f2176c6050e060b849ee852d0c7a157c9ef8545279e181498482ed260a4c3c6288c15189e30e41fb864b21ad4c3e36391db109e1f9c1818b0d15fe4c3c58f42ed85da40849d393e19d3631144468b7685db0bb418691a72372159c97893ad26230c0c8ed42ed8d8e213c3fc8fc7062a4c448ed8303062a0bb456e8adb261a2b8a9efc40b0b760d542f053dd8cc60d049edcc7304ce493a9ebc013005248829d3d3d70ace0c549d353d7862a2dda9e7c2870479017e02f93d70aba4f3a9ecc26706514f5e02f827127ae073402587030c7a4f34381808d0abe00f405880c7018a0324077935d0f6e0d029ebc05f279e18f4138855f02e20ab434b868b0d2a0a6414a85e10a5a01341c1835327063aa49eac13926954f4e60a836b17e13a6e84990210ace0c0c91c867b0d4a3a6c62b53d18e060a1c11b834122ff097c1065021962a2c9c810917e8f971f2c56a53cf8c7a1c0c13893cd817a1baa88dd1c522354f2e0148025234a477406c93c9a56a02da9e3c361080d4f0616d82d7032204da9dbc65f133e410297ccb2d060e4eda289d2f90a2620aa995d32b12bd4ede6028c1517e230e431d9312a6570fd4995517fa2fe2c1a97dc30725f541a66f9906903ea40aa02fc2710c7a017c05e8cdaa6d703149b545358f420f5c29a82f8a75b2c943258b22a0271a9c8095285892633b2876c4af02120aa2780c26303d531ce133865a8a4718d491540a588ea0eb202fc0a5250a0724780855f0a46017c138863d0bae31cc42390dda612490a639c0a10abe012c0468445256a31cc89980db08e644ec63e828d0cea1b7c08f82a921ba3aa4256895f05d1437606d80d9064a4372780d2850096148c0528605011a18f42058ced0162030c06280c901de20ec4d083ad0b0219d437385d7221e31f408f90ed055205d40858f01275313dc2768ea89e0302dc78082e8a71f09bc56a87cb15914a16291805f011a18f42f08695125316f498f8928a3370c04188832ea1bb14b486e5079852a0b724afc29512bd3cc618188b09e030a5429686990d76160c86e4ba78de23faa16ec2dd05a9148e98480a50c7a017c2dd85e10c0a09c4798855f0a46490c42345238c7a09c4052802700be16ec2f086051e62157c942844508060d84780855f088a341c83c8ba7234a062c06b865b2336148c86ecfe921ba3faa942c66f0dd6490e29687349e030c8478082950a5a1a641628fbca33714b427650799b3e2e9a798c015004e33b405880c501de26848d286750dce2e9e0ba82a523351c665a08567168516466f39075077641e2052c05f0c0a09c431e820f01562e9c052855d0e02336c34685e1081608a411690410e4e02dc38686750e221ce41908719048231a431182b10e121c5c0cf859124860812052cba7014a023479886950b7a0734494c2ad023e24a40154f318c7a017c9c74ee9a10e429c37890a8995b12949424ba780be18f42dd938e933f481c20447cb95862a943e58ab091f723ec54e482b96a614245ad405f8c0a017a3b2cf311dd10b268878c7d05911b3635c90830d310d5e18883568593047c15440df8c76088a02fc05f041e0134138863d01be03bc33780b1086a0f7c88440df80be083c415863d133e037c2ae8701208219d206fc05f01be4ea41648bbf178e2f242a783030c9632b2164d3af0bbe1754026836704e202348db884f0fce4ed42968929022e047c3b2873505d20a845d3802b03720b248cf84a10d992e9e1b383590d762e9a9d4c0df00be4ea4980805f01be4ea48ca85df0baa013404693b50a5a047c3b282e905424edc138873506b20b149d653a98a22177c2ea804d011a4ed42968929022e047c3b282e905424ea49dbc02b03720b049d6c31120154ea68db884f0fce0d9c1bc8715980a12f211fc35318f9037e4cf85df00be083c415804d04e218f4795820b0052066414b8383054e0ab42af816d0a5a410417482b1238a082406b80db047e16041d687152602037a38ac2710a22037e38a80df21bb1bc47e34e2b862a0c4453c438f871e4f026e6d3a9275937066e68dc11c563fb228cc5170a31416618893aea01741c4805821120b1436616d90d5821e1a62780c6df2342) (q (ReplayFast.packedGroup 6 0x3d82848c631102e472c6909059a0b224824b9c8f1000a25747758491000a257430889af12e618dc82889b106e2110a82cc1bb03fe08da478d051136200144ae8611135e16cc34f88f10c724402828c0050c162572823c2e105a93bd62ad8ef4a08b02ac9d146258c621892490c63126792196382891a839f191c0e744498c622482223c19510c90a1622486e9088d09fe142827f01b9410602891530245404e021807a870701441c14ffd85320aa2651cca30d851d6e2a684a5023612dc3ad89749fef159c8c1444d811a024c2264ff5826213c405284ee9fe704c416d43f5a1060fd2076c0ed016125c62a4855512e13f9e2a492689ecb2e543258b969dcf1a5434382d8974f1a748094513894a12ea176c5630b510a060ca832480d3144c97f405f8c7a017c1768069039a181411d823d1e560a247b2828106fe01ec0e6863d047a157c140840f0476181410788b91dce00945d386710cde198c68380d908a211c488491a5199e1cdc3778cc5245e193c3968621030600e47fe4f6580be01a40e682810c7a17543b388b89e73333c0c681768cb319641064ee78abe112c9d4867291af4b1446b8c389d17102405b4e818ce23dba739cb630b010a0631e823b047a178414085bd041937ce35d93269b9b268433a48b9847608f4140820c859307441644433a63a22e213bc17b02ee047c219407d852a3502034c27709ee01a402f863d00fa373438084931e72169203ec27705da017c31e8df326021c0466d8691263e49f48d780b70c9e353c03e87109be7144413b4dcda61209da6b2c20119e53166100821a8e2b13f42868b8c84ef181413b438f9db636b213bc63d071e1c04176805f04ee124c890912906f2488c95a42778c7a0e3c380806905da017c66d927d0e2a02dc41d8d4f04ee228e388807d0c9d1c5631e8cdb0d1a178438090411146336c38a867492cf07fc0a782fa925319ec37b48a38cde353c05b86ea8f9718ec31a8ba2871f18141c746cf8d6e3f9a1c7c06900be18f4451838f089e211c34686cf0bc110ce047802a871f017c176838f0f962c1c219836b1629228e1c782ed00be0d9c219892906f201a4176805f0c7a177c4b3844b0ce2228a4b3d2b501b61c6c29682091cb91f2e9659093273a4be492687ca9253017c1768069071e0d9c21991530bbe17543b3820b125214b472e492982de3fda219cb2d15ee2ce459b83110a9e0c04352864b0dea21c43f3877b097a10cc84947678c7a4f5a30ec7672161148e821861d1fe50e3e31e806900be148c1c785df089a4c441768605208214b449482a512b60ffc84f909120a23a2c8548df3108e10743118d6517a524a602f806902f50e3e2918c5900d2017c31e838f089a112c451c8470e2b0f8c80c438f8c0a3164176805f0c7a1c5434a8297052a17841058321071e0d9c6e68e730de2228c8228e6b04323fd238ac63d05da01a402f931f055a1c542f085bb1eca24a238ac11706ce1b1c42787e70e29148e034805f0c7a3a0429185df089e211c367c73b2485148e74083f305da1b1c42791cb0f421814034863d208e1a4434a829705320a5442385e11dce3ba44b3937f0a461b3a823ce8100d2017c31e852d055a047c4ad8735108e113c1aa92b501b23fde8d281769d03017c03482ed1fee102c013860518b218f429693b70812036c06c8471064a3a027fbc63d27bd3ba6049930e9d033ba48d291be9ce71b1c42787e720b216745764e5d9cba411c74082151ffd397672e8211043239ca72ece5d04263fda82cc6c7109a439442787e70b3a2c8c9d69396a0430c4417c50198e2202dc796d11b0ddd3a6e2a7859498b301a4176805f0c7a353c38d8ba7016e3162741c0c1019a0a325d3c63d0ce24ad42048379089d1d9e86286f1218d1c6e06d871a8e33080417b4047808e46ba034c2ed0aba01a49d791df260101a62af82ed0aba15140349093273a4be43e590210aba157c2a2924d273901a63028ba70c7a15742af80690bae0bb4363884d21ca1514371805f0d3a1d9c9dd84c50d8e213c3f391711e5a045c0b9808f0e320a5499592ef25e91c668d3871909891d9e2ae86c710b21ed42af85450dce192433a847d23361b1c42b87e30ece4f142c6856725e23a6a5d3c06905da18f43028ba70aba4ebc2af854523be40648499059271e3a0a8efd1b720032164753c7b523352e9e2ae855f0a8a2e9c9ce909325f21f2c92690209d070c1c8884ba78dce15742af85450d8e213c42b87e70fc63a0c14a82ad0a5a045c7538ba70c9213141888f2da5ea159c7964ba78d8e215c3f1867525ea11f45d3858c9e5b4c1c7964ea7a1d219249824e838aba0c841c78e8306221c6618a87189d07157429682e9210d2d8e062932c8317062c09b42cba0c63a0c10c900084b709bc0fe40698abe15742a282ed1a9e01a40b782cb04b6464c08f90790c0a3c0a12dd3090a5a18146a7908704d6096c85486f11d4d13ae14c93a085970bb40b780690e861574371805f053e0a940b991a50216175c17483f50a5a3aa49a5416f81ae477a034c2ed0abe353c2ae8b630c7a18149ef825b0596345c1538c61055e454c236805107060d4c34b868b0a5a362c0b793831d5201a2165c05f0aba0bb42af8d4f0dc613ac14680c1018a032416544eb80be1574176855f1a9e1b8c06680d701b60b2e2c092d5022e) (ReplayFast.packedGroup 6 0x155c514531b8236334a95cc51109fe142c61552a7891e4482610cc210ad230d2920c18f234934b691585b7254d309e06b81ea97ff0a1c19e4b199c3e38843788dfe95bf38641e28e0e91ef0a6408f8cf0900719142f046078c0e23dc27e931b1006181461948f790061adc3028c2690071a6c47b86070a0a1adc56f87a116322ffc35b8607062a0a440b0869b0a221b1c7f18721234e2134095812708ca15d43cb815710060adc17f9241033e092410292b90c162f625ffc7e70a921294288859d096e0dc408b8d2d17fd141618a8291025a14147f1535f84020a4418a830305ed4c6e34d86c7109a1fc48b04adf86064a1c3d08607278a080493b46b186264bea303c6b90c0e2de43588adf236e213c9af8b6986064a1a358c6b90c0e2de48db884f0ff21f9c35b8b6909fa50943588b5ea39f0d9c93146b18d721ac498d8b6e8d631ae435b8b690946473c82246078d62181a8e7cb6f26be0fcc8e746078c0e017aa12c4a306e2155425a48f38c8e23caa11c6950d0e0b5a946c0ef009602c41ed855f19964a32a10c43525bd507e373817aa83b06340b9541ba2960a12935c2b503b948d61a983aa882700d41e2807482b717d46b1405980b248d40ad841324d6000409681dca8330efc03a4487890e01d2a0bc06701ba008c1d6519fa33e07aaa09c353282518062fe86010d3150561ec8852a5930a6c95e92c88733118c2f283989dfb07d477e516f81ea01fa88ac3b710cd43560db820c9a8717ec0f5410d821a435242ec85d22291e561ac8d4280eb03a403a424d849a1e5242ec01510b917ce2f9916ea8270f5444250c38c7e23ba70cce191c0e0efc8614e19876e0eec70c5411854e464ca07c04f02453d2e7a58eb8a81b0c445e2540b86220c545a24b4786222d1a7aec4d9099e1a6274fc311062a2b5a714cfbd1eba36b25a1c315168538960a181451d3d08467128215042238a2712ce2504263c6aa04d08319d1501e2af8444a80b142c6284767805206cc3b38388a807180c30b446b831e479221ec0f1087a11aaa00c6a526d94ffe0f582dea02703d480953fd89fe143c5134da1828a368298cc6a726314fee31b8af8a7f30c1c18489f29a27344c2ce53f78622439a9fac0f300fd4fce0098029070d457e2b38958a14318cc850496991ca18d44b445338f6a4a4210fc533043d3d4625184fd096d3b16252811b096d32866508ec49e8b3a9c36e47fd87ee18cc3fe853a9d9b08541098ecc9d63191c8844e459c8a3d140b18eb09c8f033406583249bbb0234048915e9bb712a429e4dcb82c6391a6dfce491d0535ce7a88ebe9ae335cc6df8d71042235d26dfc213042a36fa6decdcb0c46376a6b9cd731b7a08646ee53f18d160a9a9f7c6411a014fb631985590ef53c5678a86d31e1124e649c8553111d4b6e11d80ef015d30de96d8a550a9a30da9b6c31126da466a9f5c37108914fa61018342a7cf1c7c41453e58b66454289cc6312271328e3518ca2a7c71ae416f533b8d5a4cea90cc301061e437c19681ff24314f86187830122214e669cc9382a7bf06f476953dd84c6195262cc30318b10b3634c8603233e0b329ebcdc70782403a166c263059a07a28a3c7532362414614b82a69e2f0f1483b43f587ea00aa3c7c3150d4609d47f091b684eb0764828417f82fe060c78b42418dc208dc80c41bf81ce09040ce8033042207dc13a878f037d1eee2b3914686eb15740ac434986920ff43dd837481db01040764b13883a085458953d3a7920d5405b52b9924e143495c516da2aa128c8b653c5862a0a4417b53bb895247027a5cf4b1c954ede3b58763037d31ae2498c6aa7631a249d84b47862a2d1a704c4631c1103860708074a75b098410653a788d20ec27a7c5570ef5393e7a781631c9d3d2e0b18f4aa74707d47904f259e4a28c29d0c6670b5d4e761fb8a30840f06dc103539b8e0a0d029cbcdef0c414e4614882f8a71f02240438e3698cf03d4633533d9456159c514446f8dfa16ba12eca0d13ce076452941af835e09740f4418b818e4492085c10b03150ece237835b07654cb61a79327852a0b8402782a88fa31f4478185e08577119422c858c80b7016c02e82baa63f1b9411b531d8c8208da987c10302714c1e13281eea60b064409d53038aae046c25e51f9894613f48fc4f7b9ef61bda980c74f0979486e184921aa3e31a5c34584ee82af15d40ab91f110054bfe18a8b78a5f31f3443a52f58c923baa978c4ad09e14bbe1709192a5ab0c143bd52cb860a1564771505985c231822e5c5b50f821f6482c85caa4fb0a1c934c7030681490e8999302a447014c7745175a2ea14f2839c6a920e6460a910cc550c6e307a0adc05902b547468cf81eca37f116c1a68396817f061c05f51298fce1f2277ec0e700e93aae0318efd1d5604fc78b511b8d4e41cc8ff41e3a3a2078a880ce39233543162a8877aa15300144ab4101820203ec25b509f8b660e7a828c291056d261646585690ace26127b0c005136b15a44ab49098ad22422407c54f0a12203a4d8c06500c61a5434382da935f155c64e48f181ce0cc2465c8f11195257628f8d5091e323c44da80050c2a2572478d051136223c449c869f20021b0a4b9c85906471ed419148f191e241444d8800512ba18444d785b30d3e1c0c14389730c921b0c8748855061a1f3419e85e705c2))) (q (ReplayFast.packedGroup 6 0x4a8c11c48dd91ba3cdc71684231e7d523e32392a6956713f42848ab2a0bf0224045905ea91b0c4c1848826831701140c5548b88f216120c5c18b03d54abe2a892aea913127433a4205833e092410254878ea2471416b47bfa22a1efc0f053cf97a20dbc60b5127a79e449aa42c5570aaa28fa766cecd1c45520e0c88c5f02dd52068ee8172a8ff464c1904519897e14642808bf09cdb02240428e6ca8fb15541b8920b0981494e0c78471234a009c95a471d88961c742225157a2ae306c31d8b32a2af18e431b8b14a253494c599863518a90f2e27d915722520f2aa37d4530c05502635285670ded46068c0832ea7a32b44227475b8a161d6a842c1ff05f5308e1878c2322b139c6738908522b143be3d087f905f21a04877518fa31e25d28ecc5091ff53a8e188928a883f159c20f492990021f7c3d488771251361e6c381431d450966192825923b14a2e197928b236d04560988114a79f029475251758aae054c2529175272147de066908323ed461e1899186a7770c449dd419d833a066c80f51f78d7647dca0453bb862a28129c7c5ef18b94e1e2a988269d230c3c413492992524082738c30f272139968728d6882ab1a5447040e381c6055272dc6950c05107e1888720813f18ec31b8633006e107c20a8e711d2235fc7328e5b049e027a088c11102b9460e18a9182a4cb18dc9324ec58a923b12444c6a5111149ae127926a98b318d462c53738a964eea98ec70528dd445622a9114a30b08a48c2443d8b3210f2451d1ef114531ae31f8c6a81c30a1c98e402f805e0382809c641279d3bd637e8ef487d70fac8095335810a4e3a946c64127a1436614e90d8a453190445c49c38c62270a8c5c6372451458637e9372a17b1a9c8b050bb8c6e4cd2810c3012041425e28893869f4f15247d34f338c7e3cca5ebcbd70ad22f8270cc04f23153836116928c9c0306346a54d858d12361256fcadf1c320f041de83b91c092b7e56f8e01078e0f0c7064e01a1760f247004adf95be42f27e9cfd3212d51ee34386950d1a510a922c7012489519e37f9466a513098c0f75199a512174277dc5171df6466220dc7891fce1f7c20d853a8b1b163429d947988fa0fcca0354778f360ada13ac6ad04e951d608d9300a23704b488d547383524eb288dc3150522446aa38c05f0c2d32de2858cb6837307940dc517b8cfe0ada71cc29122f534963538311252238e437b47b98e0a15746928cd688031004360453d894a46ec29e81170f7114ce2998858a4cb1554932546f8aba16a2a36c5b32675518e3208c8aa7c326448cd524b8aae046c8fc5001a002438a864c7010ab6492a82accc11c72486a56fcadf21912ffe3818bfe9d1f4154747821320d94ede0f8819b043200e49db50fb8c6218e457a48898b6e2222111c30b012e156487d8222a66317041065249839a4ed28e8c61100bd3c8628593309e33022492442119e3208447134f1d8b724ada680c4f102064e0a0d9d46b0365238616c82db04c6467a0d9cad91a02256c53386d30c122c0c0ec81b315f64c3c27f812d1e3a367479081f71b163ca20d9c60f1602182458185b315b21ab453381d91a021b4c365895b05ce239447093e100260094014838723a207bc0d980d701b6098c09a83ad231213b474f84a10ac60a447bd51d18e1247429f0c60903da340436582a10c1e2b645338609160607644ad870928962c0436991d19f3e3e5c285837115fe43dc57c4d01854e2b64533946d15f6256c1ff86b30c1e2c042068aff0a9e182434b91d11b8209ac3348d0128c62c14573863127c151b656c82910df6045c25186af054e1a4434586d509ee183c3048b01160616cc3aa87690f821f7426084b715f2151499f546b85c631829aad30f26a9519e1739466a8d3054c182830f12ea327c9c85467854e1a2c36a54658b661302a31c6e705ce1b5427b8afd0a8a519431b8af90abe518c4f954658b8a51944f9855f15f20e041b88fb4a8cb15143739465160e1acc17386d509ee518e08d91bb0fce2034a3154658a8a516496a884ea8c7159c8cc532b852a4caa8c0d181056d518614883d6a8bf1ffc99d545d8dfe0b9c482545ba0021b1aa2cc5170d8d4d863259360a3ff0c448ff5457a2d249a2a2ac55524714dbe0bb91c902f53cd63188f34a60f1bfc9b745f78bee4c1aa27c303060227c2a14c471285108fe033823e9c07381420b8e029e6f237479b4f2398de513c5554f19812a084478c82191e45514e63683aaa8a3004c0128122a89f31bc1b58a9ea89b048408f85bea89701441695419a56a0a1222ec3d91091106e208841b10410fee22e83faa0d7506422a906aa89305dc0248174a23f042488f53e784ea4f9c99d47a58c4e1e9417b4cd5860a33544ba54478092484aa22c049015d510e63683ae99ff33fc156518998fa4f2434c4b3f86222cfa7c9c63b0c6e2c827c1c30f2312437a6d2cda51f0636ac0f98f929f0707dc0f88da69b4b3e0c6d281f51efd430e32090c2a883009400881d2a87f01148d7543d860a3272a1dc363081543de31f870121ed50e631b8631181544d689a8c3c99470c3c651543798fa0ab2260c371098150d6373844ea64f4c9c82c5433839604841565431852a0a9c67481cb026200aaa17c6790aae334aa16c6c702921d3442b542ba0b220eaa14c35525694c6e2ab931aa84f) (q (ReplayFast.packedGroup 6 0x18c030828d26fe09bc6d58f0702863ec2018c00100ca00c40a18fff03e64092018c06500c63c6c0f98f1e805f35c472e814304210026152805880070b7c34b84f0800300c40178129025a2514350844309ee22fc2d290cf0002146c00188590f6a215c3a6884f0fce2134074800500ce018402b84a3001204fc08e88d100660684935876b10f61c2c1ca8db2806722fc86784430002146c2d284f7128a25cc00140098d4200240a6402f8886433c000851b118d002619391a90946093c36d81a109720774199803523e61c8c77e40038d82140c34f898e8003433c22183e9128a000422186bf0a4d000605f90cf0886018400083e51b61000625f80bf0062001406a8067027e00043b0876323d21c9401780031fae3f3472a91bf0f1a3f7a001c4bf00b200140338075000600cc0048ebf054a3e22004c455072d0006018813f097e02fc0748059000a104c04d80090002066c8358ec3054a3e3204dc0bf0886433c018813f00b2026c0e182a507ca3af20e1d0cf08860f947c3409b81d2232c2d280bf082612fc4a280331022070c31c92d90136153c4dd4413a19e110c03383e51f9502fe2d280e90062251422184f700b2019c03086c710b21ed405f8db31fae04fc2098ebf0e461c948f98763054a3e240cd881124d6357a05fc44309ee251402c80610d8e215c3f1874d119600c42308db7029a03ec24391150f86450465b84c3017d121e06a80d100c212fc263857d1b7511864a286bf0886149c01a8347088613dc4a286c710ae1f8c4658005097e41ac74d40e9928a1afc221800500ce019403080e91f32369c2308f9d090e3e5c01a834720d612fc2934487a19e0f942214461a19e0fa422140e9a19e125c221803108c2161c02c800500ca1ca409f8f9d1d6603a41528f7f0066121a394c06500c2369a230c06700ca118439484551f311ca60328f9c88c3019c032859b1f3211847d04031917e234403380631e1e110c4a284f70d3e1b0442b874d0296052401889450d7e433c221800500c60fa41f28f131e1a03a422a8075068e1ca48358791097e4b5c293494591b2433c221851f0a42110c27b805900c6149c1718e2f1e2924e631c8098925f00144b581c10a5a157438090f719ea254c4b08977240523c605881728887110c46888bf8c16433a221c443117e2362467c06300c223067128d910282360a45fc615219d110e22190cf0c22233a221d23f10ae1f8c221806700c2433c1f8847d092e124446588c10a2e15442ca44438b66016491f884f102e1f9c35f83670b9a110c0dd86d705d20a5415681170a2212f2440c06500c207dc0f88dd890fb07dc0f88dce901702ac323823c8fdf18449c544fd8a9214f2193c4fd0a06213c42c87e70f6a46347a8405980c2018c19380591eb6045c71484f70b4a1c840328063061a0b54687831312190c9e03180611c520c9c00c800d1eb6048c45f85270aba158c0ef806300c238a445f83270a4e125c49c43278ac60c9c198c06700ca018c6c28cea864f018449c80631c52146c4658dad0a9e13dc02c8f5b022e32f42ca80e91e12061c25f8e3508c201947ca80d301a20c9c7d9824f056a21f4363920d109e1f9c08040599eb6045c03180611c5213dc71a80651f2a24e41da88bf0b4a070406980d1125e232c293854f1e1236b4405856308c2061c2e9805912be248c19382b51f650166440806500c612846c284b712461fbc15a87b5066223c412181f500b1202e03180611c523efc65b84d5101633f48728cc1124524be45f81c1128a1c0445f8f5b022e24e403180611c52146c4c991a90fd61f0400c800d0246157449781bb038243dc67a897f13aa34d44e2492f917e169406980d118c224bc49149458aaa43dc4bf4939917e24e44d8806300ca36140e080611c52257c2944939800a240c2d280d301a224be19383131f6523f646388830aae3d4245fcfef0b4a034c0688615064e23f43048313000a01944b18d23117d23f630a921e9177070400c800d274a048a2d2d1710b4a182c4a245a5925e22ec49c85a518c21e3c47e493f8e02125c33a492fa2e218440dd893f12721a7c0e0894f125e43dc465850926a625224a7d1710c2224fc49c869f213d24e68b88615129d24d629089169263019403182e9052a4f8a447c1f71bb1169606a80d1126a52542c28935292e253ca4a8931111e15748b884970e02169427b90e3109e1f9c2ae8701038243dc67a892f284a24fa49ac8cb1272159c49a4939a2e218544a788cb101f1a74407488f911e3cfc4989495127245c430a894f292a232c34e806700c6526427b86c1109e046c3f3880f096e158c2508ceb05d1526648e9495a2e218544a781c100ce018424b851b29293cfe79f94978c2a45c279fcf3f05d152561f886110c160d9c49f8945240643dc4974f3f9e7e0b8c4a74f3fa92a213c3f38f3f111d525617190e3129d524e181830514055246181830513e5434e5fa912d16013cfe2ab811b1ea1340e681862482c739540b18ec29487291c2b78a429e6f06f43c58c5888bf30fc2b38c4a88b31164232845f21a5062e0c5943e9c7f28540a98b8e9aab02140458e3e8e67054c6aa4483a6d6169a217c6bb09e23a94347869707e9062e0d3860b03150276229841709061ccc04e442d86024a0a1facdf307e90d86216842e80fb0d8403e4e2d8dc2) (ReplayFast.packedGroup 6 0x2400282e71fde030c6958cd6800b002448b8563000a25744c24005800a002400082e7001a0a9c48b8563082626d4465400d800200241738009001a006400d840d2151006e0028009122e232c8af801980123fbc006800900ae006429089350002002437f89051309006600080090dfe241430680651ebe40aa006c00d0032232c0048569122d006600485210039003600080090dfe006400680591eb6048c2ae801a80b312fc02c4061877640ca02cc009122e3d84465405789ee3d6400482e70001007600080090dfe1b54345800100121bfc154801b0dd222ea004c00911b2007445b86a300b2045c19b401d803a015c0008059022e002446c806105c20dd445b40618002006402c800d0246157400488d90a221c14031806119ae006c714830d054e416428d828f116e38bc7f1405981aa0164004888301aa236486780010a22046c19892ef0a3622dc7dc88fc81ab002446c88cb045e035445b81c322190dd63518337a33a2322117c00911b2232c28b800125de22dc886884d0fe208ba198c06300c24d2a15ac4a319a508ce32184f2845f231c85e88c881ab000417080d48387232442690e5116e070618a8ff681ab26c41ba40c38062000202bc009219d00c63828342801300248ca8009000a015c481851121c2213c3f38031119600140e090f712a6030c02c8ecf1d8a2562061c55500021c0c0e08019001a045c09184bd0aba33d46ac40318012144400280571206161c2a7852d21c2215c3f180050062255c6a885630b1d015e004800100ca018c02b90470a22000418687210ac60b8419840578a520004031806105c238a201ec563263900c6031812d1e5e030c02b4009801200f446580d501a2160401881c2834318cc8e3403d807a151400488cb0342145c0eed27528b1068600488cb006226142b185670ba6077448640d3822e476204dd0171c3e07cc81f40678e0633d201ec00900ce149c0048067257200f4031806100320034091934a803700040e0800d00361bac1a1822f013501b60f88de680cf00f41da8019001a12fc0d08123072e104c15682a90886034c0338d5100c20fa46db406780c236ec22b806d00ce046c445406780ca01846d380631b22019c6d980010382003400d82b503b236bc1ce8337066a4aac3758dab0b1617746b7823303a5034e2218455007a068403180010032003409184130552110c0e081f5027e034c783445580ca018c09f8f04888700f40d08019001a048c20982a900ca01846c18eb303ea00040e080d31d6d104e033806307210e5e2e98374872b0c148ba437580020704032806305c236144af4327822e4bba108c12b03123f8a01ec009119600c401e852709ee06840e19459109e1f9c3fc8211121a0a362a785670a7908462e9880f03bb159c03380650f1e0c544ce86b721d5070e0e185671351070e49186a91d56045c4d48d6b0fca439418a86f68343002475640e98c7e332a069c66918c500f6004806300c2034c95c803d2695034e004891c807b232c06a80d100c24ae42c18f59054a03a47b680c32046242470f403180120076000806300c20b8467e86bb0a4e38a2004c00103821c140048d050002034c0688019001a157409192ef065249f2004c611003a006401884970ab61fbc28d859709ee00342ae812301aa101c01e80d106ea1514000801b03a60e2482c8c19034239140e188eb11ce002475541c3861606f48ed89c4834322ac44388a111164d6c45340318382000438286eb19ea19a4006801b03a600c20cdc4a5263504a609182ac81d30194031806126960a946d240c38002018c03083351eda4d2c15290231b3a0ad46ff405780c6018402b8d9c813733d40e9407587763f5a02cc1c10186003463d883121ee02c2004c06700c635cc26388dc8003016400486d300ea000430591948003016400486d3000201d4498830d09ee00142d281c10d8e215c42c87e30f6a4bec4cb8309013603a47678831119633ec4ac40e98c1601d204dc0750c164dfa03ac5a50622016400486d300ea0ba414a806500c6026c16f86bb1326273c35285a523361eb487286f70ade26a204dc0d301a20c9203ac69d001213dc2d2807504d60c0488c40758002002427b85a500ca018404d8da5037601d44cb83110b4901d603a85a50db20c24452925b1141026e02c80090da601940e0809b106213dc17482950b4a018c29386bb05be0c341808996817f1b9c33a409b800201d406980c300ca0184006801b051a074c6d2407580b2000400486d309ee00142d2861112d6258c36388590f6a01d4949937e80eb169402c80090da60014308896b09ee1b1c42c87b50002019403081cd1b4a09ac1998309125e3b3a019c7b525f5002602c806300c200cc0048035854a4d2a019c059006a00260048001006301940308da48013002401886710c2201ac2ad938a8013232c285800100c6018400440318002018c03080311ec600266dc934b1eda00248114031800a070406880c30032003401980310cde19c441888930b5e156c1ba80af0246233c65040318062000402c806500c2369401ac2a5119d00c60308db90002016401a8057027e01d401882a51dc901d6000805900ca22040fa8ff1054a3b5a02bc06500c64e8c7944035800200d40fa8fae806b050c0a2805900c600c41528ea0806700042d280d30186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x254e31b90c4929f0c14a274949805200540e949458822305a49ac011016124c614a82e120b24cb416b492f85c22ffa45fc8bf05b5248e2a48555154d24762a785551551245e1ef88a2921b054c85049098916126c06e4905a5222ee2481c25f266123ae00988ea91fb014415648f5a88212ba475c1cb055a012491448e78c8208f246ec2a9268a318245fc295058647ac09b4461917e11845fa48d9891a0372468c6930bfa13d245fc4610c662f3a45dc6e90b5d22de34e85470ace4572415c10502b91e4e2b7914280035044a2881310001088e31d82228f03155c2a48a488c0f040c16d4575863a037220ec3091e9d0e763ca92b6830f12ac3c840c3807a2d6c061818685db0c1418a8ff70ace054c8778870830f2fdc5198be9060a0a443548153094a22c43d188bb1009030e01e8bf716b6030c5f88291062a2fa43548567094a22ec7bd40c3830e00f45fb806916b615745fe85b505221aa406182ed0f4620142528be885db2ff445893c5029e07fc1008175160e0a9407040c397fa0c0c5838287106249f48f78be9015612940618bd4845f0bb491c4187807a2e645ad8bfd17ee18c418088bf17d10196186927c807b144420e8065007a1b1c427882b030e08bc363884d062a213c3d083051162054c8d3864910ae1f8c872860717c108be3d08305116e22c20c3c6c7109e1e8418293c51162054c148884d0f2e1a8c18a82b71a5e469c2328fe3030e161c45b83050d4608bca1e8b69073a18c410285750f261e02467c30b250d20ae363884f0d4628b418a8d2f234e1924467882b2679233ea4889f3045e4a1a415ceeb09260cdc512441d807a33e45038b55083a4b54093c63116b1019601e812700ca4c2425c882b11a213dc39085571dc618dc46781531795234645b88cf916222ae77787a2905713dc5168721144a115c28247218e021c82282c6371dc5049e01e8505024d1c8624985cb8ab616ba282c4b90d8e213c3d088b122c638fa093d45b167501a62ae803119ae33bc6958195031a21948648177289233b201ec03d2612049c01e80690d8e213487285050a5a0c548d3864905223f8c0928d2f0ac61b1c42b87e3109a439442781570b96181e18a8ff70a9e2da42ca8afd08fa3baa2e5c6a317de16d4325946117da128430384ee8a0b0c545f58ff717c5084631885ca80d300f40938b5510562d4c363854f109e01a41868b6924fa2b62034c82b16a61c842b38b50807b049c0348315042213dc01e421184220c5414886a31a5e1b1c2b1884f109a219498e90c9102e1e5c1c082b718ce15743818505066e2f4c9ab8ed315f207c414387111061141654b8c6f15461554389912d1a0a299a108c3150522144469791a70ac608443248865263a43246338bcf0aaa434c143927d1c2220c2034c12716aa1a74034830d24fa2b6453d935716b101a634e91b900d2158c19b90c91699055e5eb85670ade2f62093c065024e055c984945a82af4ebc5c88d2f0ace2e3a093c321114e019445588cf0aba161c14886a302c223445cb85110a0a18c48708d2f234e3f8c1088c9d109e119409385490f42055c9c848d1a8b613dc8c3870105d9233e2ae870105221a8c36d830100b2341405b8b97171e0fcc93085b5094a3194a30856319ba337a455d1df1725107e055855f02ed01965aa88a7167601944158b53083e2d42032cb3b16b218c4180869d1156019491c8c9d169a158c92348cb825a15bc83948c98ace461a463c1530a9a44fa45fc2910d522fdc2528549220622ee2da8bfc8f7323143dc931c80d313dc034803d807a46e20bcc55f02f122de8e98be2915715245a848a786220c5459d41b7836e082a452cc6d102522861008920912708045cb488b902a1ef4490441d940e15345a8441783e63e12208c41d1116105c2088e84911742342118e86800b001470a8411084635f220ece89213a10748474887a3ba0d02441cced0b5d0c3e18789d91c7117fe7be85fe9103002416f487b8d261a5ca37486ba8a20ab2217c0ef01650006000842e87eb00041fa481180023862407c00123ed1fbe0008e008f7300043dc47c3800250da3dfc00128611e56000911e8b7f00042df4791800223d23c6c00128991dae00091888ed30004a2b476380021e523b0c00124451b3600086cc8eab0004657427f800209fa394c0011dd109de000827685930004164472580024caa391c00118f91c6600090828e1700049ae45d38002352a2e3c001194916960008c908b1f0004435427b800209ea2c5c00122d115f6000910e8a83000488940dd80020372015c001005514f6411933a8a070c2419940bb81762a8a278d3f9142a0c2c57344c386e2289225cc301060a2852243c63927f5118631b863117a5115e2ab8555144911560dd8ed28887155c2a78a2a88270b0c982439d8d42128c64e86c1109e1f9ca3085c722a90e5e7a9867919390dd63238d10866f499466640638a22018a0bcc0ab208a05e41f98540866318e43188b04845f1524a1341c382a63b1466c9390836b46449999320821b191c055823a81ab1a8c94140d186061c62061c5b507ee1d543b487d90fbe323c17790f280cb0dc42aa83012271018e9328cde80b30c0c1808ae680af4d945fb401d8c7e448200dc4c70f7d006600081210369003608181368013043409b40059c0635e2000c0d10002) (ReplayFast.packedGroup 6 0x35435f810123a22f0a080c0d50202035435186c1109e1f9c0c286d70c6e2e8c05582c9096a32a41b3801d17790b262528bb4830b3b8c2a48bb482031a8c360884f0db21b6c932890719ee2e8c8e78b9681ab0b2436388590f6a03540808185082e0be413792fb0a064eea17cc0d50202061417c82c8882f1b1c4278a630c6a277217ccee51d3e265a164c0d5020206145028ad70c6a343c8ed41858202035435f82e9030a0b2435f82f923a22b8a17cc6bf23a20be418390ff139e476a17ccae10b6a48440dd8d23054e476c74f828f0d3a0be2164ca63060e18d48ed854914f9061608080d514f22b5c35f90ff23a22d12080c6bf05d20b2420b80d50592240418086c710ae1d3442787e70eb2083c70191db0c6218cc50789970236492ca16814d02d604040c2872b100d277620e89dc9203035416486bf05d2105c5a286311c0639548ed42c98d7e4744164453180be124489742c98592035435f82e90c8234e429886d90c622de4a058db48a63287c2988900943f1b1c42791cb102e16d4908844903760d9c0868d6f12030c048ed42c981aa1afc17489010d8e287c4278b450fce49246fb82c9022e0d9c1bc8d830979287e2da86310d7e1b1c908884f0376205c8e593b50892045c1b3947d16792756a1f895b276926be138895b02f5035677886a30d82213c3f386bf05d203544ea841710aa1f3450f8f050c6a253c35189ae9e0b3b145764a1f93be3bf43028a1e9dfb07644444417839a105a4eac0d50d7e017c30880d581aa275477e86a30d8221643da8dab28160cba77ec6a30d82213c3f38a1d1d8a2ec24eacef113a92bc66ae872911e5275635180d50d82213c3d08af10d7e0ba432089d51a73336c69c869107fe45349b849d581aa1afc1748a8f0d7e27543c7852d0963182c5e040d59de212c406a86a30d82213c40b8ed30c62253c77e91db0a9a4cda77ec9f1037a277a258c0d50d461afc17486c1109e205c76981bb082f4ed415382972452012443440d58d7e1a8c20b935303764dc4870828f109a18c4258830101a9105e35186bf0d82105c42788170fce3b4c0dd93b5022e3b4c7fd9336882f1afc17486a30b6a18c4360884f102e472c769844903760d9c9b8810d051e0a5c91481971dfa0c8435186c1109a1e5c18a82b7082e37aa69ccd3910613bf619b8a88924308043258920967b043459e4eef8c662ba2774c68b1ab10e5e1b5839691e306ec1b3810c827b04ec09e930f018a23c2772c309060e27ba4b0c5b912c1234634388d0861f0c04187403d8d7e00f2738c3011ce13b5e38094888ecf069c3b34ecf8e0a4e0200ec49300393b0e37193a89aab021c6aa4eb78dc222e2020c6e30082010c0bd458d8a8e1632654c54f19513ace35693e69a5b192c6964ead852a5042755c3011f051d9e00987668ffb152c3fe4e0984a238224e1c555138518ae2aa918a85930b246a8410d821a18ac8224ea180a221a2744d30f1ffa04e2742c30513dd2816502830b15ad39561828a049c970c041818af49c7f38fc50b830b15d138fe183830913e928065008af506162882500c3070612280271ac301060a285a43dc301060a2882344c68910f538be1bb92a69c331adc34a8e190e450e0e1ac8382896316d46b084b10e1d38661d386029c2b452ca1484f49c23151c2a98a489c07155c2a48a0a8a63153c5bc42f98d82213c3d083d705f20bdc298820115b9380627b85af257129569708a550ab2304a6e7c55d18f604140bb417986ce05e26e5ca5106162ca24fec303060a27f26ddc4a328c2213a6d5c301060a2872326c22d0c9925762ab895c9b4f155c2aa8a3c918f0c14463401b9f7e3eec7258fb51f6e006c7844d3190620ba46984c49a42e31224b5c64112d603821e9c4ef07a613d2614ceb31b963d1a4acc30112b12dae34f8b6a984330842b38c289b3b12948e04d91a5a24b024ffc303060a27fa5eccbd913be0c1c4ed4b7b8a122dea6c2c9e30c6627aa094c029004e00540e9812893a327441544d838aaa2cf26b7c54f0aaa2d7a6afd483067e065427a4d598d2e4e626a8c2a7055e04843914d4b832a06442764769818e031406483290ed1348e180830315ad333666685530ab22d7a687c5571409162636d858899fb4abc554855313c52e062ab855514712b8e5c08ae10c622b8a5c0c6350c722e02676d0fb24be2f0a66ec2a719ba0aa266fd2b125a53376a20940e90d70a5c4354cd9802a02b2666ca090aa2283252ad2e114a933062ab8555141126a62ab89a8997b2e7c2ac8a1c96d71a843518b6a982f025c60b4caf92d608da652c36b07153246a1f83fe98fb31f457c8633160931f631a863b17a50cc61988b010c6a2fd2637c0f124393196451834095e32bc49af8bc2982f046c7114bd986160c245324bd79c561bd2563cac713d60bb45604afd860a0c0c4ed49d58642502c84349cf8a922dc24e2c54f0a922c7a4c9cf2b1325041e0838122937712b44b948bb8dca22ea4dac645191526c62a78555182126a62aa89e2933b19149d949778d0e1a54346869311c2040c09b80d7032225da4c9c1eb04ae08da4c7c411152d26165fc8635160525fe48b80b692ef16f40f5942292e71aec7fa483d831a20f24b5d21d0471258e2be85bb0e4925862dd9126892b125424480dc92bb155451d495986062bc24abd1652779)) (q (ReplayFast.packedGroup 6 0x3ca470b8d8116263722722ce4503e630a275acacf18363a6603980049d1b01841dd83c51d3204bc2c8900f219a4edc4d64e399bf60edc6fe48bf869e22fa6cbc65d2805164e6cb8f1f0b2532a631f8ca89baf4cb445fc8bf0c2d3666382866b0685358e8d68f030679164e2c98d98912f1c0c44b4a6b91323a345e94a638bca2f424fbcde50b220edc6f148fb91f6375c1e3903291f70f241e18dd090371c0ca1f807f20b2031c062828b1d691dae79088fa8d7b0dbc5b0441385ce1bfc1a141c38ed6070c138901310d641643818f0f12b601fc17382ad018a0a2c29490971036082c1a08ca11cba0c3450189ef13ee1a8c3608fe11c7108563a98d490681070e53181c305ce14a484b8f970ed621ac82c8703041629ac31e860503da08541a088d50826358c35e8f7f111e29ec5518a9914ce08040968f26911f223c7c08dc903ea3ffa447d025111e3fc27bfc73515be17549a58f3f80a2041a10ac1c305ce14a484b876b20b236ec0e182e70a52425c39a870314d633d4145876b20b23e5c531886b041618f43028545042a17540288f3e9ccf372480a83bf2021085643581ed212e14a42f0869528f60ab456f81171efe3abc7c792dd1cce07cc6c082151bbd399e7f88e67042a407a757cad9160e1e3c5814a6b94c6070c1738529212e3e5c3b590590e06185c0618a6b0682104c7578e5b26953abe381834108260b9c29490970e6a1dac82c8adf0bf239547dc945294d7070c1738529212e3e5c3b5905914d636ec72dc2a100a204a41c34a6b83860b9c19a86690a52425c39a8c630a8a1dac43590590ea6198c0618f970416298c5358dbb855a0a649ea4a6b8c2e14a456f85f90bde1d1484b8f7d0e6a045c150810728a6012423a828516322dac7918a6b201a417410a8e9496d73abc0f983c5201929ae53b91f914d5298e72d876b20b221ac3818671068235240e1841305ce14a484b8735108e3e5c1058a63087241049a54a638c0a14a484b8735108e19c433390590bc216c434a82ad086e39746d28a7714d6298c5b58dbb0d81396e0e187030ce20d0420982e70a52425c7cb8e5b1f1a3ee6150934a9cb7070c17386170ed6416443587030ce20d046a486611f721a2c72d4fb983860b9c3b5905901863e5c435820b0e0619c41a08d490a52425c39a8847055a10dc7dc4fbb80a20e1a7dcc6711f5f39746d28fa194e229d478389da9e6b2bf45638f3514e1070e3b590590e060d0c19f82a7055e343c33486630ce2451c348868b0d2a21a468b86eb002a01240e194670c2e180c7cece550755070e18684f70a5214943048f6d0ab6102c7508411144a2d340e18bca9f2f1dac435928c8ed750fc3b54f8d90a611a41d886050251358e3028d629f13177c56f4f8795be030a79fc6bd020d1dae79f8f8705ce14a484b876b0e060d04209934a9e2f3c5c83f44418c821c0c061917f088208e47c48adf0bea3baa7c4c1db24251dae79f82e702d23e1c9778287066a14a484b876b00224f523b5d0970a524d2c09c813b021e009ca2080d90c0a175c35e876a9e7f3e1c79f838e9f0f0a941518f3f19de337430785291c5119ae249866b10c64c941ef4f7d9efa37627c2c4390701370e9d38dc328293e0e02781ab0d3220442dd81d29eff2a648fc8aa49efb40d41e2903c9ef7177c7af4e619fda398410a901a9edb39541d84ac7958e2a0a7b1cf631bae0ef46e94f6387820f2481b4f6183b22f4247dd06911f53d1e7a38dd89af70924128824f20b501860308d7a9ebf4d641c34f5b889e10227acd1b123660cf27a8c027002a048a63ccc7903ea3d1e81a83bb20713cfe74482951bed22fe14a86b905ae0c7414a86b9117d3cf62fa8ade9b8f31b489d94529b8717e463647618ec20d540e483869aff37146e383b71b8535ee6bd8dd69a07340c7694d7b9ba20edc6e94441870244742208b7c80c301841e283bf2061018603090369af335e46bf83b71af523ee47d8a989e53377c71086231c2d37561d88ade9b7b36f46ea4f1f878a0eec79e4f1b80a2014c157416985c205a278ac72d0e260edc38b4f13985a15bc61f4ea19fa63a8480e8df09e1f256ca1f82ae9e1b0b9c82c82950d6a0c6c18e8e97117d3c2655883f715853c1e2ab811b1e0b0dbc90589269de304b45bf4ee58aae15245274ea1a1160edc6f64e5581b6493a6fbc2a70552013c8914d838bfa0b6a0e1c3050385349e2518d2719a535be2088bd29a83054c4694d399bee0734687cea1055d33fe2f88f0087970e4c1e5452f8a5e2a9a50bcc6b22664322474c63111d1273e4e78b9b0a9a285a67bc54913c9336640b91cb08924c8c3124ca9892631fc92249e793ce153455d46cd9a8216fc3664bad8d3e1a845d64a0d941a15345b74b498602395259ec5550a9e304a56bc8170fce172433e84ba82f33fec2ce811702f129e6048808d0475287e7fd859d022e0d9c67f44178aae105a4e8c81b13a123c62da8d6111e23b4a502c64b267527763198b9e939f15642a58a18932f1a5414c82970bc20de41bf802a920f153c9b149019866153452847c384e211b411e44178a92286217cccd905090b260e287c2830b19c4a23823c82030ba46fb40d58a220354080945b1691040677881010d461b0442787e701aa28847628bb4820304048b18301020303540808e4b0d7e474467681848203) (q (ReplayFast.packedGroup 6 0x31a42c985f91d5e23d43358da11ae630a47118ec90bca025c5e848f5994240ec512939d1451164e28785911b723f3c63c8592912f13b41d6802702ba4d2c2878e25212a19ae2888a328be70f1c84a45ed80c2019c45f83810e0a0d0414f816905ce0b8430b85f3038a072c320889711aa17b42fa81871e2a030a2f9c2e705c2030c0309237117e19ac17389f71fa21c141a094410ae613dc30b8067053e0a941c081bb23ba17cc2d584d30b2223d4039873e91eb3c8c4f489eb268e27922f9c9f71fa217cc267813e8cd70b9c30b806700c20a7c45f8705068205a433581c50396225c88b88f4912f12748bf896a8cd7018445f870506820a9433582e705c2225a6b8c1c91a5b16e40c34c8b95fa2624632cd8523b527de36f8c64935b067c1264989954a16444f648f59dd617b40c345f38dd21b8c2f988d4917f0b9c45f852d26121cd4381856119e923a61fb8d2c917f018415282e70e060d0429693090e6a19ac2b08d048cd7510432e46598d8e215c3a6814a8b2335cc84a83bb1c9e16422c9c36b13c5061e3678187005504fe2c9873f027e16422fcca671b9218ec54b45919d7a0eec75f439da3b627b2030c0670bf201841ce82330c861a3c342868d0d2221ac2f082ad06fe048c0818e15016e45fc120439d80c217e41ce870500ce18f42c882ad0d2e1a44345869505323f4467a85e111aa165ca0983410ae613d22c8c63d0e0a41042f086930d1a1a1c2dd8fd119ea23542cb888506824ab427a439d80c217e438282e100ce181431e85ff0bc24104156868b1ab2504c1e8867480c317e417382e110d6018487b84930d22489c30b80c3055a17d432c8f15090a396a030c86b0bf219ac03082ad0d2e1a44345869505323f4417386170e0a0b840338341042a15cc1ce86e91b2e134c2d5439d9fa2322c46a859724f501862fc866b05ce185c170806710d6030c2f182a109ee0e0438281690682085472a928d22fe04a420390191fa20e7433a86e90b56134c2bc80610652031ca22859113ee3a347764591870222fa1ced0190186185c1c085ed0bea0e7403080490b220e0406188bf9e463e847768d708cd70b84033866b055a1a2c6ac8299070221ac2fc816905ce185c2fa85fb1c32015438283410ae647c42bc8329018e4a3405941bf9c0e41dc80681bf20b919ae1c082e705c2019c30b86b70cd61a3c38986ef0e22340479181f10bf61c22335c5f90e0a19ac37493a08cd70b9c2fc886b05c24e6c6a4866b111e225e28780c28cd73c8c2fc8c8b0a8a0b9c435928d18322bf477189ed159e2b0c53b8ab115aa025c1fb88e88bf30b9c2fc866b0a5a4c2443587350e06190c37582e70a5a05a417080670c0a17fc2f08379117e0dfc21c8723005619d4156810309da35dc1a045ff8d261a5434385bb12c20ab42ff8d008cd71c0c1708067112e0ab434582e70bf214b46ac86910cd622fe31f8ccb0872504c33a48978e0619ac3b5c05102461b5601383868cd70d04173852d26120b8443582150e6a17e431f8ccb0c7e223c39a8617018619ac79e86748cd715140ed9013238a397479a45f985ce14b417385f9055a0a6498492690cbb15cc9a545f98e060b9c296834105c221ac10a82e72612410495680671c2e25840e1c63d0bc106ae82c832880cf019c0e1895b235e01fc138801101e6507ca40834080cf06ac294860f00ce070c0d5852905ce3c6c2928381070e00c49a1835507bd06ae03381c30bf206aa30ec55f070117e638182e70daa183c342857fa6860e020d5c1ab0386017c0338703212e0e0439a91788357019c0e1855f00be0e02033c0670e0606ac29482e70c1214940188cd71e1a19ac0ef819523c63f6a033c7030356070c2fc87b91e421cd43758669067a1874033860923223db2033c61d0e0617e40d581c30f723c8439a86eb0cd20cf468280670afe1dac8c9865c8ed7187438185f90356070c3dc8f210e6a1bac334833d0afe34140338121117e19764a48f9c8c3b1c0c2fc81ab03861ee479087350dd619a419e830d108e3414033857f15be187430491910daa362434592550ed5187656f8dd7018517e62bf87030356070c17082e700be185c84b87350dd6341442386690cba18fc4a480c315be17ec1d58f7d08ea395458c8f1703ea3c8c30e457f8e0606ac0e1832b20b2519c84b805f0e6a1bac42386690cba18fc06180e795be185c2f185fb111e3df4791900d1c0e431c83b89ad04a2039c2bf41ab8386157429281ab038612be307805e835723d40e1855d1e421c0c0d5919305521a2c36a80c3112e3dba0d5c8f51312070c2ae86e30e06047c090834319de19c44a481d3095e06ac6dd85f9075d36ee2bd8adf02ae3efa47ac9890dc60b9c14f86171b76377c56f85ef0bf217d434c8c6d1dd623d26ddc2e10386157c2ae8b63027626241528f2126952626a3390590386157479087031312030c7408342931341640e1855d1e4226246dd4e17911e29d67918fce859b1a5434586970dc60b341a04989a8ce185c0b4905903861b8c08f878d054229d40618adf0bf231b44c44a7582e2404c08b855d1e42157c2a287030cc219c41a093250186471472e8b1314e23c1453a4ddf85ce0b840614d7fa36a0d022c8c9f7025e07d41df859093ef35fc0f889f69b932a5c5338aa513c215646c0c30b1dc52c4e0398e071bbe) (ReplayFast.packedGroup 6 0x13d41188176800b02f4002801d00c3157c074401d800a0b9c02f8381003a00140b4806700c2039e2ae867302222192030c01d05c20b9c002852d2612018415282830cd238349bd817280c3007417082e700ce14b4984828b0506018415680c30d2e1a2c32a8d5910923df46dc8b6b14e901861508067000a0b9c296801d02d20b8414382830242047c30b86710f1a1e440c380c315be17ec10489b8803b0014030801c81bf1444552406185ce017a00ec38105c2001400e82e700ce14b49cd870500c215742d584cd09aa4f740ca84d3271a05a4418876911de185c6cb91dd1a8a1e34136406185ce001400e8d530a590076381834105ce1c0c00e8617000a3b3c98482e1065601842fa86751dd61ba406180e7054a51048ee817480c30b9c1708f86803b001400e939b271a127441890c323ba00449428dce803b1c0c1a0801d000a0b9c03388470c2e198433380610bf611742f780f101be0a7c15286cf2901037e17393091c2d0186381800505c2019c1668061054a46cc8eb8ea5209208c421e817280c30b9c98482e106560ab421b823d238a030c0df8b131e45007617382e100ce119c9e386170d6e101c20280272705001617382e100ce018419c8335000a1a3c34286e3016e037c094813f003a50a421592ea803b1a3437085e107b60074296413f816e452c30c80c3027e4f4ca14847304f104fe3388f148253452c9c180272485037e97980270815027e12b8654809b06f4583400580c205a417382e100ce001414f82a507b601340e881c90bbe34b4338809f04660a14296930907e6341c56f825d269608c46508a2f140e1e3c519409f80c20b9c0338169000a0a7c02681c903a234b433885d70bbe073417083db054a06ec135809f09ee3d74579813f0bf2037c5178a071d8e28ca06fc0df0d8e2f5460b8b0681bf213c42a87850ef207e4094866b0616025c06f41299606076456c409f80c2019c0b48671013e169c088c5790aee162a04fc005009a01842ee856118c5013603082e1000a46c4152829f05ce019c30b82870cd2198c6659441013e43dc2969309009a1a4c8eb84e32695027e14394410cc619c430b86b723620f6c04f88970c06030c27b83850a8a5104a1d815d0b22322c74c8a39147a27d451f935b1411027e026869309be475a026c6b70d3217bc9c1400580c20b9c1708067009a00141568111046614b404f411185ce019c1708061066a013400282ad0d2e1a2c14b8339042a05f4296819d0bb6218c63185450b2e04441b384f70c0a0a1c33188af04aa4b7c1ce90950a5e0fe434e86c110aa1f1c22c838d09b60f340948a0688b313d409285fe873b0e742fc8c7d032617b47228459145e1e3c503439d80e60e74873852e8bff4254297865907f3297c53083f9142514be57e8c6513d9067634a81c282fb01841708005055a013404f8066825328a45128f2513e5027e3458d5905321814094835318ba029406c813523e10016026806106720b9c1708067022e21ac10a8005046614b49848605025217fc1b38f3f0d3636e40f9809f158627b43ad8ac8813f49bc36090d7109d0016030833505ce0ce4026817d09ee4104170886b042a045c3028287050619a4338866319ea0a2c77c85e10a8a02cc41585b12876001404f85f918fa064c2f6819d08b32fec5ad8be90d5a0764474419d8d3a1b0442788550fce1f340ce8a0523762d420cec9ff23b5027e27b807315fa06741ce809f23b63f0c220cf0915a90e7657e819d013e476c18a8a84800b1784a1d84f7000a06741ce8c1d16ce307c1fcc1d91b790e7634e8c76833b2bf45568aaf14d22ac431a852e832717e45a68bd50f1e2f420bec04d00ce018482082e10253181433485ff0bc10136030833502d20b9c17080670c2e178c35b8287050619a4338866319960a2c2a28129055a1a5c34a8299052e095406186550c0638641d4858b02fa110487b852d261204448a58db9032601346508cdf0739064e82f8f7d1af62dac5639009033a4d2c038819307f2218422c845321b51106059838100a90e760398afd073904a603082e70cc619c4143861700ce1adc0b482e1054222fc32e90f70a5a21aca25812908821a4c3ca860300920ea4a0c41f39f1e07cc7cf48f5a16e0f1485848bfa8a21d4a32ec06105ce0a2c14380b3054219a466585450cc619c430b806705c2197427b8381112e030c150812908160b9c39f8c1900e62bf48ed8eb513da3c1c56a48978bde3d7232ec2a10d6e1104349860309bf158426f85a688831adc8a48d00816b014c7af406180c20b8422081d1039a02d436f834113ee46d4056425d954a2a6c7a08a9c816b110405a82e700ce05a4030829f03a20724696870305c20a9411993090bbe14b42ee81cd0682097446a82671aee268405682851a0e481c62d84ec84bb1c0c1a08d890a5a11f40ed8db90cba009c6348d4b23ca328412e8a2b146622dc514425d99423d1c63c825d131222dc4f24441817a0b9c3818341016a43dc984852d0c2e018415282e10cba00940088441288117b65fc8b590f1e2ff22c9c5931c720eec1e290b28b2742bc6fc83bf215902d6033816900c20a7c2f681d10392073405a89f71a5a0b8445f8705068246cc15282e70bbe17742c993db11a919ae7b08b4c8b271c144cf89f7068219842468fd10b3e225c1188573004e)))) (q (q (ReplayFast.packedGroup 6 0xbbc31445ed8bda476a4b5d215244125167ab8c3c921719d424886168bdb17b494149018d460a4489b48fb86063a1247ac1bd23c123be308800091d30ba469c48d783da3624828453d8b6a424429e48d1a60a49f245fc337161522be2ab8cf687f30fe48924897885e202433a44f995662b2427c8ab890d32b1419b8aa890c318ec31a859d1815206e70889008f8f0dc460a47ab86020c1451147958a9a33523c8d1330b5519de1359204847f062c33b807a80af08fc02b43cd879a315239fce4f1d79173e2e78d1f0b66315a391c50b18951b3e296930926951af615083828d5b00ac3ca810309dd1a7e34d869f12b91a6e6998c9c8d173b34765467790760b5a335c0ad01de135232ec311139d19660ca82588bff1eac3b845f98a92155460445f58cee47822f3c5b30bcd17762ab85dc8bdb1a7c3518b7a8bbb15244fc45618a9e152461a44c58a22129476f42bb857615ac26245418c6e1b72297c3111685137e31b8639161913564d08ed6899b1bcc325909110e1130e7c98c06896713dc276909684db18dc31c8ae8846708cc1368af6878b36e47d88feb1f3e3f647e78cc70776382205fc0bf088909b6119826c80eb1cfc77683c500e912be5fe8bd507ee2fa224cc37121561302243c55524e5119e0558377291d11666d781431e1510f674f8e571f1e08647d844139f9e3f941e28db887170c0c1c54215842a2e721fec4c314590fe624c85ae87c30f842d7419d87fa0fe40ce43fda15a37e41e090b087f30f1c1dc8dfa879b080459943a7a3f60e9c85783bd21590e9e1dc83c321650e761ce817a874b302492d8c06837f36b40df8fb4873b02c406291a487170c0457b43858ede0e2c7a987c109650be633b886c85071aa437a947710e509fe18a8b3e84f309e41de83c91c2509e670e83c1219909b61848a0284bb121c5e7863b1601095696d8236847f0dac1b78c1a84670c2c1838a22842b0c4c66641f9989e15a461741bf87763eda0d5c8f51bfd06766ff83bb2169064e252890a82d3149c2bd88d7214d039e3738176813f1a2c34b927880cf1a4400ed43f12b60ab2000c81b0001001686a8234800302f400084af000a00746779059264e027c3818001003a4bbc08f80670d760a549939059000a039c7cd834f1f06134416d40e780ce007435d870300024bbc08f8295264e416400281d3069e3e0c30b82db09c64af43318342813f00840e9403787fa00da00ec001000a019c04f87b90062335c07391e30af2219400e83de81cf0004033809f000a23140738030813f027c86e860f000a33bc04f8691000a43741538d6d0d0a1a3c4a4860900ce104c9838e550429027e0028cef000212bc0b4809f002e2524000800503260aa400c81ad02423d7c4d2828300ce1c0c0dd86710cc619a419f91091c1a102c19481950356030c7cd84f7033a29ac2088567179506ae0d58f9b26123dba0d5cf5d1d41064e04f80050002005c15189490e46012c0d58703032506ae381858b283a0cfa0cecbe117d642ec5e6409f802e00040028067055e0a9c6a881210d2e1a2c14b82550e060a0c145809f035606741d283a706b6505c19f8c5b032a31cc0c691f1218614b48848849016206fc0d9898f1ade400c0de8b55111a2faa0dfcfb51e4606fc1b78411161d06fe1b78945037e076473041bf88221af20d5c70304f2064e72a833e800302f40008705000a0d0c0c980010e0a0014033833f063a1aec14a932725de416475681071bee007c16d8f030b72234412e857704fd064e0008705000a0d0c0008705037e06ac0e88067000a0a1c00b833f21ee08cc6b88d2b000a0aa40e8806700020a1c0918027208207e4217840d01b215e420383ad09da366475081928467001414381f905460e3a0fccdf729060a6409a41bf850e00040d580050e0a0cfc66e82a31a56520c1c741ab80ce00140008287002e1c1419f90f70506103415782a70356395434b868b1abe06744348015042a181406181bf00e636b20dfcf231f69000600283ff000105f637186e1016e4f4c7ad4001800a019c00086b302fa4bbc993829528a2041c6fb8ee719fe0b6a0bec00102fa001467781bf0826019c359860f19ba1a5c3048565051619c41198279042a452c17c41bf9e363dec6874001800a019c0df905925de4c9c0fc81cd1b52185c35d823f000107e603381bf264e4bbc00281f884bb0a5466e41bf800a1c0c1a1826d02fa00141438017037e341c12e82af05520f6c0ce83398ce20a1212ec1bf050e05f413692c704ba013c3388d071ef60a1212ec287037e09b400b817d0c7e00141538695033a178430b41bf850e005c381826d000a019c1d4858b2906097415481bf067d09760028287002e09b403386b702fa4b1c12e8067074e0ea41438017054e0674338941884db0014381826d06850b362ef861684f30a1c3818d5f0b1509b600280670e0614b419f8d4b1a5509761518cdd054615047c18699020614b44b0423f852a041c6fb8d82846739549834215850e1c0c2c583ad1abd07e614a86bb0a5a37dc66e8961020d000614a852d000106fe0ca852d23e105f60b4856102f9067678d823e832710440c9417d8cd2332a0b4c703000a0d0a09fc13f11f607d46f883c31bd904fe09f8169078e0f2483a41699bce0f0c6f1413f9e2e37a200ed14b0dc61a14347859b23aa) (q (ReplayFast.packedGroup 6 0x145c3dd8aa6842b215c3f188550f9a1b5c2d9933b0c923bac23e859484232d7c3c78c108067171420c81bb007a0e7c32e82111c7e09b42f68ccd042a2e748db858910b200cc586426d8b8a00f413643a5883206ec7708a5484231714563803d073e0e94108841903763b8c92d845c842300f41cf863909be27d41088efa874b10640dd86d924b60e9232ec9e319fa29a44ff8d80807b197420c86bf037618dc92d91b7109e205c2e8836d007a0ba43058321168e3eca395c569148119761cf865c8cef182c620817f18991976000860b0c6e10640dd91b724b6213487292cb14a628440e08a4a873f0e7c06a426d9c7e09b46518ada8b834b5451d43a596220c2c51d439f80020e7c20c81bb0b82182c34e925b074a3d5c51d45c18002125c2fa8c18873f03541cf86a30c6e10640dd86c3109e205c1a445599a42399440a439f8002106430581bb0d3a18dc1cf925b0b6a2e1220cc03f021210642ac91df173d15662e08109083200fc5c085588b8300fc06a82950b82106408486d90c5e1b5c3198c1914b646dc156884f10b2045c3ac87b50a0619dc0b545c1883200fc0848cbd178618cc2accdab1dc5106601f841900c638d212ac255117112ee1b884ba8833106401f8ee3139e197494544198c62106401f8ea31745141639580fe898706f41104419807e14142a585590c6e46dc42788171b4e130c32e89110832473422b860b1495130e9c48da688bb30442a98a3a8843045c56b42c980260b221cdc2951dd10ca601389ba837317040dc4151a29602dc23a8d4d0dbe1b8c0ca858509a6054214bd125008a1a441cd425f860a463a108c21104be130c2b38b2884bf137c31b85671615084631c84c30ace10820bfc5170f7501967758649042100fe000803f0c821c0c14380650cea125c6d4901301c20a1c38186410002416433a80f1091611741f683e910d20a5c156817102da341493e86210e2249c412f832918b6352c5ba817e90d3404c07880af00264a323ddc7bb247a22da3cec64912f10a5e14b928c8c53182c52c45f59dd60196324806521d117b62fa9282866f15541b88d9b066d00fe82c803e88434aa46078dcb0f3900fe000860b007d1006096840086930dc42e842bb871a13b201fc3490d3a042401f88690a2e0aec48e91b7109e2da419b8a688577042448e89a9060629c201fc511069200fc8db884f24ca205c15d89b116d22c4215dcd8d160100fe1a481091b221a7401f85ed13120c0c3c78ae0807f46dc42b87e3109a1e5c42787e700020ed40849225117e130c7fd803f05764bfc3148275188d0d2600b800111f6157424b81df0ac646e4186939b05160a6c0c7858b08e202dc334938c85771b5c15d88b71e8210841a448e993fe257245fc6c1109e1f9c2ce84c30c7222fa1cbc5550a1a0e5a072c13111c10276072809c84ab012412a4861972e1e4c5f347cb8f963bbc57a479d8c763b8a3c8c0db0f3904be09789f71b890556349868d02a91aae49a898a8537157447641b9853606e21f0c3e507c103ce079823c8d3709fc4538393168d10d6128897c82131afc8e886bf02120a5419c8611000223a2084c339055a23bc30286bf0c2223ac06a8f510246042434d8339055a23ac43088ef01aa048c081810910d648a43228605132618444ad8f51022e1afc21a88030d1a1a1c0ed90f705be14b4186917f12e612141d7826b15be12e43554435a36e213c3f3811706ce10ec21a8791167d218619c82ad0c8a23aca28825524511e4638090f720c20f7c33a425584aa5114063820c8d3713dc4b990968887146c767433986721afc8e843398c0a184428886bf0f22070c2dd86870d262abc57e869b0886285c296896112e62c3c4ad81230092318416392430672223a221c6c710b21ed435f87910d36070c2dd8aaf15fa416429483af161e256c4bb872108862b7c5358671111e15ec16080731631110e34e894f08863b8c4c288610c6a192c9b68ae690c3466c5cb469b95fa41644a786bf0d8e213c3f3869d0d36218463e836b1456045c7fd8b0b0c6a302a44bc0b31342225a3c8cb2b15fa416435f8b1306f20dfc5878123021225cc3c8852c96271afc589486190c21674585863316492cae57e86bf008e0d9c29490970e6a2cac587811721ee1b1c42787e7167f49bc25e4b2b8d7e4164589d04127691e46380855b06fe18f4249866b0f22112a557c51115fa41644a78aaf115e476a557d05928b62aba587cafd20b21afc9da4b038a1a167256dc6370c722b6a4ffc6370c7229a24d4c69d236e4a0c427895d250e18dc53445018a024b8a4aeca710c762aaa47dcafd01aa2b1c60c88fb12ba26a43c78cc091f71a7494189ff11f52c063c78ada95fb23bc06a49ff95fa1e3c4ff4ac78c1600020bdc17502f6012c1ce4ab3985a30fc62a937318352abe5328635152529d65958631165129ae3308ade88031a84200488b8402222a355c6ab175a46745c743f987f2256a2e1c0210046170a51ec49107e128e60cb861707ce4f42516c197040608e2515d2ef276928164f68ab1012e29da4fbc12f1ba607c46f249f386124e1a4f5cc1b187e0fdc62a421b860e086c9a792fa9117222c76949b9974a2f241fb8bb6931f0b2401542ef8ff2472c3bd82ef261926261818b2e8c9b012c32646298c522de2434c51110d118a619b8b5e85df) (ReplayFast.packedGroup 6 0x26a423e88470a8a44ac34c85b1030a36945ec8f2311d20f2c189915114fd06166d28bd91e4623a449a923922a22af42b78ab4828b256c15086410362149440c818503b605120d8c2a113f61b4c0c2c641030a20620a2c6710479026e0a2809b055a055c000829902720c8445382e90da605020abc64101e505060a087648137000417486fb028a3414401930f12b606c49a1861d106205c479085250af6055c11a809b142106c60a2930f00020ba440186d313fe21ac0f6876b12b600044fd8a11114e0c8422c81f31bfd051612e81b11006000417486d502721b4c02385228283361c0a281411b2909760d8880300020ba42bf81b110061daa0d8c00105d21b4c401800105d209749a184eb141a0ab414c81b1027228442418f210b05120e9d2855d0905283612e84eb00020ba49a18803261e06cc5088a0d1e42160c00081af1b164a24453900a8b070004447816f0e36160c0ab809a942329ec54c8f23025a13fc79d4a0d84ba157400082e9274a120e333846e84bb000412e8321114e120c7908fc689070ab414c81390a4601fc568848284bb200c12e89ff9e4215ec0ab8fe884bb21ac0f6895b000243dc22b825d13fe278453d948d150d27fe0008da50ce205bc38d85850b4d08d60d78d8b046913ae4ad819700fe0ab406284ea93f71bf487c46d580221b52203c773080d181e3038a8e81e7065c079807e873b0ebc00a839d02e923060638b1684ff0c8413f481995be1b2ca21427f833a4eec5a3827f0726046c2878ef69007000430782e88d2b33c40e686951005148e460934a861f29ec543830f15310b2e165852305e62062124c05d049127de892818b0df20b5a072d193009e0724072872493eb333c94b823893df416400089e78b5a0b524ddcb9913762f524e7ca9515a629dc7608ad4937728cc58389b184de088a4d4c71b0ce237524c9c1cd18c11a1e35a800c82ab1a1c0aa4249833e092478c472b8e7e35cc1db816382c63d521e5ca9107962a2a072c6930d1a16ec07247198ace1caa072c6bb0e32039401548fb99f645f47fd47d18d7623ea3b3c63d0fa21d9c0f54115853a04523fec5b70ff9262e8b58ffa904312947f38821220a0d9ca3c458d86ce16324c4c56717c50dfe1bc837f0e31261635d829520b200043828d630a360b6c3dc8df692fb069c32e4977952a0c244f648698d7221a22d6c7030c16358a16ac92919de0b5400082950d760b5c18d890905b61c0c82c93e9264e074c4a481ad12ee16b4205897d07be0d0a4bec29512be2bcc27183f092ef1c0c2af863f279924a614a86bb1bee0b6a479c3110ace07040a9892885573574479836707e610ca006c2950556464c00681c518c125ce2a785491575257665f917d0a010606932880d030124d635286a7156d24762b486a71a1248e2488cf911029181e1b78a8685570a544858607055651049e091ad1d2e0b6406b813692170a5463091930242047c1a793c08c0f5144006c00d1e02181c9e0400d85b20b5c613800c89a301fc6338dcc8433388c76682191db10b5618e813305a90b3e26882ce91f70a747f948f58ee6102a476cba70ded236618e833e919f313c2a88c1c89774d2425d48bf8b8a0dc49e7467780024bbc38287b90a3619da45bc0f711b1028624e863f014231fa434d25702064f0208ac4ad02291efe07a844e8d5715740188cd7045a47240bb4677852a157408f8d0b278119768408f030ce90df6054837d291d17d635d8295054e07148c98f511bee1efc2e0d1ad05b50b7674b82dc8b13047c5784517a2fe4a8c16b44f38d22336a226c00f00460e1c22644df81ae036432d43e98cde3ac219bc0e901a9029e2af80a71de503a600086bf00661c0c074855d26f2125c34e88651c021b04427884d102e1f9c3f8839f007e06ec7698336873f000424b863f21ee09f463f40e98a221afc2e2803301d200fc0dd870300021a748db9353109a43941cf82870c820fa431b94390f76304a1f4c5c50d7e00cc0748703000200fc0dd869d26a60e7c1438641236e2134872884f102e348433b439fa36e213c40b869d26a62cf42e28c191a423b8c30583e881d31c0c000855f092218fc074910b1a1615943b484df052e1cd41ff8527074a0f7430583e5288225241cf9407279244cc8ad44df8d220ab441280bc866f0cdc5b28c01217a302a01ac0351c511176055864700021c1487c8ec3254d0fa61818b34874b0f941f48d5c873f1c0c31f8e55066a31cc485426d85361aac8d242158c7223d20e0c1531f4d00ce01980d480cb192466c403d8c8e0a1c2488064806700f40198001092217d20bfd2f512f100f68db884d21ca213c3d085c502fe085401e92d5119e18c45718a7503822c9210ac03302fe18fc8db884f09e60c147a786310c723504592417fa36e2134872884f0f42085401e8b6913f627e40e089ee807b30dc0bf935f0079085601980010c7e1afc2e2855b09e6182c51c80bc807b28342a9803c8423279c2a992be82ff05fc2a3854d13f505fe58f855313f100f62a38a0a8067035420c81bb00661b6492d86db0b8a000401e91b7109e182c2e040338b8a10640dd839f00660e942f640338002182c2e2839f007a00cc8db884d21ca09b431782870e0608440bf85170e060a1c8db884d21ca18bc10a87bb181105fe0bf8b5c84db18bc55482870e06))) (q (ReplayFast.packedGroup 6 0x188c17f8537188501ae6298c570c6201ac143864104461f5c4178c8f0c4a07fc32482391dd6025430b8491092e30744e588cf0851088e2da8031170e0a44354868b100901ae0188b8700d6297c59b811b1886054c4ba8c9f1e6101ae59b8303044600042ae806b0462045c59b82230c1a30742aa863b000213dc28d82b5185d08c60188b870446183460e80010aba31ec0ba80ed0462148c27b851b185e315c3fa8c428447313c59b8031170e223462b40e19a263fda018c0e113a64bbc170905904461c144c286ab19ae00c446c8d63174e2cdc186831b116e19dc306830310ca18bc60e856328a9088e3818c4f064e310c6b587e521ca159c82c80e125de047c17089d327d20cfc1ff830d11da258c4f740e183f241640dd82e101c2307452f8b370e06088c135834283f30b8467740e185c2317c18d831d0352315c52f89d30c7e12540708b37040207e446a83351886479448a41f998ae2cdc1008a5f13a62684639858f08e61c7419d855b1886479462785671ed1038618e89d3063612541868a5f1a7a0384775858f1d2e0cec17089d1039a32e487b8f7705aa07e219dc153188506a6170905903524a7c8bf833a8d171294621413b862204ea306c001091e0e7c432400d85c61ad4000868b0c1a0032345d45d000118862f086e10d3116ee1ab8337281516561898a7a8a730ed42f08a6b0b7622121dfc611236e31f448f42f5981a0dac5f4424b8aa6165210cc2190d1507c60f8824b1b6e0ef46dc424b877e0f047f241f19fae36cc1e48fd883d3005401480f503e207a417a87090d1a1a1436f8015004e00a41f9914b0e521d1c78a91d50ce2198445187390c0618642f28341168d07a636f86e11a921d4c0f48619016e481c06b8265133e1ce433a84930b02092a17aca0d016d07c64ff801501ea009c01489c3018618240f6870914222d5453d8b5916ae18c432586a50e72198c96793ad0e22469438681f10c420bd468d8d030a722d42508c01501ea0c5430c8a0d80020c8207ac27100f6032407a91b502f9270e3078be900be28cc0a989c293ff000406a49c38d1a1b7c9cb83e300f618144d049a980022cea49ac56f0a0523ee2b38d18900744048ff4765a7c22252395c1cd0211140e3958bdb0a06192c5ee45038e560004401830d06421d9428190e90d0e2f7a2acc64b0c621562401c8030e561d9428186870c2d200e2818001171a2a643958bdb169e076418988d7204d1d962818001171a2a643958bdb0eca264c46b8b4f03b20c4c19090268ecb2bec3b28001171a2a643958bdb25f61ec4307885110051d9600087648a0700045c6872b26322a6404d82e317be1b0c42c87b511f604240e68afb04de140c02f8a2691f71cac04d82e30c2d2066171809a900748fc5ef47d9862a09d23d2c3150f491d961888b8c8e5718245ef91b710b21ed4000919b17191b9673393d707920ef46e246c98c6648aa34dc59f1ce5195e1888b988b470c545724583950e41544f0457f80020ba21f1c6110c7a14942f083e308da19d2292c73b0e8619d2275cbfb0c962ff2001c6bb0005121e3729434890750fc2754459860e4a8221ec65f22cd108e32b860287fb0ffc152817487970234049844a878b310c5bb81d915850e9e318913923da1dbc1b381bb0fb204321cec1bb27690c7e28d931c861f0c043b7427f82a632ea11ac1bd1509086e19080b680cb124c380855b0c7e019433a40df81be07ce55291b710b21ed4000919b150d037e307823501be1034364821b13c2046c75c81f30c12003210dc235081a2a6406f84a309ee1bf43078a9f19a209fc10d8a6701be13dc1958307090e2a5c1888493219218fc32c8fb284ff1bf47588aa313862a5a11aca9d00022a1c11a811723260c8412ec3111f6508d628588fb153507ce53d93551531037e39080df0c1e07ca06fc0df1f79086e0008a8683e73c8c1c08fb483631aec2c2414588b23f1a09dc26f0435026e00082e90c12000404d8691003a0c8405b83f30c321a6c3a3409b80020ba4369809b00020ba40a2934310060e04152829f287e07cc40c81b116c63c8409d934a83e700044018321114e026c174814526860e0414f943f1b121b2ca2184831e420c3c8588dff205e42d40fa90710c9a19c43318e93216e42e42118a62830b3f3c7ec83bb1b71051600082e90da6026c152943f1006051436a81f2828b026c152829f287e000417481451e42061440c93a704fd061645383211f8d051604d82a5287e000440190f7030a229c1908235046204ec062921d028a439c9fe4235914e0c840a04145a16234a41fe409b813600041748803028a4d0c2758381046a3c84292825d274e2d8c09d88470ce2199c9a58171047a0c8421e819c84bb0004174881905320a849ea42359006051400082e926860e04275809b0da606c6418855d274a4d0c0d882990542211c1ce8ade8363199c40c4145813600040a281b100fe03d42d18197008e46bc00880c502b2031c18f82e90da61cac9dd83a6836305140d88525055a0a640f9c1390a4506c600082e90da6051404d8803000243dc1c0818584fe34dc9d385a6828b026c401800105d20a844ad876b1ea251441d781ed028a06147908525103229ac4d48847086e223c1e2418580020ba4369800105d2026c401876b028a43dca2881ed1ea2256c15088190d96) (q (ReplayFast.packedGroup 6 0xec00181b10446183c01880ef0ac613ac1ee839319ea165c27d90988077000c0d8822311de183c380863d04d2181401886110ac603bc66d84eb290a09ec69b86a507ba00ec2cb8cf4807700c4275839304c600ec27d916d0fe60bd43f38a1e84f715dc2bc863d19b61c04302861101de095c9fa82e9052a1aec13d84d704b20b7a13dc6bb0652258c9da93ab1ea20eb456f425784ae1d9a134c0030446166433942638e863e22111c61101de4ca431e8701016e09ec0ca800104b106c630880ef265204240d8864d0e8625fa0d8c109039a0424000871b01aa05bc2eb81a58e4a1612059c63d0c1e19d434680b700be0f8c0ca8917086a2022001c61100021c04324863d0cea166424680ef0006065411140038e02192431e86750b4a183c2468ed701de1664308805f0c0a069405993290362000c13182228363181442e897f19e9000e324863d0e02183c07786750b32184402f85a5091a161476b8605034a02cc2cd9329087e06c45688003122e33d2001c0b704d2000c27081b6887f18f438080ef0cea12341908222886b088c2e98cae87bb10d461840ef8c1e474486484930ab618f438083dd0c0a1bac685868f0d1a1a4401c8621285203ba1eec55b0c7a1c04375803907b904ee100813a87a331a41e8843e88c713aca008b9888971a9474e443f86be178213cc27921a110d62db86a5180641f4319864b105910ae06680cf0cb50fee4dd8aa487df00040848aa517aa2c1c5198b99012e09bc1888e7887d30c4457b43dd892618fc2ef860526a2012c33543d98de64be444440ef8c7e112c38e80ef1b9908d611a8b82813f0e8c35b84f5013e1a3c3498186873b4d0c976838087333a6c075833286f707647ca4379960e39445ea437586ce501a0bcc4a502f1078e1cc85e503c61f121a6c55b1379028e63081cb01461ad40e2899323260a5437d860927de4644343834d1bba17d40b8851716f90d3663081c513260a5433186711e060b5c16d87d1059e064495984db2412170c23d85c68677235c7ca40f3a87e03ca18ec5b70c960c7219cc615000108562d98214864f156c2ae8418863b18d410082910f490bfe2088ab103b22d9a17cc11b14c10b9621f884919b602ba113c469044d0a2630b86710bbe370211dc3dd09b2133c452422787b2204a071c22701c64bdc11d89730c12183c2b0890704a74a4c121d26d1b1908ee4b992fd236e21643da822725ee4a4c071422781c6083c2a2822720b208ec12192fd01d20ce4483424385ce344434882a6847718fc6024227980a18fc11388ef120d089e2a2822725fa1bfc1738d1127d20ffa113c97301c61a749ab927681c749bc0718c05138a089c00082e12326318499381c5046312442c4422781c649bc60289c50462089c97e80e9120d089e4e28c0501c649bc2a283750156089c05b828717fe185479982e503d24ad2113c28723dd038e60280e325fa271493786db038e4bda0e7c3e91015071e8db8311109e21643d087b5083e0cb4135814f210a22d20c1c80b28e622d2071c9c524de15149f792f70d220c4447580a30642186430a848281471a4434282e328d627dc1ff403b89f6132201cc6e30512103c322820f039e4a8c01c81c7044a177c114917f275a21bc2278cc507e6452c39d8747245e1c4c9cb87110c9e1ce4231803b04a6038a01cc1cf25460a246f78cb30d221a34342868f081e1914107862106f60de43e193970dde1c2402e80a3047a193c1ef80390856479c65a872d0e72060c21a40a3a5461c2402e8091081e5084051843b044e02dc393872d0e22114c075824324761ce4442858f0e2e1cdc1a683fb03061cf20e7c68d039e0a2432281cd047634ec242942108da0f7a144c60f0a6109fe85291a4846314c410bc613000100c65698289042e297c0188b37037a09fa018c031178e08c415ac7af233508c615a8c5305f200c45e383010ef608c42a78c4e85f318c462b42b5842e474452f4217842e0be459b421785122b4c0188bc706024a4c3d787a11e9e085c19d8cf285132b4c0188bc705120ad452f82f980622f1c1188c4f06020c448cd87af1886159c0a990ee856b0ad411891d1189e315c6298031178e0c042a791ec856b2b4c0188bc705132cdc949826f0f5e1e1462c8c5684ff47446294231846200c485142318e021904118803123420ad4144864104fe198c26a81a4856b0ad452f85570c22314c0188bc7056a297c18482890c9209fc60e89cb0c6e0be48a8427f98860ad452f870121f237bc13f42b5a3a2157414487010c8200c4331843d20c2186451c899e85131c04320823180d619d476b84970926069630b805f133a5114640869480d71c04320820f00622f1c135828915a60c4494887b10eee310c0d280d9091a0964118883114be01ac87c8c1c8463001c30c81fd104a0e720d2c031178e0c4414487010c8208c452f855d19b613cc47581a50c324f24111846700f506964e985c7032a0692118c031178e09ac6218701041e05840358153183a124c2ad85af21f20fbc9cb42239d161baa0d2c031178e09ac3808641041e4a648648c1d188601ac52f855d19b6246c0bb91d5092e09c4139406ba5221eb487287af0ff21e84188830102a633cc81086810cf606949f68e9d21ea0932018c8ef00d6315c6298031170e0a4411187a310e61aa418a86f70dea) (ReplayFast.packedGroup 6 0x1b7c01c41b197e2200c5cc41ab80022e4c188830103564a2c5fb41ab8c1200045c9831103562d5454f8bf322b21c7c43c8d690c962fd20d5c6fb05c646443048687246613dc20686a517d6038c4c48d18834b4e545bf41a18b6e06820abd43f02ad05e63f387f902f1056e6c68d1d1df9056697d83071b261eba0a5c27100fe011c3df413f91ae0dea077c2e30d6a0a5402383ff1e360b4a04ec213013902ce7788c2a80db08d4572406b8b6a20da01dd46d1a3a3b42001c0ef01ba02cc0848611000600ec47781cd1b4e14448ed91df0f9500ee00081cd1401000e0a580dd01de02cc08485df00d60e34302803b0c2218f43808001039a225c4a7813f00da0efc001808f20ae164209fc6d70d3d000e38080ef0c22181405981090bae037400080d5052a18f40e6889703920744035838d000601b409f8f7907ea048c0ae80f8827f03bc0598611000204240e680dd0296253c1df806d00d61a74363813f109e32741c993ed0c6a2c220a5c511016504fe059860501de4a0c31991df1741037630791d080db183c8e880ef016601ac3028611000601b43ee8857236d01b603680dd06d628a451783f70cd9037634e8a37144a278c51d864b094a14341c99197077616dc8d38a35109e215442b830d07ae1f343a6828f1dfa222450481d50d760b7c092814a80db03740368a371606289206eca2f1606292a036c6330b6e192c0368a290a1a0e5c8cb91a7109e472c175862680db0fdc0368c930d9102ce302860f0c22000c077803126d247440598a61147e28cc52780dd06d61b2441788330fd21f6c03640b3816603bc30793690c0a00c4308813f154a2b0c56a836b0236056209fc0b30c1e4744302861101de000409f415987ee144c6ab86c8827f4da409f8bfd06d60be42878073260104fe018813f13722e645db86c9105e1fa42878ec4827f0c249b480310c66192c352831110d902ce307861101de2ac46068bd50236143c039874f1ff502963258efd25f2432a036c633084a167423e84f70b4d01ae3028611000603bc31e870100da0294338891b00d651447a88001075a1c6c0e6825480d701b405286110c1e18140358027075a0004924871a80d701b438080030c220294338860f01661814683803b01de095c1ef891b0b4e18f40009249276a225c38d8e830bbe08ec4b1829f00d5029605286110c0a341c307803b000603bc31e87010cea3b5c9d383d118d2175c00a91d1015e25fc4318d0712fe12ac7a8813f1be61a642bf84e9071d04fe7a891f1053e31c47a58fbd0103144404040a58c22181401d80030c7a1c04330884502b622142d585a71236136426d801506be12ac3718699020e178414f838e80db183c01d8611000603bc03685a724c202942888fd8814b02947058e0f0a1e12ba052cfd5095e01cc220406d8c22183c294806d0d7615fc7db406d80761c5c31e88630c1e1844294806d000613d425684ab0d260e44077803b0e2e18f4380891b014a181431e8001055a0aa42be8e4710b6072432e82de814b0e0c09181d10bc101b601d87170c1e184400180ef0c7a1c040ac806d027e029448d90410546345a052c63d10c501b60ac860f0c2214a426e84f700761c5c302800301de18f43808af311ea17542de85d70212218c9b481031236048c00080490f5609544e7909300da029474c837882b3183c3088529007605640cdc0012769056638b85d715e63edc09fc2bf0afd03765308a4f07ee28fa059c5290b4d02960cd8c0c8103143c519406da90a28cc5279313147d01ae06a803105fe3e5201dc611000618f4380860515a24fd426885a6800702040779329032a02dc30284df0c7a1c0401d860f010202cc30284df00da184469b80a5000603bc2b181b100d60f7465680dd07263f72040c06d0c0a184469b860f01660294001856301de18f4380936b29164ba409f81b100d60f740ac8597195a03741c990cd21a209e41e1808121810566036948b01664ba4775858501b61c040779329064a02dc81440dd80622ff45ea87fd17d102ce30780ef01ba424c47780030ac6184402f9485046618140598030827f522c9748674825f125c00040dd80064ee2036c8ef00da029406e80ef0006183c30291d103625214077860f2126474411980310ac602ce3528cc280db18f4302861109aa01fc38080b30c7a19d40779329014a037430285770cb609948308c730c1e474444b8611027e04241199485139e0fbc0368597087901b6308863d111e14e4422812f0dca3d8c1e083bd00d904fe2bb80ef014a03743028701016618f433a860f23a218442bc85d70bbe06ec32d82652652418463981a501aa0d5c4a7948507f6273c2c9888509a613940d5829f027d02ce07793290aee18f43808497093a166433086710166167a06ec5770af218f42e380dd0c0a135206ec60f0aee15e42e391d101de18f438080dd195e10d413085990ce9029672486110002003c060807b000618f43808e830c0a10ac39c803b9dba19d2001c003019e0304324861101de4ca431e8701007619d42cc80b3108d00ee30880011b7d000e07780030076181412b403b800603bc13185770af2171c0d882230c1e184402f842f007618f4134860500624ca413d84d309ce029462e8961004e139420885e102b20a8c7a58a3e84f73e542f28fb684c71c0430286111a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x36c83d42cf810e02247a44279810e022449d8e590d4a06d6304896482f706d40bd808b010a394a0bdc2cf036a0bec13c9335010a0224642883d1cd64d0c0448085266a339c7138e75190a10140bd8e6d098e08aa13cc1b5266a02140448c8505ba4a641908279116a1ad447a42dd836a0b3c16e42fba3ce42946678225059e06d404380851c820bec72142cf836a021c04282cf031e38c2167c1b510fe44c40458085191a35548d28d451072009434c8581010a022c0448e6f01b611e423a9331059e259217dc6f11c790b7604280891cee39d43788e6a859f31d40f58e6284570c4449941b581c602ac115820d0fca06d44b7893706021dc431b860f133106d637d8087011614fc2b387df10ee0b3c8c184a5036a23fa167c087011614fc40087a904ff0224679422b810e022c044893b132a42fc679420d810e0224928820d043f33cc49b420da2e6021c045853e82f7339c20286b3072213d420380d9022503b62ae80ed27de022c0428089196605ec6428225191905ee65993cb015633248bf820d016e036c20440ed8dfa022c042808901da32cc8d58c851a2a4754929891a81db06549d286150c7e08ac2ae80ed0a3a206415782a9053205ea076d3a50c5e087c13f82cf01da157430483e708de4a1400a8c68859f08ac63d427f8bb60e02115c6fd04fe08ac2ae839c8457045c9d2862f0aba0b3c4d79375045605b410f82fd05f619a416e42fd9166230c45e83070aaa143c65242fb85f601cc04286671af10bee0458085011210147378d7d0ea207d473142dd8116021473d8e7f1aea0eec2028e7c843f0214044892b11c602ec4aa830704de087c92e422b8aba05dc9ba855d059e04849d286fd1106147440c808701120b741158f6685bb021c0458f70859f1bf413fc52107061bf4290855d0242047c4418177248216a20cac339032908968a2827e843b37bc6594195859e0b744eb8195115a326c41a87a9044a087447c4225993620d43c5863111b60214044830b098508760ca88ad059e1c14043808501120c1417d82fd061a0a4449282e118c24bbc415833d07b6089471b4195873e0874167855d0e0a022c042845d1302275c1c785550c661f54213842908fa0dc448d89c7032a26d447b91a519650e7e16789d711f2236c1c7881500021c140018497138e246c0de8d35073e26021c7c087011645cc64389aa843b0b3c9cd826b24fa23e44eb88db043a0b7600189c6843b18d40428089037a326c3c1821c859f0b3c19c89ab010e022c29f87df10ee1fec3f485670a8e129428584b7022e4bbc8c18924859f0ce44db417184b225f416b41558d0e1bec8c886b50c2a0e3c1ff829518c2464c02782cf0d26055439881711bee157c9f741718d6a1bec8c88615071e0ffc63082cf0b62464c08b84f702e20f92167c295084a0b3c2e0417198c2464c02786fb23221ad430a838f07fe03bc206800d052a1a4c0aa8731020604cc26d8df70c824fbc7508171118227d416e43e58c2a48cca3e8bd087ab0e8c87543d386061a74071863925050f0e0b287f71bb50e0e24785ca86370c6c2ba437f8c7e4802194c32908260f0c1c14329865236c211fc23f07fd0d561bf835524850dfe1ff8573016d01ee1ff86f900f50ca620983c90705054609884ad02a2045435d846b07a505460a881310d760ca41ea92f086530f940a8c011003e00940a8876b20820dfc1528c9082a3009c0a88fba853b12b414e87d107fe18020a8c011235e12b4098829d004e1aec0a8880f0fa20ffc78e919e82a300448d784ad02620a74013801f004a1aec8a9842b25e21ab419484751a7e4ad401c8151203110ae17180030a590dfe1bf85d907e910965798ce8835f142c61c413d835e362c11b413982722344008813c884302b424280ae8823177c6ad43fb8e7e17cc65043f98a1e142c5f643ef832e210c11e43e7908e2b7a1f1c6e3135e1cd21eec3151d650106384804101e90f461888baa877f118c01843bd9892485c31b8c1284a324d45f441e384a2078a1cbc9131be10e4e0e682a6871f45344ad8ce0871b0c047484383882636dc1e38fcc86f70b8c30a851d01350de61bc845310810de67eb845b1fbd0c7657080e915c90bfe31b88170aaa0dc4210919885f3071411e424384864bea17ac4a51a350bae31a813a81470b8c05142c98c120b8c34340e5854e03942dc8724857f152c6ce42a38c86265a13dc021059109e60c68d4484d344944d0860b235d08fe022823e84cb010c1fc426387ce1f0a130c68f0d11095e2888722846b155424c40bf8c7e02fa109c50f1e0d07ce0298760818303043b441d586060c7206fc50b09820dc46fa40bb80022a1c1888001150e0c040ea81ab01be2a5c05d81bb0c562a8a06fc1f30176037c0009343287e0ffc30c82e3064102ee0008a8701be07cca35859501764d0c190925912b6186205dc1d503562a5c31b8aa303e60004543946b0b2a02ec8e6821281bf08d453d80df28d607ca11ac001046a2a742c18567153508d600089e1150e046c54d823528d229ea11ac1f3270a27840008a8703e614743b2850281bf037c0ea81ab0c622a8a0eac60f03e5037e0dd81d501bd088e30781aa81bf2a740008a8713c207cc06f89f305c616520eac1f303aa084e3048aa083ab000c0d58001150e34840e8cea7103d072631888f08073) (q (ReplayFast.packedGroup 6 0x325c14a800100a2015606d879107524ffa028c353008e02f49de83ad0b721b5201cc01906a6325c14a800100720144098810f246a1d1434c8791016d01460238353192e0154271895f09b60d5201cc019007217bc9be403980320094098938f0d1a0d4c64b82950002033c028913a804b00641a98c97052a004c010802500721a343aa82d2807300940238353192e0a5401c805509c6136c1aa869880ab48d406c813680730094010801306a60a5402a930b070e15f463082e30a523d748a580b707be1c4401c8f2c80ab004c1a98e290a460b8c152886b00be0e1a028c76300930144a3593b480330064013835f002a0a54011802906b6012405b83f506ba1b341d880d9026e032403f8c6d0d6a185c00181c30a563aa401a404980320d7c1ae8015004e008c0148295000246bc024807b07ea1b343c883b080930a5416280bd18d900660008049003220ec03f4019803200040248791052a02f411d83aa803303941718049000200649da943f00a900664ad80190651012664b829500921d141d583af016e03642fd85ef1101012664b829501ee136c26782df020a0ea49e48048820b341c1d680b701b6467a07bc01901ee0ca2017c3ad279200ba07bd43f00fe256c0649259005e0eb200cc85318d245bc05e8019005d012614a84db1eba17f49f1402f852a44f427185fb27c5006633880f70002391c0728c6922de214c05e8295009200bc00c818d020a04540be802523b90456000864113e9041623480f700321fbc0008e47005e039463482e3037200ac08293b48033039407b80490002391c634885302e6045415280190372333c79c855f0aba2d8a08ac115290105ce8b780bd02e603940178c6922de02f464b80550bde041a017d16f017a00bc4234173852a065202ac2c30a4500be00080e501ee0a54234804910a631a416082c3030e05cc8b780bd0dd2181401785d313ea08ec02a82a50a4501562878fae805f1ba40b9801305860b04000830d22de0b8c0f28055047a045c3a4802f0ab614b4984888f1cba29b4532825f13b500be374823d16c610644318da5005e29da0f2c6e922de0a940f28b6310c6148a0f2c2e30ab61b3a0b9c12102e5061e00891dc8093214c024916f017a0a540f291dc82fb061c2dc81d2809300047238c6922de214c05e829502fa082402482a50032061c481842084130b8c000885302fa391c08a802b00964ed20bed16f017a004c0ed82e481ef45bc23480f101ee05f445193c883cb12b4113417d82fa31a44298295000220ec9f184e3044d05f62fd8c6881cb03940be8c9718d2214c8b783ff04120004723829d052a0794300802b21e23ab20becc9718d2214c8b783ff04120004723829d052a495c271817d10220a9a0bec00128fd039664b80e504e201fc06483ad075605f4104943f2855082614a8ce904120b5a0bec0c90df205f2072cc97052a0ffc13c827f052a185c1d783ad019e039213fcc97052a1bec3049191075e136c26788e084f344f42f785fb21b24ec492b819109c604da115cd89027908967698c41164a3634560421fa872348410f836d1811087e68f8d21188108769728bb6841b0b9c304833a84170d6c1b186028413138c30041b5a5de46d20cac4690476370a0bdc00312d505e60968b8882db2b1c01841678a3649120afc3070429044e14381831dd5042e0bc82ab101a32aa076c60b0061022e00080898c16085401840878f824faa042c63526c1020e0418cf9010a021c04487a119e5021604291b70105021604588ef109e1e84041808501d203b448c4085810e021404482e125de06a47348aeb1ecd03b604380891911022e04580031282020c4a591b71932326a045c93b0106021c04591b7109e1fe4085408382ce044c0418995032a057c49d40838226021c0458083106a20cc3d487df190e06540438089043d020e076808302da021c0458c87134505b6045808902d9020e076808b01121f7c001808302db18b40da4083810608740ca894b13462704184854d0f1218dc87b897a822705b404181131135059e04180870116059c44d853f02db20043d4816c82cf0c142a98195010e022c042817b126e059c29f417b832a3254106875682db020c0ca8087011233cc448415f8612021c042854d02ce044a041c08301db03b43d387df1356044e043808b190d03b60ca8951010e09fa041c19501da057c171815f0106021c04580851d0e044c7b8415f82f6020c0af832101160c447e1415f810e022c46f893b11fe0c0c45887a70fbe042e29f8936810705ec043810b0ac6020c0af88df11fe0c0c458928f2305057e041810b0ac6021c045808919e64f0c3d386790d521f7c2a1890e8107057c0858d9f0d6a32cc0418087010a4c8408f82e3052a51ac71d87730afa46120afc10b1b3e0b3a085c08904163eac08581b4822705b4990410b8412042c0b68113062a4c8411241138412042c0b6820b01124c841908fa282170824105810b0d66178c042808902be39ac190818d022639a441f84ef19d6147c683415f862a057c112c31111fd057e042808905c639a2085c10b04f2021c04485690d4a3964499410b8416042c37880891f45042e10582090bc60ecc085816d26420c82085c085011239b42f28e5f0216057c735410b810a022411584c70216389a105c225041305ec16782090416) (ReplayFast.packedGroup 6 0x1a8414a803926a606ec156811701c647e201ccb97273e2fba017c0190046140c0048001004a438c42c87b50a220b8c05d802f0a5600e40d58109262201d494988931f5100be0118001004a0064281800303560cc4017900115cd00be00080250a22006405d90ff037a01245cb40258046006400482e317fa00045cc8503004a200c5f840258a0600045cc802504d60c0432b86a700062fa412881ab09521bdc438910700ca2f52012c0011732140c1288d248047006400482e3004606ac023802f008e00940dd8019004606ac0e88ed2808f006401181ab00120b8c05d800117322e5c8db869d0c62213c9ab8d61102e472c57383711716072425c8f4f1429009600482e3004600640d58025005f2ff49cf831117de46e42b190c900c62f4a012d19b000200241718019004606ac2da863101761ebc3d88817239621442e491b706ce00bc02b841d021a28ca011c6050032002417180010c2e0efc084872b0002006400482e3004a185c05d943f0bae02f439280e3125a23944b4924c80130a541538009009e464a004c009034e0d4400c80470a06013405d800100a2185c78181eb1e56009402f81cd018e06c405691b710b21ed403a80231d1d0146004818b07fe011c14a86b90be21a64876800100a200240f382810d720a540c583ff0ee600641a881a70376011c026917f1e220aa44c981170356014c128889917f9014e28186a10a224d4c3628be680a30a54023804d00320004154811704ba2e645c787150d89011e0268019052a000435d8051054e08fc208805301220234049892d12da011c719904506021a74288846112e23272029c009052a014415381a700021aec11f9193023e048402683f512c617c430b40518d760024026919300a2264c63086170396062c2f883ff020d01468c9800900320a54023805118c2013c0d391ad00f605f2028c019008e464c004829519d204c44ad83ff054e013c4b1834e808f02ec000808f0122391c49688e51d0609bc0284009801224a4023400980020a5402386bb05ae391c16d81330fa2002402682a72326048411f89630c2e1cc43c684e323ae365c32f866104b1011e02380552325011e14a804d00a6009492b86b905ae06440048019017600046a7879110760c9403f826707fe37041308d3f0e020dfc0234075a3362b9a02ac04d052a21a4a3840538032140c02685190a563ef2004c04d052a0004154899318c2013c30b81c50d72495c16b81031c8e01ec0c8802b0b7e4d34004404d81461ad414a804d0df6182415380010cd219c40b7829502e1013600c860f035602ec0008055009a09bc30481551b1a20543de8921172d013600c860f035602ec02a81bd0002014c41d807f0d6a0a547fc8de1009a0b6c1a7804f1db501363078019035602ec02a81bd1ff22524a20800100a620ec03f83ff0f22013435a829505a2064462d8f95199e099c821906d033e01d404080fd28a5020683682b120ce4b240f18763068e419203ac3ad02aa1794833405580a6015400c81b319c1015600c860f0c12055418681ab0376156458240538c1e1ad414a88dd05ad01467b5904305e6418a026c001011e0084048800f011a391c4728e8303a60b2a024c019017646dc76a88590b6a1ed49498b04808f00640d58331000213c40dd80bb008e17b44dd40478032115a01cc05907a62bfc57383111b6900be0268b9917fa0bac5834023a5263d9200cc039008e00642d08049108d0066011801900ea00bc171800113a9011e01782e30002275401180511b62014c028802300322b7c0248039005e0b8c02382a50cce336c3388419288e239c039850f140a3a52023c02f05c600049da80390046014c00c8adf009200bc171848d108e199c34d855d18de011c04084b318e20fea029c02300322b7c249803880a3008c00c8adf0072124c01c801900a2000c79180731b650146011801915be012401c802f05c6014415284930006211c193805680a30ee41dd802300322b7c01c802f05c6066c249802f0046006456f80490072123453586670d36388470f86f1033a0b0c01a404980ce02f201cc02f05c600e49848047804600640c28fcf1fb245bc1db8fe4807300bc171852c805f008c00c81bf287e3182012c0030c2d008e0128605004a1ae4023802300320a54017803907fe512c67040398032008c012802f052a1ae416182c700920d647dd82ac805f1ae401c82c3058e00bc024c68d08464f4a017c6b9005d009600c8051004a183c001805f009101460d1802581de185a011c019008e009417180230c2e000c02f86cf0093011c05e852d03e2211c21c90408047008c01282e300024ed435c8047052a181405e944a8047009417180230d720b32011c02505c60b340298025054a011c00c829500020ac42f185df0daa0e1c1c080b505a607cc01186470dbe1c5c3768665016e25fc393883b01f608b421d86750b1e1d0439b4025852a009415380398d72011c1ff802f852a1042012c295004a0b6435a82cd27e1009602380250c2e000c2968e28804b0a5435a82db235a51aa00cc039004a00640238353192e0a5400080bd00a200bc723876311fa00aa017c01906a6000414a8c97004a00e40248055005d01260288353008e02f464b82950002371c029804880a30d4c64b82950002014491a80db0f22350c16f405186a6))) (q (ReplayFast.packedGroup 6 0x3b4c0dd90590c6221643da91cb03924cdc18092911dc609ac03280e280ab0cdc34e86c3109e205c76981bb20b2358431880b506e22e6c18093931dc6192c30585f880730cdc34e86c3109e205c76981bb10b21ed405a8161083200e42a292d4807318fc24888171da606ec82c8cd90c96182c8cd8bb2803f09ac00f81f900120ed402a80cb14422a4c4a38bc321ce425431b8319062e01bc48485c70072058a065d3f714c214cc8db40558c6618c400f81f900a900e6228803880ab09ac00483b500aa24f45e28a1d151e24242e390e7212a058c94a806f08a2093c18c803880ab4a4418887b121ce21448db8a5c803f07e43178e4714f2013c00f82a5009a032c31889c9128601544df40cb811a023c45493f71299007e3178a7903f2391c0668009003e182c74b401f8196007c83c40d785620352067c7010c82336c4cf8726818711dc42540bba45a47f204ec3710709021e1ab83211a6101de2858076810702ac1d28ca880b30c047a2404182362572016c01d00123c3c0398357064237aa00ec0830c120164041801d081a140c0758009000201045ca8a2f01862d5a00ec0010012229c0168697003a1a4c04180591032021c00080090d66147407580fb01760d3404e82a50d7a51442f081ab020209542da81b3019e2f4c51881bd1361027600080090106206435980590a3a03ec043834d005a1a5c00e84ad09560ab4208808300b22064000851d00120c8408081411f1615f47e081ab0b6a49fa016c0010012020c40c86b300b2147407d8587010e04a419088a701ae03cc138916f27ea46bc0db8e4d1f8a00b47e18fad013a3e8a06bc0010012020c40c832100b21acc28e80fb017604042d8869905320a7c150839b0282139c09a85a701ae19c432a8da48203000408280090642020c02c851d02060402082c083008218245f241038522129435486830e3e468c0a2410181d600240008b3b140e2d4407ec11b04bd03ee3478129043503ae004800100b2021c04193a5114e0c842418618818722544c8921a80b3002402c40778ace042a02cc0c301c601045ab8001172a0c4c5f686a917ca0fe447d40498c721162020c0010082002402c8823017601dc77e8049140e0c2459d407780b21ebc004804116b228c490d8b968093020c30781ab00b221c405d8823001203ac32591ed1dfa35a4186804880b3010425c80830c1e06ac004805901d6178c043877b08c218c45ac8b97017608ac5f381d902ae1c248c389fb0ace2fba020c009010601045a880770ac6159c2b78b5322c2140a03bc083010e01640208b5101fa192c30781ab0b6603ec36c86a5105a13341fb807726862d32020c0fd0c96020c2f180590176183c0d580870456076429e80a500820f641438b8f274a159c5c840fd8106178c02c80bb0c1e06ac2d9808704562d645f381d900824e949a18bef01be2f4a07dc0fb16b2192c2db805901d6020c30781ab16a2261c1fb83a7169903ee00080870bc6016411580bb0106076402093a501f62e5c5f791870ace2f9a07dc0870bc6016411580bb03b2010407580830c96183c9a181ab08c217fca3640f78c6e21b202cc0830c1e02ec07581ab00b2057c0048ad9014a2c1202cc00101ee06ac57380eb0176016410a40f78c1e020a075c545010603ac07b800100122b6445380f586421bec68286910c3223ac07a40f78562151404380830df6000437588a7064203be033861881d703ac05d80830c1e06ac1298009135103ae05d80830446363440a87970fb1033e0008b96818718240414087810e020c37086e927dd021e05d80c30356000402c86e90dc2020c99f808715ce2e2c5cb804f037a0dc41008b3b1a3e187c9e240878dd21b84041933f018606ac00080590c5e033c57c8b05010e4972067c6e90dc2020c99f80bb04de03ac5e983110aaa033a075c0bb018606ac072c1bd05d5033e06181ab0002016431791110dba2b9c79b8b9681871ba437092ed010502d6000800901a9020e00489ff010502be12280eb0071024625285670b1a1672041c09101062c1a051c7010c920dfa048cbe90002002405d8b9916b6030c98b80030ace2fc2041c0510012030a040c9dd178501e62a48aec80eb156c226848f0795018e2a6877a80bf000c54280dd15860cac4bb88c91591015e38c8a4280ab192c9c9405386c219d2028c1cd0c22183c477864500a229e4151800905d20e4a028c6110012183c47782e90c8a000c302861100aa0144131805280ab3cac2fb81ef1b164c7c24f40538c22183c02f861100060424307860500a23e540d280531f2a00c40ec828916b62d9c23f839680a70424001860f0c0a06944778a85152a25dc8c385670789014630788ef0201004e65793ad002602bc17c404f8c2a0022026c60b001101260de81bb15b2000459d804d0d220a3c18883010c824fbc2a2804903fe0bdc3d481270db90126352823704d60122026c001167606f456c81bb0bc60c441808641027a06ec156895b10fa000459d86a500933a743258b58808f020c3834039810601e2005c083001500be04191bc804b307c1008b14804722bc2ee92fb082d0026000801900120b8c0118503004a438c427884d102e4394017872b035600e4380804703763b4c430404782ae190428883270dd614a439a4039804a00bc39580190356008c00085110a06) (q (ReplayFast.packedGroup 6 0x4164498834f12160c341ea4049805a00ec34e8b2326ae310201dc03b01ba003201dc02d00aa30f2016c03b26d200b45938303009230fc561806504de022c5db4065805a2c9c1818049187e2b0c0de803b181a18dc032406f8012026a016c0cd158601bc000802c80df01bc07640cd80de0226026803080df0034561803b181a012461f863700de06ec69088150f2e1f645bb87c10b664da41878bb705c24bbc08b86ab035e51f2037cac3007630340248c3f0c6e01bc40a87c10f2e1f645bb9059176e4da4187406f809230fc01d9465181901268e8800c8077003401d91d1187d00ee006803b16ee1aa4148831500922edc180806f164e2b0c04485e32336461c9b691810f5e11940eb87a121be093404380e30c620162044c00d00762ddc0248bb700de2c9c56180311ce2053c20f406f80922edc01d8b7700de4d7c622406f8f421ebc3588ac2809300ec5bb8315001a31140248b2703aa05b2024c7030c7e157c37580ab2026044c14391ef0922060c29286188077171431f800d0abe00ec38186eb1a16012459380ab02260a1c8f784910912060c71680b72792082c30b4049801a157c01d8c450e0618fc375820103520b84686403b976e00ec0248b270c722b0c62281bd0275012600680418106002201dcbb7001a157c01d8b270156002424881af1aba038c1b3919b0f5e1f9c65384bc8077038c31c8bb706221164561403386de0072006c00d0c2a0332006c0cd00de00cc0068c3f00764b0c0208c0d0c6e1dbc3e083711da203b2020c03300764b0c0378c3f15860334006804101122c9a020c03300de30fc024820f081e00cc01d92c3187201bc61f89a71586293c00686dd0ebe1db43f4879b0e96142c020811b02ca4c0c98d814d029250bc0b5837306d21a0425388070e5e483c00580ff03ae0c5415b403b806603ac772803a81d700cc0378c3f009318c4622403b806601245db87051586293c0378c3f001a03ac135803b164e06f40818c0d06fe3114324888a8207025c56183710236227c40e875d02d500ee075826b006601245db8705158601bc61f80cd0c82125c46a860b0c9200c401d90f906fa311413483ff0a7a041201dc033019a01245db806f007630fa075c03300922edc0378c3f019a03ac081803b981a182c01884971dd619245618cef05c20dc401d8b76820b0b845bb41038e0a123c87c837d01f73bac14382690e2103ae019806f187e2b0c59381bd001a019687e8201188901260198ac300de30fc0328b271dca0c44024406580ca1ec48cd406580662b0c03287ed065601bc61f800d1dca31143188ed303ee0872032c3110fda00cc195806f187e019407593b480cb00340198a4f065e1ebc3ac87b50e9601bc61f80cd022e051c0a684f700ca03ec1528ee528a206bc2a0816b181a025475b90f681f71fb463080eb83763b4c6224065824a0cac5bb82e9230e04b42b18c2509da0e8c032402d8afe00b206bc1bd04b503360008009003a01bc06680d714922dc45d880730a1e046c0a693392435035e000801d01ae28641098bb481af007406680730012035c5058e0306de143ca3a40d786260074006832f0f5e205c06b89271499035e00e850f001a0c4c19787b10e960074066807302360532066c0010012007403789e5157a2a344578a7d06de143c08d932f243501be02880330c1e2c9c5618611003a00240008b77176e1ac413787b10eee18141e2807303f501961e2833a806700cc0048611236e21643da884f00ca003403780d701d64a1c06688ae81d7466c57640d7957a2c849498bb080df00cc14a806505c23372019c03301d603cc5b880d70f1e01ba079c611016903ae019806514da29f455e82910006084444e8ac0819b1b5c032869d236e213c2ee935701f50196079806503f203ac31891b710b21ed48cd8bb480cb03cc0068ee30a8a03ac8db88590f6a213c40b885500120334081860b00c9040e20c84551b4d019624b864101f6019466c803d04d6192c9488bb281f700347a78a4c81d71cac07991b710b21ed407540f38e5600340198b7101f622ac9e280f302031e0477140fb92f22dc2079c61b18790336395820f0d3a0034066803316e2292455e881b18660a4418a878f0a1250f48708d2f234e213c426856b0f421e5c9e282b70c3626b2075d19b03f22ec2066d1df236e215c3f1874d109e1f9c3ac82b1041e003407181f914322ebc2848baf0496140408d930302ca05ac0a4850503c1032e2f585e90de245ea037cac718750036182830100de2864524800d149e00cc8db9059109e06ec40b8ed3149900364f2806f001a08343048a0b03b2292a037c30100de1cac1828a19042e293a037c303060a27e202ac055007202d4603863301962c840668b7103f22ec4180806e819b25e430591348197301c319830300df4a04771405580721a7436188590f6a213c3d080b5092218fc02a855f014e184455e806f252608049af8bb116e21c0c030829520b20b840d48d0b13ee1c32037c0cb16420c0403740cb9642071c037c1131761015605a849100721a7436188590f6a015431a86111642466c5d881f91dd61e745b840558d3a1b0c42780b50c2229243c092d480731a7436188590f6a213c40b83370c623b4c01c81bb20b201540378a19273e4a449c98a47014709ac051406f866e1a74361884f102e) (ReplayFast.packedGroup 6 0x18bc0904023816a46dc42c87b5109e03f409380231dc618bc08a40238622008a093c417250e27c2090d1b710b21ed408ad39325221924135893e822703f41e98ea315dd04262a48ee281fb03f48db884f052a1a7440b8109055a045c085d19d001904260dd8ed31c9503f607e8d22820f3b8c8dc854526cd041631b834881fb0ac419b40c986d60072060c0c10dc20a1c13e823c818b1b8c37088b9279605da060c0bd0177080c37186df0682065c9b740438e0a157400080bb032e31ec13280430a360fac8a7912510ca4e6c064885e8177157405e9462810f02ec0068acf010e2f1400080c114ba0c140a980c50e0a146c07e8b830d520c5414893910f461e6c3ec82b9006204941d184ed0ac60e5207ec29525de0b8482c882b1eea4fa46d181431bee3bfa062c00d0182042c52e40c1810e2f14060810908bd03060068087178a000405d854901820b845c186a9062a0314382851b020a0e0c5999157060648e2062c3150d5200342a48c4b04ae3462060c00d010e2f1400080bb0a920304625810700ee0312060c51b0f7102ee0438bc5185a3c4c07e8b8325de0b840898a5d018202ec0b44113822e00342a6830502a60f0a07ec291062a30b4465800c819f416417092ef052a00042d6886881130ac409f8030810f0224067832b166602240438c4a811303f452e832b0111043e014827a81fb0034195940d01f9042e3ad8c4a81a31ea40684089a81a0222060cbc5020a2f14382855d01824e3468583cd05c21a44a438d0c81831b845e290f70181041608281098002158c18f8f12820b1174062c00d18aa306c15f87df10ee460c0fc8b828183030462a8b3304020c0c60d9157018a0a6c00689eb029e0412060c9c904da032406082e10e15033e0678c1b01c6312c8cd80590f5e1ecc3fc87e3001a117c252853b082a0af2067c0cf1895041e0838a5d0eb60032083c1070b0e095c2a78b330c7e44a4006845f06062082083c10722ae306c2c38257166600341818102820f161c22f4103894a153c20d40cf801a161c071875b00ee2972044c00d0aba2f141808089029e040c0208c1b02f627ac08387af065a09ac067819702ed041e2a58bc506021dea081cacf16660f34894826f02b202540bb408998aa2f145678089166635943cf92fa811331545e28301020601040448c1b02f627ac082c54b19c5040e2ae86a90d4e2e0c61680ffa6ee0022044cbc50622022422f91010ded02261e680890e020f34320800d0a9207fc62a8bc506220c040048b83064203fc135823904e2186441890f914ba05ec46340ff9d3a186c95240898112182c8fa40898c82125c380800d178a0c440448c2d1e26349437b826b10e219d43fc860b09be522c55982591a8e43da044cc55178a0c44180851b094a15241c18c1b02f62434117855d14b9021e5e28311159e4bec3d690e5001a3fdca04808917050106020808681eb071443540ef862a2e22076cadf07e20072066c69d01173d5c006403b8af6022c01d924514ae30ac3b28bbe807749148db88590f6a2134872884f0fce033444a803b143503368cd8ba88117022c2e282c881171714066832101163bd42978fc8819b0c8406680eb1dea015c297811b1d7503ae19082e90b763eca066c0cd091e169a066c82b064214bc006805702a63d32052d18316f1026e50986af1489022e19082e90b76422202ac6d902d5012614a82e110d100ee3c9800c805b159c00640198e060a1c32087bb001b00b4307809b005a00ec00c8bb101162d0402a801d06de143c0068b9b070211fc5d78321062a42c428e8048801b00b437d8055007600640458b41001a18fc19083150abe44240a58618813700ec00c8bb1151a015400e8073007600641b7850f079e1f2440b84491769012600c803b00aa00740168819151a3c3c039909a807701540004019809200b4307919b003230ec0458b71157a1ec43cd87d8803300b4027803b003200b41888a7d15ba090c3048b728117013c016406582ee259c11c40558c2a00b200cc02d011600ec1da801900ca2dbc195802d064229f41808311001a01cc28a919b0f5e254c5ae855f0c8e052c02a8deb0da237fa032c3b5003200b4188832b014a003202ac55f01363ac201dc03b001a00b437d80cd1d620154553832b05620c4c0528abb0a160192066c32b005a0ac410d83f300aa0c4c56086090c62473455f40a58aba20c41908615013726bc30c4055805a015401d81d90562178c320800d04560c4c2e2832b0c2a007407a861d02ae0dbc0398dd080ab012401d802d06260ac4195800d0c2a007402a8c3501ea157c6048507030101562ae8831043607a402a840a80cb18540c0801c80931824016403b805a0124536803b16490126024831305620cac03286b1037a1ebc40b8545005a182402a802d043e022e30a801c80cb01242a2802d06260ac4195892300ab4cfc190861501dd0126189893914da2c94016803b8c12029459140398a2a0072016c049007600e4016404980920c04751802c80932ed401d8049005a03a42f191b7109e205c82c81bb03f20892024c02d007603a42e2804900aa41641708001050e37744f34055801a00b401d80e920b2012497782e10d5615ec2938511214e2b1c6104049805a00ec07485c5001a0004993905903a606b402a8049157d015635c932705c2)))) (q (q (ReplayFast.packedGroup 6 0x173c26580cf02f1006e0038ad4803318444a4400781e6001a00ac48f0ab64e344329253052e0ff2003c007003200544fe801900360054080401b800e00640668cde800f0054003801914b61a744a240078c82007c8db884d21ca1a7400c8015001a15c40038287016a0ed424b893f0c16192426a905321d24b9c00983ef0ac6062420790f70ab60df467280fb0e5a146c4c680ae800f190400f8019000e1064249800d0e021a7400a81151eae2872003c019002a36ac006801b037602d424b80071702008c77140078e0246dc42690e510aa1de400a90f7000e07f4135837f0c92414c87492e70ac6059c1e8401f802a00640138a51236e213c18293ed181e00ac05a801503f22ee49c9864b003d00ae00a89ff01aa2de4248817e804f041c8db88550f9a006400d8015004e27fc5078efd0c51009e00c801503f24e7c50e4019804e0064015804301d100ae00c802b002a00348db884f016a125c041928100461dec1808bc3173e0bbc32584b0804700540118080805700540068959016a125c084802319d9009e00680d5003227fc8db884f0ff21f9c24b88650ac614442ae84fc803f182c6234019816a009c00c801f236e21643da803501c600aa01ac0150156202c809826b120900ae00a869d007e0ef42168bb88033007c00a801b003207e40138bb90602071c1de85111b22476a013c00d236e215c3f1851119f5006628880d5001a159400a86c7109a43943cb801925fe2de4052890104ea158c95d8125188e07140e5809e803f005405a83b5003e035438180270c5e1b5c60c8ae32212103c24880a70d460a4428890e1001a1a44262884f109a467408e8119094a1f9c3cb8117096a016c156834b03a606640234027803e035405a801b01c63b8c30580150d7e0c0c18e878f165d007e00f91b7109e1afc00a80e30a221dec4ac92ef0e06416499382e1023e4cb40e988d927d2008416a8527026e00d200fd1b710b21ed405a801b0c5e30642af84910796007c676870320b20b84685932d05aa242a00fc015273e4a4c594401b8036161c00a80e3003e03cc4f480270036142434e86c110ae1f8c42787f90fce18fc04840278036142434e86c110b21ed442b87e3109a439400a88cd1556009c8ed863b11d20064547914306224a441cc856b0ada1bd4123802e804f006c34e86c1109a439400a830106062a3c00c8a70803f041c00dc0b5002a007c00d8003016a0054547849700471c0418081150c5e018a00fc015003e000c34e8023011627a2011c015000602d424b804326f221940748511156a158c53f84a30801007e05a8015003718445624015866e46dc4278817003606ec0828023016a3b4c049864110ae1f8c00a8ba30a2204840068cfb1825006e14a801e802b0cdc8db884f2396205c0118647081e083c35f80b5052a0ed403a801b0052009c1a28377005600ec0dd80551ea212440298a2d00ae057405e8015050a11141ed86e70cea02e430584df00fa12fc1b283a10b620de42e680370f9e1f4c918877f10ce3e641028fa480fb1afc29381370a45005600a802906b60d8c07683f50a4d015e1bb80271c5e43dc3908c6b07b61a1428d8403127e182c9668c7309be260a02ac37724c500ee00a8029052a0ab41188f50805718c42da8ed303760ab40868f5080370cdc14a91b7109e205c00d8ed30376007e08582ac803702d400f848f0ab6008c19b807500fa03d400d80a90056191c01d844522664ad48a2847300aa0f6c49f40558ab6121433785aa807700348db884f0fce0d9c288859c803f008c05a86bf066e46dc427807500fa006c0548095052a1d64071801f02260234288852720b20ab401d887b022e0774771805500ad007e35f8023016a0cdc8db884f0fce01d403e80f5003602a40158197052a21643da85c5001a024c43d80bd003e023c13583db06660ab40698bbc811f124405f860b12ae149c06183f0803f452c8998a3d1ef2149a00dc023016a1afc19b807500fa03d432385c51172072c015808d254e038c04786e7012621ec771801b054a191c07a88b9037612441429419228a036c06c92070f2228b48f2801e803702d40118647066e01f407a88b9011a0a541078df70922506c14291330035024e0fc8022811f191c248844e811b06ec8db884f0fce205c1b385cd0ba2144433e86d7096901f614a9433015601f406281ce80fb02ac2af81c504ed01d601191b7109e205c32385c5011e02340498a7900ea266c0dd897f1da626cc9cf894d25de415c073910880a7191c94f822926a2121c14286e300a6481c03e82f0822b46dc42c87b525224a749c9411382a2048c4c740e98e0602d482c82e1092e510403c85631a1246e2011c02301d24bbc085c1170d3a042a07ec1bb20b101e617088651d59008e03c80230b0e0f4c07e81131d4627c2089c0790046041e8db884f0ff207040064079822a33e407e810721f601e43bd4107822a33e407e85c5020e038c3bd939f14e9041e05a8113092203f40838062822702d467c80fd0b8a30643bd80e3092e018c089411581fa18e4084800c81230244006411381aa46dc14a884f102e0bfc5448ae927be2e8a083c6310c7217148db884d21ca15740068ced016a1e4c9bb8b1a8047008c08940638622041a011c0fd0b8a0034011854d00c633b47714063816a46dc42780fd00c6) (q (ReplayFast.packedGroup 6 0x334076806b0012014c02d801280d7156c04880a1001a470c9bb803a80b7000c04385b501221aa414880a114de003201fc02b019a02440718f4480570334048805b0056021c00180e30ee21ef4302803100260804042402b8056016c0668091037a004c2da806b01a6026c10a803e80d7007c0668013012e025402d8201005606f431f80910abe01ac050c549001901ae0098e1b00d60fcc9a0409780b600ac0de8091040208843c387ed1b1a347c01fc0ad0061007e00f8091007e028402d8047012e011c06980d90f121d7408d816a807f034c06c8f44803f033400f803f01c6155400180a70142021c0728012803f02443bd87af003e016402d401f812200fc94980a1003e06f41b8806a807f0244015803f0aaa016205fc1d90505024602f80870c62004a03ec7990a6a003202fc00301ba1844000800900a21814006803100be0244057804705da01f2048c0bf01224bec3d780b10ff201540e08014816309bc047409180c623cc04840ad8c1600ca04fc5b5002501ae03580128137034c41b4045808a0ffa04cc3110131010e006855f0aba026c021809f014202bc2858102813f0c442a2809b104d010e04d855d001a157c2b3809f01ba010c043409b803e157c18080a10aba01ec00683710a1610cc1fb801280f70c040574043801a129431b855d0a8a010c2b38059015d010e88380128037006c31b8043015e038418093e4808716cc06f401b813e02842b383110036502200fd1d1010d006e43b87e3196d005e00b81110af21c1445d834127b219d2008c01f00020ce400d8011022e4bbc08d809d002a02443548291000643dc04380c3037a182c01882f50019007e19c80808037006c00881170e0a000419c92ef0026000c04385b5092e37bc00686e301f24ddc00a84a50136007c70094610fe642f200dc0010022045c382833900364bbc92c804b07b635fc05640118aba045c0ba80ff031e469407f81170aba05d4382807b18f6010c9cd810121ee00440da80b08203063c00186e1234a46ac92980112882090494284470ce901ee2ae8175031e010c4628c7b0e0a0a2c2c584710202469405b8011066a02c463583e100f504062ae8175031e0a2c0218c7b21ee499c05840ff8aba04bc0ef405f8c1e017a07dc3b5090100761dd801c81eb0f0400e407180e20072079c3c7003901ce039801c81e3143c00e40e787720072067c3c90039011634280448093012497740c181e20b92047c301184502362a78d26808b01144fb408b8aaa12ea02fc05f0055022628d87208107182c01840818002006e00d801280af01d401f8637004500f605483dd007d006e47780870e060a1c00d86410c1600c424886750c924244411803d10ea015c23c927d001a0d0c864830d00620b8435285e7281203ba02bc60b0036124414387030c8219d4639927c80370a1c32080571dd6126c0448caf0c1600c449f848b01020fb4381800d264a006c93e8d4d01061fbc13986ea8113015c30580310c820a1c49f8eeb0916126c040870301820034375801b010700c447780870c620a1c3208083102a34840dd9013251a10dc087408380621ef4325853d034202a2040cda9063624ba02bc60b050e1c0c93e82670686137c3db401b80ea23bc04382870c82159c2664013801a004c046854900b2006c04185490102033c07380770036015c04140818036020c06e80578eb6023a00dc0810036000c067401b802602340408057060e15243bd87af2526006a040c5490026023418083110112023c2ae80f5011603cc8e1808081e7004c07940f5802602341c680f3808203ca044c153011203cc07a88d321ed03d604480f30ab61524009808d06221ccc040c0ff01010226009808d083a0ad2003c0070111021e00380868083001c02040b3800e02ca04dc0070135017e003805e81e7001c0bd4025800e0092036c00700d903be00381a481db001c1f440e9800e168a018c0070061039e003896a81c3001c3e340db800e1eaa06cc007046503560038cac81a7001c77240cf800e44a2066c0070715031600394928187001c8ab40bf800e0d5a05ec007258902e60038b6c816b001c61540af800e2efa054c00716cd029e0038b14814b001c60140a1800e2e9204fc0071829027600389ec8127001c52b4091800e280a047c00714c102360038bc88117001c5c44083800e3142040c007186101f60038b4a80eb001c5644063800e2cb202dc00715ed015e0038b3880ab001c5bf4053800e2b92023c007144500fe0038ab08077001c58e4037800e2ae201ac00714ed00ae0038a94804f001c542401f800e291200ac0071425004e003801511de021c381801314c203047588c1f06e2010c628800d03f22e24077850b01c1004e00380150c820a1c000800d02c2054c00f8c51127e182c26f89a123ca004c6588430803f001c006801505da07e45c4401591de001c00a8ad51672021c56380311b1a20543cb87d91712416499392ef2882048a00ac0010c22001c00a8c5115aa2ce41818087225206f400f8c1f00471544285809c803f001c628863f001a3dcc2a79405104100560018001092e001c76784f710ca158c000844315aa2ce404381bd22521574382801f183e0184050863f052e1bbc00a83ff054a51041ef888702e9007e0038c3109461a9c0438371284a1fac3f287c10fe2) (ReplayFast.packedGroup 6 0x400b400f800e192c0078011002601cc54140138022006c00380230002283402380128047001c00080070022006c00785e3004600f200fc01f004728341888016801f192c00780070036002c00082b1141a008c15885e303b2005c021807301e2381c0178dd8806f01cc078801b1bfd00be9f981ec801f001c14880370b66003c18980010562283418386a5005e049415c807d20e500de325800f0162002c566402f8626006c0a2400f8602002c007401780e6004a007c6490ca61944325800f0d4a005c189808f04ea09ac3cc879b0f421ec49e281ff16620ac40038a0d0002186401a801b0c82341411c867524323e1402581db0182003200bc01b000e0c4c1588a0d0002002c466829101e2276415b8dff057201c40958249005e3aaa007c01b06261a942d9800f000e0144092918713b20cbc01b85630f5e0f5c15980cb0576005a028c3130d4a276414882b8806f0c4c3be8828801f1a0418986a5001e276415c400f800e128401b801b024a461c2b184ef002d000e001800e806f00dc007404f8022283200cc019009e01cc702404f8022009402190b701e637f2021c033008500ae01980c90055000e1bd800280130024303404d80122d22024c00917ad011e0048e2a808b00249dd40438012502a020c009168d00fe0048e9e807b00249df403ba686000a01bc6cb000500d637d8002806300245dd402b80122e7a013c00913bd0096004832080470024549402180122f0200fc009168900760048a908037000c369800e803300240088a0d1c563f1200bc06f001d00560048a0d01e20e0471590b0802703c46ff4011809e000a007c003009e000c00786151419003e7d980030672000c0278007000238ac0398dac801b00340078dfb01e642d2007c0e7003a37fa006d0b11bf203d485640098672000a002c60900050006787800304e20024000832100de50fc241895b00fe019c9fa86b3018e0ab434b8005040e003407886d31f8d00369dd8e9f02360862005c60f0005001e30a800380361c0c04880150006002c00382af022e003403a84f9011a00da006c00b2572006c000808120b21844043800b1d12149c7979007016601b40de911b0075001e00d80010c220054001800b01c6006c38180810122001c01a8075002200da003c01b002a000c381833f003600340008081000e00640294007861a006c381800d1eb23e54043800b008600c407780071b1a244405c400d80164ae4005801b25de045c0718081001a018c03a80b500be128c043932d001e12da008c3031239003e3f587c11b1a0124018400d80364bbc08b800b01c61c0c0408091011a00ec18180d519a5002e00d808100be002c010800f0aca074c630400b80be006c040800b20b24cb416a400b8016017c043801b0102038c00080910022031466e828f0c1600c435281930019004600d870327d20ffc00080610c16006c040805f010e06ec00887031eb23e5404880ef000e008c02940118036020401a830300ad002e00d8001055e182c08b833b005603ba001c0150036020400580010a364de424b800319ba0a5400b85a68017005400d80110002002c006860b000e00fc01b400b802a000c043801b0022020400580b900d2034c66e91a9051e1f9404f801e8017005400d9059052a002c02290f68017006c040800320b2252499389a525de45dc0098015265a3e5402e81990002125ca20807918be0c3407e80870712002c01d80a504020dc4825400b8026000c043801b0022128c04584a30006021c00985b50036000424b8587002a02041c49315014e0094825904d0d4e413c1b9836908a603ec3f0800b0526034434140198c16001a00ac01b05c2005401e802700aa02d427f85270166003405e857b007e3d0c6b3801900c204e2013c01b0002182c00180870036004417080810062010402980270172363440e87dd014246a2020c0810062000c0438041006e00ec0ad801280830044006803f89fe262c85e403d803602041708001002600fc0018011010e00342da84a50c1600c43258235011200f201fc06300aa075404140198022046c049401580360b8400080810122153c01f811b0032005404e80c50dba1c7c30587d900610066009801b0a1600fc08b80010102010431f80610922184400692590176021c2b381bb003232d41ba93468083006c040854f01220104043800d0c0a159c018929b0d4a192c1fb8cc30606029a020c01b007e045c040854f05c200042e28041037601b4156828f0c1600c43258c83062a02fc01a4041803602041708091008600c402080e90ab1010e563801a8083153c64180238606008c054403f80360004305802b801a00c42b38d6b0fca43943798012803f128c353870e8037007c320802b001200fc00d87011062010424b891b2652196405b401b805600fc04880430012003400f8051003609ac023860b0099011e07180910ef61dc43c487af22e61f74948805a803700fc006801f00a21904023803101c602440218087009a1dc43c4917324a21f7402d831100ca02ac00d405b815e142c146404d8062038c043807b00ee006a023c04d005500fe04880d301b61dec3d7803f2336011a01fc00d0122046c3ca402b803e0144075401f80b600fc00f802b019a024400685490026000c04392870ee21ebc3de92910146228202dc01f007e))) (q (ReplayFast.packedGroup 4 0xe0028011001a004c020800b002e2a0400186a926d9004e0088013008e1a940078049064621e200bc04f0041004e00580010022005c009801b003d004e31f80110066006403980f1002600fc0509475008a0094011c01b07c500662d98017001e1a9402780010022186437a802310e221cc02688170ffe112c80285cc801b00b4000801100160e040068047008601cc07880158036381a006c00b0702013c0008011002a00bc0198df90036003485880cf003219c4634906f005207d40f6902c805f005c1c0804f000200445b08073019237e200ac00b00223c8c00d8014805b0044020802d15022ab400580030d520c042aa80f7159500b60088041009e00040058381005a01cc6fc402d81924f3a012c0351d61008e01a9108802f003c0ec831321960a0c439867f28bd004e44f877501ad000e0028023001e004c00b8003000e283400080410c3200cc01b90f70029005e0078023000a004c00b8007141a000402080e3006e00745398639013100860008036802f005c009cacb00420c4c0128003000e2834009402580420c4c35480e3188e142c0164017802e0094020800701c61aa401c802d805a346200bc0350006001c50680010082186487c88bf002e0052012c03101c601643188c4c8047003c00280251502010400d80070027) (q (ReplayFast.packedGroup 1 0x160788005001a002c00b8027003a002498186a5001e2732006c00b00020044023804301e201cc00a8381001a01143b5811b0036363a006c0230075) (ReplayFast.packedGroup 0 0x70006013c000800d0c32002c078800500760e04015801b2161)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38612 : (runProg 6 (evenMask 217) (s38612,get4 s38612 0) p38612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h29 h42 h63 h64 h76 h80 h84 h90 h93 h94 h106 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38612 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R Z7522 u28 28),(R u1 Z6 1)⟩,⟨(R u29 Z1032 29),(R Z4933 u117 117),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1897,(R Z5721 u117 117),Z1897,Z1897⟩,⟨Z2659,Z6856,Z2659,Z2659⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3967,Z7727,(R (R Z193 u76 76) u84 84)⟩,⟨(R u120 Z1212 120),(R Z5097 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2051 u56 56),Z6048,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2947 57),Z6988,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4320,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5252,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u12 Z2249 12),Z6428,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7179,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4547,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u106 106),(R Z5495 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6727,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3525,(R (R Z7399 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R Z7578 u28 28),(R u65 Z29 65)⟩,⟨Z1101,(R Z4987 u117 117),Z1101,Z1101⟩,⟨Z1936,(R Z5791 u109 109),Z1936,Z1936⟩,⟨Z2731,Z6880,Z2731,Z2731⟩⟩,⟨⟨Z288,Z4098,(R Z7756 u28 28),Z288⟩,⟨(R u90 Z1317 90),(R Z5133 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2083,Z6192,Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z7042,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4356 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5286 u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2285,Z6500,Z2285,Z2285⟩,⟨Z3341,Z7223,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z825 1),(R Z4632 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1793,Z5603,Z1793,Z1793⟩,⟨Z2491,(R (R Z6764 u16 16) u80 80),Z2491,Z2491⟩,⟨Z3591,(R (R Z7420 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,Z7629,(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R Z5021 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,(R (R Z5828 u109 109) u117 117),Z1968,Z1968⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6929,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4146 u84 84),Z7802,(R u71 Z318 71)⟩,⟨Z1372,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1372,Z1372⟩,⟨Z2194,Z6272,Z2194,Z2194⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7076 u16 16) u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4447,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5435 u109 109),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2320 u61 61),Z6580,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3422,Z7283,Z3422,Z3422⟩⟩,⟨⟨Z887,(R Z4679 u117 117),Z887,Z887⟩,⟨Z1827,Z5638,Z1827,Z1827⟩,⟨(R u121 Z2548 121),(R Z6796 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R (R Z7453 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,Z7682,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5052 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),(R (R Z5972 u16 16) u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6961 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4206,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1421 90),Z5216,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2228,Z6352,Z2228,Z2228⟩,⟨(R u126 Z3197 126),Z7121,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z652,Z4490,Z652,Z652⟩,⟨(R u65 Z1703 65),Z5458,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2396 u106 106) u109 109),Z6672,(R (R Z2396 u106 106) u109 109),(R (R Z2396 u106 106) u109 109)⟩,⟨Z3488,(R Z7322 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z942,(R Z4909 u84 84),Z942,Z942⟩,⟨(R u116 Z1856 116),(R Z5680 u109 109),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2611 u122 122),(R Z6829 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3691,(R (R Z7475 u16 16) u80 80),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R Z7530 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4955,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5727 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6860,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,(R Z7738 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1224 120),(R Z5116 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2059 120),Z6068,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2956 121),(R Z6996 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4334,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1516 62),Z5259,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u42 Z2254 42),Z6448,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3318,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),Z4594,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1763 u106 106),(R Z5504 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2455,Z6740,Z2455,Z2455⟩,⟨Z3531,(R (R Z7404 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R Z7591 u28 28),(R u65 Z33 65)⟩,⟨Z1108,(R Z4994 u109 109),Z1108,Z1108⟩,⟨Z1949,Z5797,Z1949,Z1949⟩,⟨(R Z2743 u61 61),Z6906,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z292,(R Z4108 u117 117),(R Z7765 u28 28),Z292⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5141 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u57 Z2095 57),Z6212,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7048,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u12 Z497 12),Z4422,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5292,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6516,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3359,Z7244,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R Z4642 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5618,Z1808,Z1808⟩,⟨(R Z2503 u80 80),(R (R Z6781 u16 16) u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3596,(R (R Z7430 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R Z7643 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5030 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1973,(R Z5839 u117 117),Z1973,Z1973⟩,⟨Z2825,(R (R Z6934 u16 16) u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4158 u84 84) u109 109),Z7823,(R u71 Z322 71)⟩,⟨Z1376,(R Z5176 u84 84),Z1376,Z1376⟩,⟨Z2210,(R (R Z6296 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u116 Z3105 116),(R (R Z7081 u16 16) u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z4454 u117 117),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R u1 Z1666 1),(R Z5439 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6600,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3430,(R (R Z7295 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u90 Z899 90),Z4688,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1836,(R Z5648 u117 117),Z1836,Z1836⟩,⟨(R (R Z2581 u52 52) u58 58),Z6802,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3653,(R (R Z7458 u16 16) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z141,Z3878,(R Z7693 u28 28),Z141⟩,⟨Z1177,(R Z5062 u84 84),Z1177,Z1177⟩,⟨(R u71 Z2010 71),Z5988,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6972 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4212,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5236,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2235,Z6368,Z2235,Z2235⟩,⟨(R u126 Z3207 126),Z7141,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z677,(R Z4500 u117 117),Z677,Z677⟩,⟨(R u42 Z1720 42),Z5474,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u63 Z2407 63),Z6700,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3498,Z7340,Z3498,Z3498⟩⟩,⟨⟨(R Z964 u84 84),(R Z4915 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1861 116),(R Z5685 u109 109),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2637 u52 52),Z6835,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3710,(R (R Z7483 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7548,(R u65 Z21 65)⟩,⟨Z1077,Z4961,Z1077,Z1077⟩,⟨Z1925,Z5733,Z1925,Z1925⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6866,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4071,(R Z7744 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5122 u84 84),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u120 Z2068 120),Z6092,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2960 121),Z7004,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4340 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5263,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6464,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z3322,(R (R Z7196 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),(R Z4608 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,Z5591,Z1771,Z1771⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6749 u16 16) u80 80),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3547,(R (R Z7411 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,Z7605,(R u1 Z37 1)⟩,⟨Z1118,(R Z4998 u117 117),Z1118,Z1118⟩,⟨Z1954,(R Z5812 u117 117),Z1954,Z1954⟩,⟨(R u62 Z2777 62),(R (R Z6917 u16 16) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z296,(R Z4121 u84 84),Z7772,Z296⟩,⟨Z1341,(R Z5146 u84 84),Z1341,Z1341⟩,⟨(R u42 Z2141 42),(R (R Z6236 u16 16) u80 80),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z3046 121),(R (R Z7068 u16 16) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z535,Z4434,Z535,Z535⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5299 u117 117),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2302,(R Z6536 u28 28),Z2302,Z2302⟩,⟨Z3378,Z7261,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z851 65),Z4654,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,(R Z5626 u109 109),Z1816,Z1816⟩,⟨Z2507,(R (R Z6785 u16 16) u80 80),Z2507,Z2507⟩,⟨Z3616,(R (R Z7440 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R Z7648 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z5036,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R Z5848 u117 117),Z1977,Z1977⟩,⟨(R u63 Z2842 63),(R (R Z6939 u16 16) u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4170 u84 84),Z7829,(R u71 Z327 71)⟩,⟨Z1384,(R (R Z5183 u84 84) u117 117),Z1384,Z1384⟩,⟨Z2219,(R (R (R Z6312 u16 16) u28 28) u80 80),Z2219,Z2219⟩,⟨Z3116,Z7099,Z3116,Z3116⟩⟩,⟨⟨Z606,Z4463,Z606,Z606⟩,⟨(R u1 Z1678 1),(R Z5446 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2362 62),Z6632,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3443,(R (R Z7300 u16 16) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u90 Z910 90),Z4703,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1845,Z5658,Z1845,Z1845⟩,⟨(R (R Z2586 u52 52) u58 58),Z6810,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3666,(R (R Z7465 u16 16) u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3882,Z7701,(R u12 Z159 12)⟩,⟨Z1194,(R Z5067 u84 84),Z1194,Z1194⟩,⟨(R u71 Z2018 71),Z6004,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6977,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4226,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u29 Z1459 29),Z5241,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2239,Z6392,Z2239,Z2239⟩,⟨(R u63 Z3231 63),Z7148,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z696,(R Z4524 u109 109),Z696,Z696⟩,⟨(R u42 Z1729 42),(R Z5482 u109 109),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u63 Z2415 63),Z6717,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3505,(R Z7356 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z971,Z4924,Z971,Z971⟩,⟨Z1866,Z5691,Z1866,Z1866⟩,⟨(R u116 Z2643 116),(R Z6843 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3716,Z7497,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,Z7563,(R u65 Z25 65)⟩,⟨Z1088,(R Z4983 u109 109),Z1088,Z1088⟩,⟨Z1929,(R Z5739 u117 117),Z1929,Z1929⟩,⟨Z2722,Z6874,Z2722,Z2722⟩⟩,⟨⟨Z268,Z4088,(R Z7750 u28 28),Z268⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5129 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2074,(R (R Z6176 u16 16) u80 80),Z2074,Z2074⟩,⟨(R (R u121 Z2964 121) u122 122),Z7017,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u42 (R u12 Z444 12) 42),Z4347,(R u42 (R u12 Z444 12) 42),(R u42 (R u12 Z444 12) 42)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5278,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u12 Z2262 12),Z6480,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3331,Z7203,Z3331,Z3331⟩⟩,⟨⟨Z811,(R Z4627 u109 109),Z811,Z811⟩,⟨Z1788,Z5596,Z1788,Z1788⟩,⟨Z2482,Z6757,Z2482,Z2482⟩,⟨Z3574,(R (R Z7416 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,Z7614,(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),Z5006,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1961,(R Z5821 u109 109),Z1961,Z1961⟩,⟨(R u62 Z2790 62),Z6921,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4132 u84 84),Z7793,(R u7 Z314 7)⟩,⟨(R Z1364 u28 28),(R Z5163 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6256 u28 28),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z3059 121),(R (R (R Z7072 u16 16) u28 28) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4442,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1650,(R Z5308 u117 117),Z1650,Z1650⟩,⟨Z2313,(R Z6556 u28 28),Z2313,Z2313⟩,⟨Z3385,Z7267,Z3385,Z3385⟩⟩,⟨⟨Z859,Z4668,Z859,Z859⟩,⟨Z1820,Z5632,Z1820,Z1820⟩,⟨(R u121 Z2535 121),(R (R Z6789 u16 16) u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,Z7656,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),Z5042,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z5956,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2858 120),Z6950,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4182 u84 84),Z7843,(R u71 Z331 71)⟩,⟨Z1390,Z5210,Z1390,Z1390⟩,⟨Z2223,(R (R Z6332 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u62 Z3192 62),Z7107,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4482 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5450 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2368 62),Z6652,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3452,Z7308,Z3452,Z3452⟩⟩,⟨⟨Z926,(R Z4716 u117 117),Z926,Z926⟩,⟨(R u116 Z1850 116),Z5673,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2596,Z6814,Z2596,Z2596⟩,⟨Z3675,(R (R Z7470 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3886,Z7713,(R Z189 u76 76)⟩,⟨(R Z1206 u56 56),(R Z5089 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2023 71),Z6020,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6983,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,Z4247,Z387,Z387⟩,⟨(R (R u29 Z1470 29) u61 61),Z5247,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u42 Z2243 42),(R Z6412 u28 28),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7158,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4532,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1744,Z5488,Z1744,Z1744⟩,⟨Z2434,Z6723,Z2434,Z2434⟩,⟨Z3512,Z7366,Z3512,Z3512⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z4929 u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1885,(R Z5698 u117 117),Z1885,Z1885⟩,⟨(R u116 Z2647 116),Z6848,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3735,(R Z7512 u28 28),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R Z7525 u28 28),(R u1 Z7 1)⟩,⟨(R u29 Z1038 29),Z4935,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1898,Z5723,Z1898,Z1898⟩,⟨Z2665,Z6857,Z2665,Z2665⟩⟩,⟨⟨Z194,(R Z4050 u84 84),Z7729,Z194⟩,⟨(R u120 Z1217 120),(R (R Z5098 u84 84) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2052,Z6052,Z2052,Z2052⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6992 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4322,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5253,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u12 Z2251 12),Z6432,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7185,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4548,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u106 106),Z5497,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2452 u127 127),(R (R Z6733 u16 16) u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3527,(R (R Z7400 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,Z7581,(R u65 Z30 65)⟩,⟨Z1102,Z4989,Z1102,Z1102⟩,⟨Z1937,(R (R Z5792 u109 109) u117 117),Z1937,Z1937⟩,⟨Z2735,(R (R Z6886 u16 16) u80 80),Z2735,Z2735⟩⟩,⟨⟨Z289,Z4100,(R Z7759 u28 28),Z289⟩,⟨(R u90 Z1322 90),(R (R Z5134 u84 84) u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6196 u28 28),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z3022 57),Z7044,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4362,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5287 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2289 u106 106),Z6504,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3351,Z7227,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4635 u109 109) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1799,(R Z5604 u117 117),Z1799,Z1799⟩,⟨Z2497,(R Z6769 u28 28),Z2497,Z2497⟩,⟨Z3593,(R (R Z7425 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R Z7633 u28 28),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),Z5022,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,(R Z5830 u109 109),Z1969,Z1969⟩,⟨(R u126 Z2815 126),Z6931,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4147 u84 84),Z7808,(R u71 Z319 71)⟩,⟨Z1373,(R (R Z5170 u84 84) u109 109),Z1373,Z1373⟩,⟨Z2196,Z6276,Z2196,Z2196⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7077 u16 16) u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),Z4448,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5436,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2321 u61 61),Z6584,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,Z7287,Z3425,Z3425⟩⟩,⟨⟨(R Z888 u26 26),(R Z4680 u117 117),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1829,(R Z5639 u117 117),Z1829,Z1829⟩,⟨(R Z2556 u117 117),Z6798,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,(R (R Z7455 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R Z7688 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5058 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z5976,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6965,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4207,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1424 90),(R Z5218 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2230,Z6356,Z2230,Z2230⟩,⟨(R u126 Z3198 126),Z7123,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z657,Z4494,Z657,Z657⟩,⟨(R u65 Z1704 65),Z5459,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2401,Z6680,Z2401,Z2401⟩,⟨Z3489,Z7326,Z3489,Z3489⟩⟩,⟨⟨Z943,(R Z4910 u84 84),Z943,Z943⟩,⟨Z1857,(R Z5681 u109 109),Z1857,Z1857⟩,⟨Z2613,Z6831,Z2613,Z2613⟩,⟨Z3696,(R (R Z7476 u16 16) u80 80),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7535,(R u1 Z18 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4958 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5728 u109 109) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6863,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4062,(R Z7741 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1228 120),(R Z5118 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2062 120),Z6076,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2957 121),(R Z6997 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4336,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1520 62),(R Z5260 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6452,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z3319,(R (R Z7193 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),Z4596,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u106 106),Z5587,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2459,Z6741,Z2459,Z2459⟩,⟨Z3534,(R (R Z7405 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R Z7593 u28 28),(R u65 Z34 65)⟩,⟨Z1112,Z4995,Z1112,Z1112⟩,⟨Z1951,Z5800,Z1951,Z1951⟩,⟨(R Z2744 u61 61),Z6909,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z293,Z4114,(R Z7767 u28 28),Z293⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5142 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u121 Z2123 121),Z6216,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z7050,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4423,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1606,(R Z5294 u117 117),Z1606,Z1606⟩,⟨(R Z2293 u76 76),Z6520,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3372,(R Z7251 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R Z4643 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z5619,Z1813,Z1813⟩,⟨(R Z2504 u80 80),(R (R Z6782 u16 16) u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3613,(R (R Z7431 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R Z7644 u28 28),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R Z5031 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1974,Z5841,Z1974,Z1974⟩,⟨(R u63 Z2836 63),(R (R (R Z6936 u16 16) u28 28) u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4162 u84 84),Z7824,(R u71 Z324 71)⟩,⟨Z1377,(R Z5178 u84 84),Z1377,Z1377⟩,⟨Z2212,(R (R Z6300 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u116 Z3106 116),Z7083,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R Z4455 u117 117),(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨(R u1 Z1669 1),Z5441,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 Z2356 62),Z6604,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3434,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u90 Z907 90),(R Z4694 u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1839 u52 52),(R Z5655 u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6806,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3656,(R (R Z7461 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3879,(R Z7694 u28 28),(R u12 Z152 12)⟩,⟨Z1182,(R Z5064 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2012 71),(R Z5992 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2920 120),Z6973,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4218,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u29 Z1449 29),Z5238,(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨Z2236,Z6376,Z2236,Z2236⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7145,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z678 u16 16),Z4506,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u42 Z1723 42),Z5476,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u63 Z2409 63),Z6708,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3500,(R Z7343 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4917 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1862,Z5687,Z1862,Z1862⟩,⟨(R Z2638 u52 52),(R Z6839 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3712,(R (R Z7485 u16 16) u80 80),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7553,(R u65 Z22 65)⟩,⟨Z1079,Z4964,Z1079,Z1079⟩,⟨Z1926,(R Z5734 u117 117),Z1926,Z1926⟩,⟨(R u116 Z2706 116),Z6868,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4074,(R Z7745 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5123 u84 84) u117 117),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u120 Z2070 120),Z6100,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2961 121),Z7005,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4342,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1560 63),(R Z5264 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2259,Z6468,Z2259,Z2259⟩,⟨Z3325,(R (R Z7197 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z749 71),Z4614,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,Z5592,Z1773,Z1773⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6754 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3550,(R (R Z7412 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3808,Z7607,(R u1 Z38 1)⟩,⟨Z1121,Z5000,Z1121,Z1121⟩,⟨Z1955,(R Z5817 u109 109),Z1955,Z1955⟩,⟨(R u62 Z2780 62),Z6918,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z297,(R Z4123 u84 84),Z7777,Z297⟩,⟨Z1355,(R Z5158 u84 84),Z1355,Z1355⟩,⟨(R u42 Z2145 42),Z6244,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z3047 121),(R (R Z7069 u16 16) u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z538,Z4435,Z538,Z538⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5301,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2304,(R Z6544 u28 28),Z2304,Z2304⟩,⟨Z3380,Z7262,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z853 65),(R Z4660 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,(R Z5627 u109 109),Z1817,Z1817⟩,⟨(R u57 Z2509 57),(R (R Z6786 u16 16) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7649 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),Z5037,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z5855,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2843 63),(R (R Z6940 u16 16) u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4171 u84 84),Z7834,(R u71 Z328 71)⟩,⟨Z1386,(R Z5185 u84 84),Z1386,Z1386⟩,⟨Z2220,(R (R Z6316 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u116 Z3117 116),Z7100,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u29 Z609 29),Z4470,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u65 Z1689 65),Z5447,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2364 62),Z6636,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3446,(R (R Z7301 u16 16) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z913 u84 84),Z4704,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1846,(R Z5659 u117 117),Z1846,Z1846⟩,⟨(R u116 Z2587 116),Z6811,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3668,(R (R Z7467 u16 16) u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3883,Z7705,(R u12 Z161 12)⟩,⟨Z1199,(R Z5068 u84 84),Z1199,Z1199⟩,⟨(R u71 Z2019 71),Z6008,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2924 120),Z6978,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4228,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u29 Z1461 29),Z5242,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2240,Z6400,Z2240,Z2240⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7151,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4526,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u42 Z1732 42),(R Z5483 u109 109),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u63 Z2417 63),Z6719,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3506,(R Z7357 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z973,Z4925,Z973,Z973⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u116 Z2644 116),(R Z6844 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3718,(R Z7502 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R Z7568 u28 28),(R u65 Z26 65)⟩,⟨Z1098,Z4984,Z1098,Z1098⟩,⟨Z1930,Z5741,Z1930,Z1930⟩,⟨Z2723,Z6875,Z2723,Z2723⟩⟩,⟨⟨Z269,(R Z4091 u109 109),(R Z7753 u28 28),Z269⟩,⟨(R u121 Z1276 121),(R (R Z5130 u84 84) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2075 120),Z6180,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3018,Z7026,Z3018,Z3018⟩⟩,⟨⟨(R u42 (R u12 Z453 12) 42),Z4348,(R u42 (R u12 Z453 12) 42),(R u42 (R u12 Z453 12) 42)⟩,⟨Z1584,(R Z5281 u117 117),Z1584,Z1584⟩,⟨Z2273,Z6484,Z2273,Z2273⟩,⟨Z3333,Z7204,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z814 1),(R Z4628 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5600 u109 109),Z1789,Z1789⟩,⟨Z2485,Z6759,Z2485,Z2485⟩,⟨Z3575,(R (R Z7417 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,Z7619,(R u1 Z42 1)⟩,⟨(R Z1127 u94 94),Z5007,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,(R Z5823 u109 109),Z1963,Z1963⟩,⟨(R u62 Z2792 62),(R Z6922 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4138 u84 84),Z7798,(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),(R (R Z5165 u84 84) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u42 Z2161 42) u58 58),Z6260,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u121 Z3060 121),(R (R Z7073 u16 16) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4443,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5431,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2316 u61 61),(R Z6560 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3386,Z7268,Z3386,Z3386⟩⟩,⟨⟨Z864,Z4674,Z864,Z864⟩,⟨Z1822,Z5633,Z1822,Z1822⟩,⟨(R u121 Z2541 121),(R (R Z6790 u16 16) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,Z7659,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5043 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z5960,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6954,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4183 u84 84),Z7845,(R u71 Z332 71)⟩,⟨Z1391,Z5211,Z1391,Z1391⟩,⟨Z2224,(R (R Z6336 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u62 Z3193 62),(R Z7108 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4484 u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1698 65),Z5452,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2388 126),Z6656,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3454,Z7309,Z3454,Z3454⟩⟩,⟨⟨Z932,(R Z4904 u84 84),Z932,Z932⟩,⟨Z1851,Z5675,Z1851,Z1851⟩,⟨(R u116 Z2598 116),Z6817,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3677,(R (R Z7471 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3903 u84 84),Z7714,(R Z190 u84 84)⟩,⟨(R Z1207 u56 56),(R Z5090 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2024,Z6028,Z2024,Z2024⟩,⟨(R u57 Z2941 57),Z6984,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4248,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u29 Z1471 29) u61 61),Z5249,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R u42 Z2244 42),Z6416,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7163,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4539 u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1750,Z5489,Z1750,Z1750⟩,⟨(R (R Z2448 u109 109) u127 127),Z6724,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3519,Z7367,Z3519,Z3519⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z4930,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1893,Z5700,Z1893,Z1893⟩,⟨(R u116 Z2649 116),Z6849,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3737,Z7513,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R Z7526 u28 28),(R u1 Z15 1)⟩,⟨Z1046,Z4953,Z1046,Z1046⟩,⟨(R Z1919 u109 109),(R Z5725 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6858,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4052 u84 84),(R Z7735 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,(R Z5100 u84 84),Z1222,Z1222⟩,⟨(R Z2053 u56 56),Z6056,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2954 121),(R Z6993 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4324,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5254 u117 117),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u12 Z2252 12),Z6436,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3306 126),(R (R Z7189 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4590 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,(R Z5499 u117 117),Z1761,Z1761⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6738 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3528,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,Z7584,(R u65 Z31 65)⟩,⟨Z1103,Z4991,Z1103,Z1103⟩,⟨Z1945,(R Z5794 u109 109),Z1945,Z1945⟩,⟨(R Z2740 u61 61),Z6903,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z290,Z4102,(R Z7760 u28 28),Z290⟩,⟨(R u90 Z1328 90),(R Z5136 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6200,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7045,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z493,Z4363,Z493,Z493⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5288 u109 109) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6508,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3352,Z7232,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4636 u109 109) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1802,Z5606,Z1802,Z1802⟩,⟨Z2501,(R (R Z6779 u16 16) u80 80),Z2501,Z2501⟩,⟨Z3594,(R (R Z7427 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3839,Z7634,(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),Z5027,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1971,(R (R Z5833 u109 109) u117 117),Z1971,Z1971⟩,⟨(R u126 Z2816 126),(R (R Z6932 u16 16) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4148 u84 84),Z7812,(R u71 Z320 71)⟩,⟨Z1374,(R Z5172 u84 84),Z1374,Z1374⟩,⟨Z2204,Z6284,Z2204,Z2204⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7078 u16 16) u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),Z4450,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1659,Z5437,Z1659,Z1659⟩,⟨Z2348,Z6588,Z2348,Z2348⟩,⟨Z3427,(R (R Z7293 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u90 Z895 90),Z4686,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1831,Z5641,Z1831,Z1831⟩,⟨Z2560,Z6799,Z2560,Z2560⟩,⟨Z3649,(R (R Z7456 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R Z7689 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5060 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z5980,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2914 120),Z6966,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4208,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,Z5220,Z1427,Z1427⟩,⟨Z2232,Z6360,Z2232,Z2232⟩,⟨(R u126 Z3201 126),Z7124,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z675 u16 16),Z4495,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1706,(R Z5460 u117 117),Z1706,Z1706⟩,⟨Z2402,Z6688,Z2402,Z2402⟩,⟨Z3491,Z7332,Z3491,Z3491⟩⟩,⟨⟨Z958,(R (R Z4913 u84 84) u109 109),Z958,Z958⟩,⟨(R u116 Z1858 116),(R Z5682 u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2632,Z6832,Z2632,Z2632⟩,⟨Z3707,(R (R Z7479 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7542,(R u65 Z19 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4959,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5730 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u116 Z2700 116),Z6864,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4064,(R Z7742 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5119 u84 84) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2064 120),Z6080,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2958 121),(R Z6998 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4338 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨(R u42 Z2256 42),(R Z6456 u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3320,(R (R Z7194 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z745 71),Z4597,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5589,Z1765,Z1765⟩,⟨(R Z2475 u64 64),Z6743,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3545,(R (R Z7406 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z7597,Z35⟩,⟨Z1114,Z4996,Z1114,Z1114⟩,⟨Z1952,Z5805,Z1952,Z1952⟩,⟨(R Z2745 u61 61),Z6911,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z294,Z4115,Z7769,Z294⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5143 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2125 121),Z6224,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),(R (R Z7053 u16 16) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4424,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5296,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6524,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3373,(R Z7252 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z847 65),(R Z4644 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z5620,Z1814,Z1814⟩,⟨(R Z2505 u80 80),(R (R (R Z6783 u16 16) u28 28) u80 80),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3614,(R (R Z7435 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7646 u28 28),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R (R Z5032 u109 109) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1975,(R Z5843 u117 117),Z1975,Z1975⟩,⟨(R u63 Z2839 63),(R (R Z6937 u16 16) u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4165 u84 84),Z7826,(R u71 Z325 71)⟩,⟨Z1378,(R (R Z5179 u84 84) u117 117),Z1378,Z1378⟩,⟨Z2216,(R (R Z6304 u16 16) u80 80),Z2216,Z2216⟩,⟨(R u116 Z3114 116),Z7084,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z4456 u117 117),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R u1 Z1672 1),Z5443,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2358 62),Z6612,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3437,(R (R Z7298 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u90 Z908 90),(R Z4696 u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1842 u52 52),Z5656,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6808 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3663,(R (R Z7463 u16 16) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3880,(R Z7696 u28 28),(R u12 Z156 12)⟩,⟨Z1187,(R (R Z5065 u84 84) u109 109),Z1187,Z1187⟩,⟨(R u71 Z2013 71),Z5996,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6975,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4220,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u29 Z1450 29),(R Z5239 u109 109),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2237,Z6380,Z2237,Z2237⟩,⟨(R u63 Z3228 63),Z7146,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z683,Z4508,Z683,Z683⟩,⟨Z1724,Z5479,Z1724,Z1724⟩,⟨(R u63 Z2411 63),Z6715,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3501,Z7347,Z3501,Z3501⟩⟩,⟨⟨(R Z967 u84 84),(R Z4919 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1863 116),Z5688,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2640 116),(R Z6840 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3713,(R Z7491 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,Z7557,(R u65 Z23 65)⟩,⟨Z1082,Z4979,Z1082,Z1082⟩,⟨Z1927,Z5736,Z1927,Z1927⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6869,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z247,Z4076,(R Z7747 u28 28),Z247⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5125 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u120 Z2072 120),(R (R Z6112 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2962 121),Z7012,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4344,Z436,Z436⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5266,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u12 Z2260 12),Z6472,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3326,(R (R Z7198 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),(R Z4623 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,Z5593,Z1779,Z1779⟩,⟨(R (R Z2480 u16 16) u64 64),Z6755,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3551,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,Z7608,(R u1 Z39 1)⟩,⟨(R Z1123 u94 94),Z5003,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,(R Z5818 u109 109),Z1957,Z1957⟩,⟨(R u62 Z2781 62),Z6919,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z298,(R Z4124 u84 84),Z7778,Z298⟩,⟨Z1358,(R Z5159 u84 84),Z1358,Z1358⟩,⟨(R (R u42 Z2157 42) u58 58),Z6248,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u121 Z3048 121),(R (R Z7070 u16 16) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4438 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1637,(R Z5303 u117 117),Z1637,Z1637⟩,⟨Z2308,(R Z6548 u28 28),Z2308,Z2308⟩,⟨Z3382,Z7265,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),Z4666,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R Z5628 u109 109) u117 117),Z1818,Z1818⟩,⟨(R u57 Z2512 57),(R (R Z6787 u16 16) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R (R (R Z7445 u16 16) u28 28) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3862,(R Z7651 u28 28),Z87⟩,⟨(R u71 Z1158 71),(R Z5038 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),(R Z5858 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u56 56),(R (R Z6941 u16 16) u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4174 u84 84) u117 117),Z7837,(R u71 Z329 71)⟩,⟨Z1388,(R (R Z5188 u84 84) u117 117),Z1388,Z1388⟩,⟨Z2221,(R (R Z6324 u16 16) u80 80),Z2221,Z2221⟩,⟨(R Z3120 u122 122),Z7102,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u29 Z615 29),Z4471,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u65 Z1692 65),Z5448,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u42 Z2365 42) 62),Z6640,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3447,(R (R Z7302 u16 16) u80 80),Z3447,Z3447⟩⟩,⟨⟨Z917,(R Z4714 u117 117),Z917,Z917⟩,⟨(R u116 Z1847 116),Z5661,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2589 116),Z6812,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3671,(R (R Z7468 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z164,Z3884,Z7707,Z164⟩,⟨Z1203,(R (R Z5069 u84 84) u117 117),Z1203,Z1203⟩,⟨(R u71 Z2021 71),Z6012,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2928 120),Z6979,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4234,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u29 Z1464 29),(R Z5243 u117 117),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2241,Z6404,Z2241,Z2241⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7153,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4528,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1735,(R (R Z5484 u109 109) u117 117),Z1735,Z1735⟩,⟨Z2423,Z6720,Z2423,Z2423⟩,⟨Z3509,(R Z7358 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z976,Z4926,Z976,Z976⟩,⟨Z1876,(R Z5694 u117 117),Z1876,Z1876⟩,⟨(R u116 Z2645 116),(R Z6845 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3719,Z7503,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3782,Z7572,(R u65 Z27 65)⟩,⟨Z1099,Z4985,Z1099,Z1099⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,⟨Z2725,Z6877,Z2725,Z2725⟩⟩,⟨⟨Z270,(R Z4092 u109 109),(R Z7754 u28 28),Z270⟩,⟨(R u121 Z1277 121),(R Z5131 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2076 120),Z6184,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7037,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u42 (R u12 Z455 12) 42),Z4350,(R u42 (R u12 Z455 12) 42),(R u42 (R u12 Z455 12) 42)⟩,⟨Z1585,Z5283,Z1585,Z1585⟩,⟨Z2274,Z6492,Z2274,Z2274⟩,⟨Z3337,Z7211,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z817 1),(R Z4630 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,Z5601,Z1790,Z1790⟩,⟨Z2486,Z6760,Z2486,Z2486⟩,⟨Z3579,(R (R Z7418 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,Z7623,(R u1 Z43 1)⟩,⟨(R Z1128 u94 94),(R Z5008 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1965,(R (R Z5824 u109 109) u117 117),Z1965,Z1965⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6923,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4139 u84 84),Z7799,(R u7 Z316 7)⟩,⟨Z1369,(R (R Z5166 u84 84) u109 109),Z1369,Z1369⟩,⟨(R (R u42 Z2162 42) u58 58),Z6264,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R Z3069 u127 127),(R (R Z7074 u16 16) u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z545,Z4445,Z545,Z545⟩,⟨(R Z1654 u94 94),Z5432,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2318 u61 61),Z6572,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3388,Z7273,Z3388,Z3388⟩⟩,⟨⟨Z877,Z4675,Z877,Z877⟩,⟨Z1823,(R Z5634 u117 117),Z1823,Z1823⟩,⟨(R u121 Z2542 121),Z6794,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R (R (R Z7449 u16 16) u28 28) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,Z7663,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z5045,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5964,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6955,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4196,Z7850,(R u71 Z333 71)⟩,⟨Z1392,(R Z5214 u109 109),Z1392,Z1392⟩,⟨Z2225,(R (R Z6340 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R u62 (R (R Z3194 u58 58) u61 61) 62) u64 64),Z7110,(R (R u62 (R (R Z3194 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4486,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1700 65),(R Z5456 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2390 126),Z6660,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,(R Z7310 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z938,(R Z4906 u84 84),Z938,Z938⟩,⟨(R u116 Z1852 116),(R Z5676 u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2599 116),Z6818,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3689,(R (R Z7473 u16 16) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3915,Z7719,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1208 u56 56),(R (R Z5094 u84 84) u109 109),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2030,Z6040,Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6985,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4318,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5250 u109 109),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R u42 Z2245 42),Z6420,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u126 Z3302 126),(R (R Z7173 u16 16) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z705,(R Z4540 u117 117),Z705,Z705⟩,⟨Z1751,(R Z5490 u117 117),Z1751,Z1751⟩,⟨(R Z2449 u109 109),Z6725,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3521,Z7394,Z3521,Z3521⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z4931,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1894,(R Z5703 u117 117),Z1894,Z1894⟩,⟨Z2655,Z6851,Z2655,Z2655⟩,⟨Z3738,Z7515,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R Z7527 u28 28),(R u1 Z16 1)⟩,⟨(R Z1072 u117 117),Z4954,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1920 u117 117),(R Z5726 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2695 116),Z6859,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4054,(R Z7737 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5115 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2055 u56 56),Z6060,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2955 121),(R Z6995 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4328,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1515 62),Z5256,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u42 Z2253 42),Z6440,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3317,(R (R Z7191 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z723 7),(R Z4592 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u106 106),Z5501,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2454,Z6739,Z2454,Z2454⟩,⟨Z3530,(R (R Z7403 u16 16) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R Z7588 u28 28),(R u65 Z32 65)⟩,⟨Z1105,Z4993,Z1105,Z1105⟩,⟨Z1948,Z5796,Z1948,Z1948⟩,⟨(R Z2741 u61 61),Z6905,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z291,(R Z4106 u117 117),(R Z7763 u28 28),Z291⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5140 u84 84) u109 109),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6208,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7047,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u12 Z496 12),Z4364,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1604 u127 127),(R Z5290 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6512,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3353,Z7234,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),(R Z4641 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z5617 u109 109),Z1805,Z1805⟩,⟨(R Z2502 u80 80),(R (R Z6780 u16 16) u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3595,(R (R Z7428 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,Z7639,(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R Z5029 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1972,Z5838,Z1972,Z1972⟩,⟨(R u126 Z2818 126),(R (R Z6933 u16 16) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4154 u84 84),Z7814,(R u71 Z321 71)⟩,⟨Z1375,(R (R Z5174 u84 84) u117 117),Z1375,Z1375⟩,⟨Z2207,Z6292,Z2207,Z2207⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7079 u16 16) u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z567 12) u16 16) u28 28),(R Z4453 u117 117),(R (R (R u12 Z567 12) u16 16) u28 28),(R (R (R u12 Z567 12) u16 16) u28 28)⟩,⟨(R u1 Z1663 1),Z5438,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2351 62),Z6592,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3428,(R (R Z7294 u16 16) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z897,Z4687,Z897,Z897⟩,⟨Z1833,Z5645,Z1833,Z1833⟩,⟨Z2566,Z6801,Z2566,Z2566⟩,⟨Z3651,(R (R Z7457 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R Z7690 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5061 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),Z5984,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6967,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4210,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1433 90),Z5235,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2233,(R Z6364 u28 28),Z2233,Z2233⟩,⟨(R u126 Z3202 126),(R Z7130 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z676 u16 16),(R Z4498 u117 117),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R u63 Z2404 63),Z6692,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3495,(R Z7333 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z961,(R Z4914 u84 84),Z961,Z961⟩,⟨(R u116 Z1860 116),(R (R Z5683 u109 109) u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2635 u52 52),Z6834,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3708,(R (R Z7480 u16 16) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7547,(R u65 Z20 65)⟩,⟨Z1076,Z4960,Z1076,Z1076⟩,⟨Z1924,Z5732,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6865,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4070,(R Z7743 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z5121 u84 84),Z1235,Z1235⟩,⟨Z2067,Z6084,Z2067,Z2067⟩,⟨(R u121 Z2959 121),(R Z7000 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4339 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1554 29),Z5262,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z6460,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z3321,(R (R Z7195 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),Z4602,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1768,(R Z5590 u109 109),Z1768,Z1768⟩,⟨(R (R Z2477 u16 16) u64 64),Z6744,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3546,(R (R Z7407 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,Z7601,(R u1 Z36 1)⟩,⟨Z1115,Z4997,Z1115,Z1115⟩,⟨Z1953,Z5809,Z1953,Z1953⟩,⟨Z2772,Z6912,Z2772,Z2772⟩⟩,⟨⟨Z295,Z4116,Z7771,Z295⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5144 u84 84) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2131 u106 106) u109 109),Z6232,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z3034 57),Z7060,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,Z4426,Z519,Z519⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5298,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2297,Z6532,Z2297,Z2297⟩,⟨Z3375,(R Z7253 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),Z4650,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,(R Z5625 u109 109),Z1815,Z1815⟩,⟨(R Z2506 u80 80),(R (R Z6784 u16 16) u80 80),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3615,(R (R Z7438 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R Z7647 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R Z5034 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1976,Z5845,Z1976,Z1976⟩,⟨(R u63 Z2840 63),(R (R Z6938 u16 16) u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4166 u84 84),Z7827,(R u71 Z326 71)⟩,⟨Z1379,(R Z5181 u84 84),Z1379,Z1379⟩,⟨Z2217,(R (R Z6308 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u116 Z3115 116),Z7090,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z599,Z4462,Z599,Z599⟩,⟨(R u1 Z1677 1),Z5445,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 (R u42 Z2360 42) 62),Z6628,(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨Z3439,(R (R Z7299 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z909,Z4702,Z909,Z909⟩,⟨(R Z1844 u52 52),Z5657,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2585 u58 58),Z6809,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3665,(R (R Z7464 u16 16) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3881,Z7697,(R u12 Z158 12)⟩,⟨Z1193,(R Z5066 u84 84),Z1193,Z1193⟩,⟨(R u71 Z2016 71),Z6000,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6976,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4224 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u29 Z1455 29),Z5240,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2238,Z6384,Z2238,Z2238⟩,⟨(R u63 Z3229 63),Z7147,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z685,(R Z4523 u109 109),Z685,Z685⟩,⟨(R u42 Z1726 42),(R Z5481 u109 109),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u63 Z2413 63),(R (R Z6716 u16 16) u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3503,(R Z7354 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z968 u84 84),Z4922,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1864 116),(R Z5689 u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2642 116),(R Z6841 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3715,Z7494,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,Z7561,(R u65 Z24 65)⟩,⟨Z1083,Z4980,Z1083,Z1083⟩,⟨Z1928,Z5738,Z1928,Z1928⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6870,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z267,Z4080,(R Z7749 u28 28),Z267⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5127 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u120 Z2073 120),Z6172,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2963 121),Z7016,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,Z4346,Z440,Z440⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5277 u109 109),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u12 Z2261 12),Z6476,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3328,(R (R Z7199 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z754 u80 80),(R Z4624 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1787,(R Z5594 u117 117),Z1787,Z1787⟩,⟨Z2481,Z6756,Z2481,Z2481⟩,⟨Z3572,(R (R Z7415 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7613,(R u1 Z40 1)⟩,⟨(R Z1124 u94 94),(R Z5004 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1960,(R (R Z5819 u109 109) u117 117),Z1960,Z1960⟩,⟨(R u62 Z2789 62),Z6920,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4130 u84 84),Z7787,(R u7 Z308 7)⟩,⟨(R Z1363 u28 28),(R Z5160 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u42 Z2159 42) u58 58),Z6252,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u121 Z3058 121),(R (R Z7071 u16 16) u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4439 u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1639,Z5305,Z1639,Z1639⟩,⟨Z2310,(R Z6552 u28 28),Z2310,Z2310⟩,⟨Z3384,Z7266,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),Z4667,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R Z5630 u109 109),Z1819,Z1819⟩,⟨(R u57 Z2518 57),(R (R Z6788 u16 16) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R (R (R Z7446 u16 16) u28 28) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z7654,Z88⟩,⟨(R u71 Z1161 71),Z5040,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),(R Z5864 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2857 120),(R (R Z6942 u16 16) u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4176 u84 84) u117 117),Z7839,(R u71 Z330 71)⟩,⟨Z1389,Z5209,Z1389,Z1389⟩,⟨Z2222,(R (R Z6328 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u62 Z3191 62),Z7103,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z621,Z4478,Z621,Z621⟩,⟨(R u65 Z1694 65),Z5449,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u42 Z2367 42) 62),Z6644,(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,⟨Z3451,(R (R Z7303 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z919,(R Z4715 u117 117),Z919,Z919⟩,⟨Z1849,(R Z5672 u109 109),Z1849,Z1849⟩,⟨(R u116 Z2590 116),Z6813,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3674,(R (R Z7469 u16 16) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3885,Z7708,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1205 u56 56),(R Z5071 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2022 71),Z6016,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z6981,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4240 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u29 Z1469 29) u61 61),Z5245,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2242,Z6408,Z2242,Z2242⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7154,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4530,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1739,(R Z5486 u109 109),Z1739,Z1739⟩,⟨Z2432,(R Z6721 u28 28),Z2432,Z2432⟩,⟨Z3510,(R Z7359 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z982,Z4928,Z982,Z982⟩,⟨Z1879,Z5696,Z1879,Z1879⟩,⟨(R u116 Z2646 116),(R Z6847 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3733,Z7508,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3783,Z7574,(R u65 Z28 65)⟩,⟨Z1100,Z4986,Z1100,Z1100⟩,⟨Z1934,(R Z5748 u117 117),Z1934,Z1934⟩,⟨Z2726,Z6878,Z2726,Z2726⟩⟩,⟨⟨Z287,Z4096,(R Z7755 u28 28),Z287⟩,⟨(R u90 Z1316 90),(R Z5132 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2078,Z6188,Z2078,Z2078⟩,⟨(R u57 Z3020 57),(R (R Z7038 u16 16) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4354 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1600 u93 93),(R Z5285 u109 109),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2276,(R Z6496 u28 28),Z2276,Z2276⟩,⟨Z3339,Z7216,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z823 1),(R Z4631 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z5602,Z1791,Z1791⟩,⟨Z2488,Z6761,Z2488,Z2488⟩,⟨Z3589,(R (R Z7419 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,Z7627,(R u1 Z44 1)⟩,⟨Z1129,Z5010,Z1129,Z1129⟩,⟨Z1966,(R Z5826 u109 109),Z1966,Z1966⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6926,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4142 u84 84),Z7800,(R u7 Z317 7)⟩,⟨Z1370,(R (R Z5167 u84 84) u109 109),Z1370,Z1370⟩,⟨Z2189,Z6268,Z2189,Z2189⟩,⟨Z3071,(R (R Z7075 u16 16) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z548 12),Z4446,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5434,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2319 u61 61),Z6576,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3390,Z7278,Z3390,Z3390⟩⟩,⟨⟨(R Z885 u26 26),Z4676,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1825,Z5636,Z1825,Z1825⟩,⟨(R u121 Z2547 121),Z6795,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R (R (R Z7450 u16 16) u28 28) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,Z7674,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),Z5049,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z5968,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6959,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z334,Z4203,Z334,Z334⟩,⟨Z1393,Z5215,Z1393,Z1393⟩,⟨Z2226,(R (R Z6348 u16 16) u80 80),Z2226,Z2226⟩,⟨(R u126 Z3195 126),Z7120,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4488,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1701 65),Z5457,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2394 126),Z6664,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,Z7314,Z3458,Z3458⟩⟩,⟨⟨Z940,(R Z4908 u84 84),Z940,Z940⟩,⟨(R u116 Z1854 116),Z5678,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2602 116),Z6825,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3690,(R (R Z7474 u16 16) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3939,Z7723,(R (R Z192 u76 76) u84 84)⟩,⟨Z1210,(R Z5096 u84 84),Z1210,Z1210⟩,⟨Z2041,(R (R Z6044 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z6986,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4319,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5251,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6424,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u126 Z3303 126),(R Z7178 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4546,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,Z5492,Z1757,Z1757⟩,⟨(R (R Z2450 u109 109) u127 127),Z6726,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3524,(R (R Z7398 u16 16) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z1023,Z4932,Z1023,Z1023⟩,⟨Z1895,Z5718,Z1895,Z1895⟩,⟨Z2658,Z6852,Z2658,Z2658⟩,⟨Z3739,Z7518,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38612 ok38612)
